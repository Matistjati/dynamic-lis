module

public import RangeLIS.CubeOuter.EventDefs

/-!
# Searches among the keys and lists of tests, values and steps

`Least S p o` is what a search among the keys `S` returns: the first key with the property `p`, or nothing (`find_spec`). `after_spec`,
`prev_spec`: the next key, and the last key before the first one with a property (a search inside a search). `first_spec`: run tests
until one has a result. `cover_spec`: a short window that sees a threshold and a column. `upTo_iff`, …, `holds_iff`: the tests on ends of windows.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O6

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps

/-- The first key with the property. -/
def Least (S : Finset ℤ) (p : ℤ → Prop) : Option ℤ → Prop
  | none => ∀ s ∈ S, ¬ p s
  | some s => s ∈ S ∧ p s ∧ ∀ s' ∈ S, p s' → s ≤ s'

variable {S : Finset ℤ} {κ : ℕ}

theorem find_spec {find : Finder} (hf : Finds S find κ) {p : ℤ → Prop} {d : ℤ → Run Bool} {q : ℕ}
    (hd : ∀ s ∈ S, ((d s).val = true ↔ p s) ∧ (d s).cost ≤ q) (mono : ∀ s ∈ S, ∀ s' ∈ S, s ≤ s' → p s → p s') :
    (find d).cost ≤ κ * (q + 1) ∧ Least S p (find d).val := by
  obtain ⟨c, v⟩ := hf p d q hd mono
  refine ⟨c, ?_⟩
  cases h : (find d).val <;> rw [h] at v <;> exact v

/-! ### Infinite ends -/

theorem upTo_iff {b : Option ℤ} {s : ℤ} : upTo b s = true ↔ ∀ x ∈ b, s ≤ x := by cases b <;> simp [upTo]

theorem since_iff {b : Option ℤ} {s : ℤ} : since b s = true ↔ ∀ x ∈ b, x ≤ s := by cases b <;> simp [since]

theorem above_iff {b : Option ℤ} {s : ℤ} : above b s = true ↔ ∀ x ∈ b, x < s := by cases b <;> simp [above]

theorem sameEnd_iff {a b : Option ℤ} : sameEnd a b = true ↔ a = b := by cases a <;> cases b <;> simp [sameEnd]

theorem sameWin_iff {w w' : Win} : sameWin w w' = true ↔ w = w' := by
  cases w; cases w'; simp [sameWin, sameEnd_iff, and_assoc]

theorem holds_iff {w : Win} {y : ℤ} : holds w y = true ↔ w.Holds y := by simp [holds, above_iff, upTo_iff, Win.Holds]

/-! ### Two lists of tests -/

theorem first_spec {α : Type} {f : α → Run (Option ℤ)} {c : ℕ} : ∀ {l : List α}, (∀ x ∈ l, (f x).cost ≤ c) →
    (firstS f l).cost ≤ l.length * (c + 1) + 1 ∧ (∀ j, (firstS f l).val = some j → ∃ x ∈ l, (f x).val = some j) ∧
      ((firstS f l).val = none → ∀ x ∈ l, (f x).val = none)
  | [], _ => by simp [firstS]
  | x :: l, h => by
    obtain ⟨c₁, s₁, n₁⟩ := first_spec (f := f) (l := l) fun y hy => h y (by simp [hy])
    have hx := h x (by simp)
    simp only [firstS, val_bind, cost_bind, cost_tick, List.length_cons, add_mul, one_mul]
    cases e : (f x).val with
    | some j =>
      simp only [val_pure, cost_pure, Option.some.injEq, reduceCtorEq, false_imp_iff, and_true]
      refine ⟨by omega, ?_⟩
      rintro _ rfl
      exact ⟨x, by simp, e⟩
    | none =>
      refine ⟨by simp only; omega, fun j hj => ?_, fun hn y hy => ?_⟩
      · obtain ⟨y, hy, k⟩ := s₁ j hj
        exact ⟨y, by simp [hy], k⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact e
        · exact n₁ hn y hy

theorem cover_spec {i q : ℤ} : ∀ {l : List (Win × List Band)}, (coverS i q l).cost ≤ l.length + 1 ∧
    (∀ w, (coverS i q l).val = some w → w.Covers i q ∧ ∃ x ∈ l, x.1 = w) ∧
      ((coverS i q l).val = none → ∀ x ∈ l, ¬ x.1.Covers i q)
  | [] => by simp [coverS]
  | x :: l => by
    obtain ⟨c₁, s₁, n₁⟩ := cover_spec (i := i) (q := q) (l := l)
    have e : (since x.1.a i && upTo x.1.b q) = true ↔ x.1.Covers i q := by simp [since_iff, upTo_iff, Win.Covers]
    simp only [coverS, val_bind, cost_bind, cost_tick, List.length_cons, val_ite, cost_ite]
    by_cases h : x.1.Covers i q
    · simp only [e.2 h, ite_true, val_pure, cost_pure, Option.some.injEq, reduceCtorEq, false_imp_iff, and_true]
      refine ⟨by omega, ?_⟩
      rintro _ rfl
      exact ⟨h, x, by simp, rfl⟩
    · simp only [mt e.1 h, ite_false, Bool.false_eq_true]
      refine ⟨by omega, fun w hw => ?_, fun hn y hy => ?_⟩
      · obtain ⟨k, y, hy, e⟩ := s₁ w hw
        exact ⟨k, y, by simp [hy], e⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact h
        · exact n₁ hn y hy

/-! ### Neighbours among the keys -/

theorem after_spec {find : Finder} (hf : Finds S find κ) (b : ℤ) :
    (afterS find b).cost ≤ κ * 2 ∧ Least S (b < ·) (afterS find b).val :=
  find_spec hf (fun s _ => by simp) fun _ _ _ _ h k => k.trans_le h

/-- The last key before the first one with the property. -/
theorem prev_spec {find : Finder} (hf : Finds S find κ) {p : ℤ → Prop} (mono : ∀ s ∈ S, ∀ s' ∈ S, s ≤ s' → p s → p s')
    {nx : Option ℤ} (hn : Least S p nx) {q : ℤ} (qS : q ∈ S) (np : ¬ p q) :
    (prevS find nx).cost ≤ κ * (κ * 2 + 2) ∧ ∃ e, (prevS find nx).val = some e ∧ e ∈ S ∧ q ≤ e ∧ ¬ p e ∧ ∀ s ∈ S, e < s → p s := by
  have beyond : ∀ s ∈ S, p s ↔ ∃ n ∈ nx, n ≤ s := by
    intro s sS
    cases nx with
    | none => simpa using hn s sS
    | some n => exact ⟨fun k => ⟨n, rfl, hn.2.2 s sS k⟩, fun ⟨m, hm, k⟩ => by cases hm; exact mono n hn.1 s sS k hn.2.1⟩
  have spec := find_spec (p := fun s => ∀ s' ∈ S, s < s' → p s') (q := κ * 2 + 1) hf (d := fun s => do
      tick
      let o ← afterS find s
      match o with
      | none => return true
      | some m =>
        match nx with
        | none => return false
        | some n => return decide (n ≤ m)) (fun s _ => by
    obtain ⟨c, v⟩ := after_spec hf s
    simp only [val_bind, cost_bind, cost_tick]
    cases e : (afterS find s).val with
    | none =>
      rw [e] at v
      simp only [val_pure, cost_pure, true_iff]
      exact ⟨fun s' h' k => absurd k (v s' h'), by omega⟩
    | some m =>
      rw [e] at v
      have key : (∀ s' ∈ S, s < s' → p s') ↔ p m :=
        ⟨fun k => k m v.1 v.2.1, fun k s' h' ss => mono m v.1 s' h' (v.2.2 s' h' ss) k⟩
      rw [key, beyond m v.1]
      cases nx <;> simp <;> omega)
    fun s _ s' _ ss k t tS st => k t tS (ss.trans_lt st)
  refine ⟨spec.1, ?_⟩
  classical
  have qn : q ∈ S.filter fun s => ¬ p s := Finset.mem_filter.mpr ⟨qS, np⟩
  obtain ⟨mS, mp⟩ := Finset.mem_filter.mp (Finset.max'_mem _ ⟨q, qn⟩)
  have qm := Finset.le_max' _ _ qn
  set m := (S.filter fun s => ¬ p s).max' ⟨q, qn⟩
  have last : ∀ s ∈ S, m < s → p s := by
    intro s sS ms
    by_contra k
    exact ms.not_ge (Finset.le_max' _ s (Finset.mem_filter.mpr ⟨sS, k⟩))
  have v := spec.2
  change Least S _ (prevS find nx).val at v
  cases e : (prevS find nx).val with
  | none => rw [e] at v; exact absurd last (v m mS)
  | some e' =>
    rw [e] at v
    have em := v.2.2 m mS last
    have me : m ≤ e' := by
      by_contra! lt
      exact mp (v.2.1 m mS lt)
    obtain rfl := le_antisymm em me
    exact ⟨_, rfl, v.1, qm, mp, v.2.1⟩

end DynLIS.CubeOuter.O6
