import RangeLIS.Curve.ADefs

/-!
# D2: the counter of the records

**Paper:** `def:group`, `lem:regions`.

`Count.Ok k lo T R`: the tree `T` over `lo … lo + 2^k - 1` counts the members of `R`.  `add_spec`: one more record (or none, if it is there); `held_spec`: `heldT` is `held R` of the span `(l, h]`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Logs

open Steps
open WaveLIS (Point)

namespace Count

/-- The number of records in `[a, b)`. -/
def within (R : Finset ℤ) (a b : ℤ) : ℕ := (R.filter fun y => a ≤ y ∧ y < b).card

theorem within_add (R : Finset ℤ) {a b c : ℤ} (h : a ≤ b) (h' : b ≤ c) : within R a b + within R b c = within R a c := by
  unfold within
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun y _ h1 h2 => by omega), ← Finset.filter_or]
  congr 1
  exact Finset.filter_congr fun y _ => by omega

theorem within_insert {R : Finset ℤ} {a b y : ℤ} (h : y < a ∨ b ≤ y) : within (insert y R) a b = within R a b := by
  unfold within; rw [Finset.filter_insert, ite_eq_right (by omega)]

def Ok : ℕ → ℤ → Count → Finset ℤ → Prop
  | 0, lo, T, R => T.num = within R lo (lo + 1)
  | k + 1, lo, T, R => T.num = T.left.num + T.right.num ∧ Ok k lo T.left R ∧ Ok k (lo + 2 ^ k) T.right R

theorem Ok.num_eq : ∀ {k : ℕ} {lo : ℤ} {T : Count} {R : Finset ℤ}, Ok k lo T R → T.num = within R lo (lo + 2 ^ k)
  | 0, lo, T, R, h => by rw [pow_zero]; exact h
  | k + 1, lo, T, R, h => by
    have p : (0 : ℤ) < 2 ^ k := by positivity
    rw [h.1, h.2.1.num_eq, h.2.2.num_eq, within_add R (by omega) (by omega)]
    congr 1; ring

theorem Ok.out : ∀ {k : ℕ} {lo : ℤ} {T : Count} {R : Finset ℤ} {y : ℤ}, Ok k lo T R → (y < lo ∨ lo + 2 ^ k ≤ y) → Ok k lo T (insert y R)
  | 0, lo, T, R, y, h, o => by
    rw [pow_zero] at o; exact (show T.num = _ from h).trans (within_insert o).symm
  | k + 1, lo, T, R, y, h, o => by
    have p : (0 : ℤ) < 2 ^ k := by positivity
    have e : (2 : ℤ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    exact ⟨h.1, h.2.1.out (by omega), h.2.2.out (by omega)⟩

theorem ok_nil : ∀ (k : ℕ) (lo : ℤ), Ok k lo nil ∅
  | 0, _ => by simp [Ok, num, within]
  | k + 1, lo => ⟨rfl, ok_nil k _, ok_nil k _⟩

theorem add_spec : ∀ {k : ℕ} {lo : ℤ} {T : Count} {R : Finset ℤ} {y : ℤ}, Ok k lo T R → lo ≤ y → y < lo + 2 ^ k → Ok k lo (addT k lo T y).val (insert y R) ∧ (addT k lo T y).cost = k + 1
  | 0, lo, T, R, y, _, h1, h2 => by
    have e : y = lo := by simp at h2; omega
    subst e
    refine ⟨?_, rfl⟩
    show 1 = within (insert y R) y (y + 1)
    unfold within
    have q : (insert y R).filter (fun z => y ≤ z ∧ z < y + 1) = {y} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by omega, fun h => ⟨Or.inl h, by omega, by omega⟩⟩
    rw [q]; rfl
  | k + 1, lo, T, R, y, h, h1, h2 => by
    have e : (2 : ℤ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases c : y < lo + 2 ^ k
    · obtain ⟨a, b⟩ := add_spec h.2.1 h1 c
      have ev : addT (k + 1) lo T y = (do tick; let l ← addT k lo T.left y; return .node (l.num + T.right.num) l T.right) := by rw [addT, ite_eq_left c]
      rw [ev]
      refine ⟨⟨rfl, a, h.2.2.out (by omega)⟩, ?_⟩
      simp only [cost_bind, cost_tick, cost_pure, b]; omega
    · obtain ⟨a, b⟩ := add_spec h.2.2 (not_lt.1 c) (by omega)
      have ev : addT (k + 1) lo T y = (do tick; let r ← addT k (lo + 2 ^ k) T.right y; return .node (T.left.num + r.num) T.left r) := by rw [addT, ite_eq_right c]
      rw [ev]
      refine ⟨⟨rfl, h.2.1.out (by omega), a⟩, ?_⟩
      simp only [cost_bind, cost_tick, cost_pure, b]; omega

theorem upto_spec : ∀ {k : ℕ} {lo : ℤ} {T : Count} {R : Finset ℤ} {y : ℤ}, Ok k lo T R → y < lo + 2 ^ k → (uptoT k lo T y).val = within R lo (y + 1) ∧ (uptoT k lo T y).cost = k + 1
  | 0, lo, T, R, y, h, h2 => by
    refine ⟨?_, rfl⟩
    show (if lo ≤ y then T.num else 0) = _
    split_ifs with c
    · have e : y = lo := by simp at h2; omega
      subst e; exact h
    · unfold within; rw [eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro z _; omega
  | k + 1, lo, T, R, y, h, h2 => by
    have e : (2 : ℤ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have p : (0 : ℤ) < 2 ^ k := by positivity
    simp only [uptoT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    by_cases c : y < lo + 2 ^ k
    · obtain ⟨a, b⟩ := upto_spec h.2.1 c
      rw [ite_eq_left c, ite_eq_left c, a, b]; exact ⟨rfl, by omega⟩
    · obtain ⟨a, b⟩ := upto_spec h.2.2 (y := y) (by omega)
      rw [ite_eq_right c, ite_eq_right c, a, b, h.2.1.num_eq, within_add R (by omega) (by omega)]; exact ⟨rfl, by omega⟩

theorem fill_spec {k : ℕ} : ∀ {Z : List Point} {T : Count} {R : Finset ℤ}, Ok k 0 T R → (∀ c ∈ Z, 0 ≤ c.2 ∧ c.2 < 2 ^ k) →
    Ok k 0 (fillT k Z T).val (R ∪ (Z.map Prod.snd).toFinset) ∧ (fillT k Z T).cost = (k + 2) * Z.length + 1
  | [], T, R, h, _ => by simpa [fillT] using h
  | c :: Z, T, R, h, i => by
    obtain ⟨a, b⟩ := add_spec h (i c List.mem_cons_self).1 (by simpa using (i c List.mem_cons_self).2)
    obtain ⟨a', b'⟩ := fill_spec a fun x hx => i x (List.mem_cons_of_mem _ hx)
    refine ⟨?_, ?_⟩
    · simp only [fillT, val_bind]
      convert a' using 1
      ext z; simp only [List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]; tauto
    · simp only [fillT, cost_bind, cost_tick, b, b', List.length_cons]; ring

end Count

/-- **The count of D2.** -/
theorem held_spec {k : ℕ} {T : Count} {R : Finset ℤ} (h : T.Ok k 0 R) {b : Box} (h0 : 0 ≤ b.r₁) (h1 : b.r₁ ≤ b.c₂) (h2 : b.c₂ < 2 ^ k) :
    (heldT k T b.r₁ b.c₂).val = held R b ∧ (heldT k T b.r₁ b.c₂).cost = 2 * k + 2 := by
  obtain ⟨a, b1⟩ := Count.upto_spec h (y := b.c₂) (by omega)
  obtain ⟨c, d⟩ := Count.upto_spec h (y := b.r₁) (by omega)
  simp only [heldT, val_bind, cost_bind, val_pure, cost_pure, a, b1, c, d]
  refine ⟨?_, by omega⟩
  have e := Count.within_add R (a := 0) (b := b.r₁ + 1) (c := b.c₂ + 1) (by omega) (by omega)
  have e' : Count.within R (b.r₁ + 1) (b.c₂ + 1) = held R b := by
    unfold Count.within held Box.Sees; congr 1; exact Finset.filter_congr fun y _ => by omega
  omega

end RangeLIS.Curve.Ind.Logs
