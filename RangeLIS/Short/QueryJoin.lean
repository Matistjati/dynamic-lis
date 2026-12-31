import RangeLIS.Short.QueryDefs

/-!
# lem:query: the parts of the pivots

**Paper:** `lem:query`: "We cut the list at the ends of all runs … In each part all offers have changed by the same number since `τ₁`, so the selector finds the best pivot of the part."

* **`join_ok`**: from the runs of two changes `g`, `k` and an answer for each part, the best one of all.
* `best_ok`: the pivots one by one; `nums_ok`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query

open Steps
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve.Rates (Largest maxO)

variable {g k v : ℤ → ℤ} {E : ℤ → Prop} {f : ℤ → ℤ → Steps (Option ℤ)}

/-- Runs from `a` on; the first one may have begun before. -/
def From (g : ℤ → ℤ) (h a : ℤ) : List (ℤ × ℤ × ℤ) → Prop
  | [] => h < a
  | r :: P => (a ≤ r.2.1 ∧ r.2.1 ≤ h) ∧ (∀ i, a ≤ i → i ≤ r.2.1 → g i = r.2.2) ∧ Splits g h (r.2.1 + 1) P

theorem from_splits {h a : ℤ} : ∀ {P : List (ℤ × ℤ × ℤ)}, Splits g h a P → From g h a P
  | [], H => H
  | _ :: _, ⟨h1, h2, h3⟩ => ⟨h1.2, h2, h3⟩

theorem from_later {h a b : ℤ} {r : ℤ × ℤ × ℤ} {P : List (ℤ × ℤ × ℤ)} (H : From g h a (r :: P)) (h1 : a ≤ b) (h2 : b ≤ r.2.1) : From g h b (r :: P) :=
  ⟨⟨h2, H.1.2⟩, fun i hi => H.2.1 i (h1.trans hi), H.2.2⟩

theorem largest_congr {E E' : ℤ → Prop} {f f' : ℤ → ℤ} {o : Option ℤ} (h : Largest E f o) (e : ∀ p, E' p ↔ E p) (e' : ∀ p, E p → f' p = f p) : Largest E' f' o := by
  rcases o with _ | w
  · exact fun p hp => h p ((e p).1 hp)
  · obtain ⟨⟨p, h1, h2⟩, h3⟩ := h
    exact ⟨⟨p, (e p).2 h1, (e' p h1).trans h2⟩, fun q hq => (e' q ((e q).1 hq)).trans_le (h3 q ((e q).1 hq))⟩

theorem largest_shift {E : ℤ → Prop} {f f' : ℤ → ℤ} {o : Option ℤ} (c : ℤ) (h : Largest E f o) (e : ∀ p, E p → f' p = f p + c) : Largest E f' (o.map fun v => v + c) := by
  rcases o with _ | w
  · exact h
  · obtain ⟨⟨p, h1, h2⟩, h3⟩ := h
    exact ⟨⟨p, h1, by rw [e p h1, h2]⟩, fun q hq => by have := h3 q hq; have := e q hq; show f' q ≤ w + c; omega⟩

/-- **All parts.** -/
theorem join_ok {h : ℤ} {c : ℕ} (hf : ∀ a b, 1 ≤ a → a ≤ b → b ≤ h → Largest (fun p => (a ≤ p ∧ p ≤ b) ∧ E p) v (f a b).val ∧ (f a b).cost ≤ c) :
    ∀ (N : ℕ) (a : ℤ) (P Q : List (ℤ × ℤ × ℤ)), P.length + Q.length ≤ N → 1 ≤ a → From g h a P → From k h a Q →
      Largest (fun p => (a ≤ p ∧ p ≤ h) ∧ E p) (fun p => v p + (g p + k p)) (joinT f a P Q).val ∧ (joinT f a P Q).cost ≤ (c + 1) * N + 1 := by
  intro N
  have empty : ∀ {a : ℤ}, h < a → Largest (fun p => (a ≤ p ∧ p ≤ h) ∧ E p) (fun p => v p + (g p + k p)) none := fun ha p hp => by omega
  induction N with
  | zero =>
    intro a P Q hN ha hP hQ
    have : P = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact ⟨by rw [joinT]; exact empty hP; simp, by rw [joinT]; simp; simp⟩
  | succ N ih =>
    intro a P Q hN ha hP hQ
    match P, Q with
    | [], _ => exact ⟨by rw [joinT]; exact empty hP; simp, by rw [joinT]; simp; simp⟩
    | _ :: _, [] => exact ⟨by rw [joinT]; exact empty hQ; simp, by rw [joinT]; simp; simp⟩
    | r :: P, q :: Q =>
      simp only [List.length_cons] at hN
      obtain ⟨m, hm⟩ : ∃ m, m = min r.2.1 q.2.1 := ⟨_, rfl⟩
      have m1 : a ≤ m := by rw [hm]; exact le_min hP.1.1 hQ.1.1
      have m2 : m ≤ h := by rw [hm]; exact (min_le_left _ _).trans hP.1.2
      have mr : m ≤ r.2.1 := by rw [hm]; exact min_le_left _ _
      have mq : m ≤ q.2.1 := by rw [hm]; exact min_le_right _ _
      obtain ⟨u1, u2⟩ := hf a m ha m1 m2
      have here := largest_shift (f' := fun p => v p + (g p + k p)) (r.2.2 + q.2.2) u1 fun p hp => by
        rw [hP.2.1 p hp.1.1 (hp.1.2.trans mr), hQ.2.1 p hp.1.1 (hp.1.2.trans mq)]
      obtain ⟨rest, hr⟩ : ∃ rest, rest = (if r.2.1 < q.2.1 then joinT f (r.2.1 + 1) P (q :: Q) else if q.2.1 < r.2.1 then joinT f (q.2.1 + 1) (r :: P) Q else joinT f (r.2.1 + 1) P Q) := ⟨_, rfl⟩
      have e : joinT f a (r :: P) (q :: Q) = (do tick; let o ← f a m; let o' ← rest; return maxO (o.map fun v => v + (r.2.2 + q.2.2)) o') := by rw [joinT, hr, hm]; split_ifs <;> rfl
      have key : Largest (fun p => (m + 1 ≤ p ∧ p ≤ h) ∧ E p) (fun p => v p + (g p + k p)) rest.val ∧ rest.cost ≤ (c + 1) * N + 1 := by
        rw [hr]
        split_ifs with c1 c2
        · have : m = r.2.1 := by rw [hm]; exact min_eq_left c1.le
          rw [this]
          exact ih _ P (q :: Q) (by simp only [List.length_cons]; omega) (by omega) (from_splits hP.2.2) (from_later hQ (by omega) (by omega))
        · have : m = q.2.1 := by rw [hm]; exact min_eq_right c2.le
          rw [this]
          exact ih _ (r :: P) Q (by simp only [List.length_cons]; omega) (by omega) (from_later hP (by omega) (by omega)) (from_splits hQ.2.2)
        · have e1 : r.2.1 = q.2.1 := by omega
          have : m = r.2.1 := by rw [hm, e1]; exact min_self _
          rw [this]
          exact ih _ P Q (by omega) (by omega) (from_splits hP.2.2) (by rw [e1]; exact from_splits hQ.2.2)
      rw [e]
      simp only [val_bind, cost_bind, cost_tick, val_pure, cost_pure]
      refine ⟨largest_congr (here.max key.1) (fun p => ?_) fun _ _ => rfl, ?_⟩
      · constructor
        · rintro ⟨h1, h2⟩
          rcases le_or_gt p m with h3 | h3
          · exact Or.inl ⟨⟨h1.1, h3⟩, h2⟩
          · exact Or.inr ⟨⟨h3, h1.2⟩, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨⟨h1.1, h1.2.trans m2⟩, h2⟩
          · exact ⟨⟨by omega, h1.2⟩, h2⟩
      · have := key.2
        rw [Nat.mul_succ]; omega

/-! ### One by one -/

theorem nums_ok : ∀ (k : ℕ) (p : ℤ), (numsT k p).val.length = k ∧ (∀ i, i ∈ (numsT k p).val ↔ p ≤ i ∧ i < p + k) ∧ (numsT k p).val.Pairwise (· < ·) ∧ (numsT k p).cost = k + 1
  | 0, p => ⟨rfl, fun i => by simp [numsT], by simp [numsT], rfl⟩
  | k + 1, p => by
    obtain ⟨h1, h2, h3, h4⟩ := nums_ok k (p + 1)
    simp only [numsT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons, List.mem_cons, List.pairwise_cons]
    refine ⟨by omega, fun i => ?_, ⟨fun i hi => ?_, h3⟩, by omega⟩
    · rw [h2 i]; push_cast; omega
    · have := (h2 i).1 hi; omega

theorem best_ok {l : LayerView} {x z : ℤ} {A C a c : ℤ → ℤ} {ω : ℕ} (hA : ∀ p, x ≤ (l.mk' p).2 → (l.mk' p).2 ≤ z → E p → (l.fst.old x p).val = A p ∧ (l.fst.old x p).cost ≤ ω)
    (hC : ∀ p, x ≤ (l.mk' p).2 → (l.mk' p).2 ≤ z → E p → (l.snd.old p z).val = C p ∧ (l.snd.old p z).cost ≤ ω) :
    ∀ ps : List ℤ, (∀ p ∈ ps, E p) → Largest (fun p => p ∈ ps ∧ x ≤ (l.mk' p).2 ∧ (l.mk' p).2 ≤ z) (fun p => A p + a p + (C p + c p)) (bestT l x z ps (ps.map a) (ps.map c)).val ∧
      (bestT l x z ps (ps.map a) (ps.map c)).cost ≤ (2 * ω + 1) * ps.length + 1
  | [], _ => ⟨fun p hp => by simpa using hp.1, by simp [bestT]⟩
  | p :: ps, h => by
    obtain ⟨u, w⟩ := best_ok (a := a) (c := c) hA hC ps fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, bestT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, List.length_cons]
    have hp := h p List.mem_cons_self
    by_cases c1 : x ≤ (l.mk' p).2 ∧ (l.mk' p).2 ≤ z
    · rw [if_pos c1, if_pos c1]
      obtain ⟨a1, a2⟩ := hA p c1.1 c1.2 hp
      obtain ⟨b1, b2⟩ := hC p c1.1 c1.2 hp
      rw [a1, b1]
      refine ⟨?_, by rw [Nat.mul_succ]; omega⟩
      have one : Largest (fun q => q = p) (fun p => A p + a p + (C p + c p)) (some (A p + a p + (C p + c p))) := ⟨⟨p, rfl, rfl⟩, fun q hq => by rw [hq]⟩
      refine largest_congr (one.max u) (fun q => ?_) fun _ _ => rfl
      rw [List.mem_cons]
      constructor
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, c1⟩
        · exact ⟨Or.inr h1, h2⟩
    · rw [if_neg c1, if_neg c1]
      refine ⟨?_, by rw [Nat.mul_succ]; omega⟩
      have none' : Largest (fun _ => False) (fun p => A p + a p + (C p + c p)) none := fun _ h => h
      refine largest_congr (none'.max u) (fun q => ?_) fun _ _ => rfl
      rw [List.mem_cons]
      constructor
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h2 c1
        · exact Or.inr ⟨h1, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact h.elim
        · exact ⟨Or.inr h1, h2⟩

end RangeLIS.Short.Query
