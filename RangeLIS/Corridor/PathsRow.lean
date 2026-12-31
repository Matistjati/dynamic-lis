module

public import RangeLIS.Corridor.PathsMono

/-!
# The restricted dynamic programme

A part of a larger file of the development: only what the theorems and tests of this project use, `le_of_le`,
`pathVal_snoc`, `joins_step`, `low`, `isPath`, `mk`, `first`, `KeepRows`, `pred`.
-/

@[expose] public section

namespace RangeLIS.Corridor

/-! ### Paths and compositions, one transfer more -/

theorem IsPath.le_of_le {k : ℕ} {p : ℕ → ℕ} {x z : ℕ} (h : IsPath k p x z) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) : p i ≤ p j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.2.2 j (by omega))

theorem pathVal_snoc (A : ℕ → ℕ → ℕ → ℤ) (k : ℕ) (p : ℕ → ℕ) :
    pathVal A (k + 1) p = pathVal A k p + A k (p k) (p (k + 1)) := Finset.sum_range_succ _ _

/-- One more transfer: the best split at the last boundary. -/
theorem joins_step {A : ℕ → ℕ → ℕ → ℤ} {t : ℕ} {P P' : ℕ → ℕ → ℤ} (h : Joins A t P) (h' : Joins A (t + 1) P') {x z : ℕ}
    (hxz : x ≤ z) : P' x z = opt (fun s => P x s + A t s z) x z := by
  have key : ∀ s, x ≤ s → s ≤ z → P x s + A t s z ≤ P' x z := by
    intro s h1 h2
    obtain ⟨q, ⟨q0, q1, q2⟩, q3⟩ := (h x s h1).2
    have hr := (h' x z hxz).1 (fun i => if i ≤ t then q i else z) ⟨by simp [q0], by simp, fun i hi => ?_⟩
    · rw [pathVal_snoc] at hr
      have e : pathVal A t (fun i => if i ≤ t then q i else z) = pathVal A t q := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi := Finset.mem_range.mp hi
        simp [hi.le, Nat.succ_le_of_lt hi]
      rw [e, q3] at hr
      simpa [q1] using hr
    · rcases Nat.lt_or_ge i t with h3 | h3
      · simpa [h3.le, Nat.succ_le_of_lt h3] using q2 i h3
      · have h3 : i = t := by omega
        subst h3
        simpa [q1] using h2
  obtain ⟨p, hp, hv⟩ := (h' x z hxz).2
  have a1 : x ≤ p t := by rw [← hp.1]; exact hp.le_of_le (Nat.zero_le t) (Nat.le_succ t)
  have a2 : p t ≤ z := by rw [← hp.2.1]; exact hp.le_of_le (Nat.le_succ t) le_rfl
  have a3 := (h x (p t) a1).1 p ⟨hp.1, rfl, fun i hi => hp.2.2 i (by omega)⟩
  have a4 : P' x z = P x (p t) + A t (p t) z := by
    refine le_antisymm ?_ (key _ a1 a2)
    rw [← hv, pathVal_snoc, hp.2.1]
    linarith
  rw [a4]
  exact (opt_eq (f := fun s => P x s + A t s z) a1 a2 fun s h1 h2 => (key s h1 h2).trans a4.le).symm

theorem Canon.low {A P : ℕ → ℕ → ℕ → ℤ} {k : ℕ} {β : ℕ → ℤ} {b : Box} {p : ℕ → ℕ} {x : ℕ} (h : Canon A k P β b p x) {t : ℕ}
    (ht : t ≤ k) : x ≤ p t := by
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · exact h.1.ge
  · rcases Nat.lt_or_ge t k with h1 | h1
    · exact (h.2.2 t h0 h1).1.1
    · rw [le_antisymm ht h1]; exact (le_max_left _ _).trans h.2.1.1.1

/-- A canonical path is a path. -/
theorem Canon.isPath {A P : ℕ → ℕ → ℕ → ℤ} {k : ℕ} {β : ℕ → ℤ} {b : Box} {p : ℕ → ℕ} {x : ℕ} (h : Canon A k P β b p x) :
    IsPath k p x (p k) := by
  refine ⟨h.1, rfl, fun t ht => ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · rw [h.1]; exact h.low ht
  · exact (h.2.2 t h0 ht).1.2

/-! ### Rows that lose no optimum -/

/-- Rows for the start `x`: only `x` at boundary `0`, and the greatest best predecessor of a height in a row is in the row before. -/
structure KeepRows (A : ℕ → ℕ → ℕ → ℤ) (k : ℕ) (P : ℕ → ℕ → ℕ → ℤ) (x : ℕ) (lo hi : ℕ → ℕ) : Prop where
  first : lo 0 = x ∧ hi 0 = x
  low : ∀ t ≤ k, x ≤ lo t
  pred : ∀ t, 1 ≤ t → t < k → ∀ z s, lo (t + 1) ≤ z → z ≤ hi (t + 1) →
    IsGreatest (fun s => P t x s + A t s z) x z s → lo t ≤ s ∧ s ≤ hi t

end RangeLIS.Corridor
