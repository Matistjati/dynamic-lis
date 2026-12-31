import RangeLIS.Curve.ERightDefs
import RangeLIS.Curve.BTold

/-!
# E3, first change: the changed intervals of one event, one for each pivot

**Paper:** `lem:right`.

`Told` (`BTold.lean`): the list `V` of a version of B4 has the changes `m p y` of the pivots `p = 0 … r - 1`, in this order.
`spread_spec`: `spreadT` writes such a list as one interval for each pivot, `(1, 0)` where nothing changes; `≲ 1 + r`.  `Told.marked`: the same with the pivots `1 … r` of E2.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Few

open Steps WaveLIS
open RangeLIS.Curve.Little
open RangeLIS.Curve.Rates (Marked)

/-! ### One interval for each pivot -/

theorem spread_nil : ∀ (n : ℕ) (p : ℤ), (spreadT n p []).val = List.replicate n (1, 0) ∧ (spreadT n p []).cost = n + 1
  | 0, _ => by simp [spreadT]
  | n + 1, p => by
    obtain ⟨a, b⟩ := spread_nil n (p + 1)
    simp only [spreadT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a, b, List.replicate_succ]
    exact ⟨trivial, by omega⟩

/-- **`spreadT`**. -/
theorem spread_spec : ∀ (n : ℕ) (p : ℤ) (V : List Shift), V.Pairwise (fun v w => v.1 < w.1) → (∀ v ∈ V, p ≤ v.1) → (spreadT n p V).val.length = n ∧ (spreadT n p V).cost ≤ n + 1 ∧
    ∀ i < n, ∀ y, (((spreadT n p V).val.getD i (1, 0)).1 ≤ y ∧ y ≤ ((spreadT n p V).val.getD i (1, 0)).2) ↔ ∃ v ∈ V, v.1 = p + i ∧ v.2.1 ≤ y ∧ y ≤ v.2.2.1
  | n, p, [], _, _ => by
    obtain ⟨a, b⟩ := spread_nil n p
    rw [a, b]
    refine ⟨List.length_replicate, le_rfl, fun i hi y => ?_⟩
    rw [List.getD_replicate _ hi]
    constructor
    · rintro ⟨h1, h2⟩; simp only at h1 h2; omega
    · rintro ⟨v, hv, -⟩; cases hv
  | 0, p, v :: V, _, _ => by simp [spreadT]
  | n + 1, p, v :: V, h1, h2 => by
    obtain ⟨s1, s2⟩ := List.pairwise_cons.1 h1
    simp only [spreadT, val_bind, cost_bind, cost_tick, val_ite, cost_ite]
    by_cases c : v.1 = p
    · obtain ⟨a, b, d⟩ := spread_spec n (p + 1) V s2 fun w hw => by have := s1 w hw; omega
      simp only [if_pos c, val_bind, val_pure, cost_bind, cost_pure, List.length_cons, a]
      refine ⟨trivial, by omega, fun i hi y => ?_⟩
      cases i with
      | zero =>
        simp only [List.getD_cons_zero, Nat.cast_zero, add_zero]
        constructor
        · intro h; exact ⟨v, List.mem_cons_self, c, h⟩
        · rintro ⟨w, hw, e, h⟩
          rcases List.mem_cons.1 hw with rfl | hw
          · exact h
          · have := s1 w hw; omega
      | succ i =>
        rw [List.getD_cons_succ, d i (by omega) y]
        constructor
        · rintro ⟨w, hw, e, h⟩; exact ⟨w, List.mem_cons_of_mem _ hw, by push_cast; omega, h⟩
        · rintro ⟨w, hw, e, h⟩
          rcases List.mem_cons.1 hw with rfl | hw
          · push_cast at e; omega
          · exact ⟨w, hw, by push_cast at e; omega, h⟩
    · have low : ∀ w ∈ v :: V, p + 1 ≤ w.1 := fun w hw => by
        have a := h2 v List.mem_cons_self
        rcases List.mem_cons.1 hw with rfl | hw
        · omega
        · have := s1 w hw; omega
      obtain ⟨a, b, d⟩ := spread_spec n (p + 1) (v :: V) h1 low
      simp only [if_neg c, val_bind, val_pure, cost_bind, cost_pure, List.length_cons, a]
      refine ⟨trivial, by omega, fun i hi y => ?_⟩
      cases i with
      | zero =>
        simp only [List.getD_cons_zero, Nat.cast_zero, add_zero]
        constructor
        · rintro ⟨g1, g2⟩; omega
        · rintro ⟨w, hw, e, -⟩; have := low w hw; omega
      | succ i =>
        rw [List.getD_cons_succ, d i (by omega) y]
        have e : ∀ w : Shift, w.1 = p + 1 + (i : ℤ) ↔ w.1 = p + ((i + 1 : ℕ) : ℤ) := fun w => by push_cast; omega
        simp only [e]

/-- The intervals of the list, with the pivots `1 … r`. -/
theorem _root_.RangeLIS.Curve.Little.Told.marked {r : ℕ} {V : List Shift} {m : ℤ → ℤ → Prop} (h : Told r V m) : ((spreadT r 0 V).val.length : ℤ) = r ∧ (spreadT r 0 V).cost ≤ r + 1 ∧
    ∀ k y : ℤ, 1 ≤ k → k ≤ r → (Marked (spreadT r 0 V).val k y ↔ m (k - 1) y) := by
  obtain ⟨a, b, c⟩ := spread_spec r 0 V h.sorted fun v hv => (h.inside v hv).1
  refine ⟨by rw [a], b, fun k y h1 h2 => ?_⟩
  unfold Marked
  rw [c (k - 1).toNat (by omega) y, h.mem (k - 1) y]
  have e : (0 : ℤ) + ((k - 1).toNat : ℤ) = k - 1 := by omega
  rw [e]

end RangeLIS.Curve.Few
