import RangeLIS.Curve.LTextOrdered
import RangeLIS.Curve.HWitness
import RangeLIS.Curve.MTextTerms

/-!
# Two small facts that join the lemmas of the text

**Paper:** `def:certified`, `lem:term-tests`, `lem:dates`.

* `lem_cells_low`: lem:cells, "at most one is low, and it has `Λ < 2V`": the low pairs of the crossing are the pairs of ONE rectangle, or there are none (`low_product`: they are a product of starts and ends).
* `tiny_dense`: the group of `HWitness` satisfies `DenseHigh`, so the hypotheses of `thm_ordered_maxima` can hold together.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open RangeLIS.Curve.Sample
open RangeLIS.PaperText.Below

/-- lem:cells, "at most one is low, and it has `Λ < 2V`". -/
theorem low_product (N : Node) {x j x' j' : ℤ} (h : N.Low x j) (h' : N.Low x' j') : N.Low x j' ∧ N.T x j' < 2 * N.V :=
  have q : N.Low x j' := ⟨h.1, h'.2⟩
  ⟨q, low_length q⟩

/-- **lem:cells**: "At most one is *low*, and it has `Λ < 2V`."  Either no pair of the crossing is low, or the low pairs are exactly the pairs of one rectangle `r`, and `Λ = T₀(x₁, z₂) < 2V`. -/
theorem lem_cells_low (N : Node) : (∀ x j, N.Crosses x j → ¬ N.Low x j) ∨ ∃ r : Sample.Rect, (∀ x j, r.Has x j ↔ N.Crosses x j ∧ N.Low x j) ∧ (r.x₁ ≤ r.x₂ ∧ r.z₁ ≤ r.z₂) ∧ N.T r.x₁ r.z₂ < 2 * N.V := by
  by_cases h : ∃ x j, N.Crosses x j ∧ N.Low x j
  swap
  · push Not at h; exact Or.inl h
  obtain ⟨x, j, ⟨⟨a1, a2⟩, a3, a4⟩, l1, l2⟩ := h
  obtain ⟨x₁, ⟨p1, p2, p3⟩, p4⟩ := Int.exists_least_of_bdd (P := fun y => N.α ≤ y ∧ y < mid N.α N.β ∧ N.T y (mid N.α N.β) < N.V) ⟨N.α, fun _ h => h.1⟩ ⟨x, a1, a2, l1⟩
  obtain ⟨z₂, ⟨q1, q2, q3⟩, q4⟩ := Int.exists_greatest_of_bdd (P := fun y => mid N.α N.β ≤ y ∧ y ≤ N.β ∧ N.T (mid N.α N.β) y < N.V) ⟨N.β, fun _ h => h.2.1⟩ ⟨j, a3, a4, l2⟩
  refine Or.inr ⟨⟨x₁, mid N.α N.β - 1, mid N.α N.β, z₂⟩, fun y k => ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ?_, fun ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ => ?_⟩, ⟨by show x₁ ≤ mid N.α N.β - 1; omega, q1⟩, (low_product N ⟨p3, q3⟩ ⟨p3, q3⟩).2⟩
  · have h1 : x₁ ≤ y := h1
    have h2 : y ≤ mid N.α N.β - 1 := h2
    have h3 : mid N.α N.β ≤ k := h3
    have h4 : k ≤ z₂ := h4
    exact ⟨⟨⟨by omega, by omega⟩, h3, by omega⟩, (tr_mono_start h1).trans_lt p3, (tr_mono_end h4).trans_lt q3⟩
  · have := p4 y ⟨h1, h2, h5⟩
    have := q4 k ⟨h3, h4, h6⟩
    exact ⟨⟨by show x₁ ≤ y; omega, by show y ≤ mid N.α N.β - 1; omega⟩, h3, by show k ≤ z₂; omega⟩

open RangeLIS.Curve.High in
theorem tiny_dense : DenseHigh tiny 1 0 ∧ (2 + depths tiny : ℝ) * 0 < 1 := by
  obtain ⟨-, d, -⟩ := tiny_ok
  refine ⟨⟨⟨le_rfl, fun c _ => ?_⟩, d.covered, fun i x h1 h2 h3 c h4 h5 => ?_⟩, by simp⟩
  · simp [tiny]
  · have := Nat.le_zero.1 (d.few i x h1 h2 h3 c h4 h5)
    simp only [zero_mul]
    exact le_of_eq (by exact_mod_cast (by convert this))

end RangeLIS.Curve.Text
