module

public import RangeLIS.LowerWhole.TapesMeasureDefs

/-!
# Projection of the fair product measure to a finite prefix

A prescribed string of length `n` has probability `2⁻ⁿ`. Projecting first gives
the counting formulas for every prefix event and every truncated charge.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole.Tapes.FairTape

open RangeLIS.Lower.Rand MeasureTheory Finset
open scoped ENNReal

instance : IsProbabilityMeasure law := by unfold law; infer_instance

theorem measurable_first (n : ℕ) : Measurable (first n) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply i.val

theorem segment_add (n m : ℕ) (u : Tape) :
    segment (n + m) u = segment n u ++ segment m (fun i => u (n + i)) := by
  unfold segment
  rw [List.ofFn_add]
  rfl

theorem projected (n : ℕ) :
    law.map (first n) = ProbabilityTheory.uniformOn Set.univ := by
  apply Measure.ext_of_singleton
  intro x
  let g : Tape := fun i => if h : i < n then x ⟨i, h⟩ else false
  have he : first n ⁻¹' {x} = Set.pi (↑(range n) : Set ℕ) (fun i => {g i}) := by
    ext u
    change first n u = x ↔ ∀ i ∈ range n, u i = g i
    constructor
    · intro h i hi
      have ht := mem_range.mp hi
      simpa only [first, g, dite_eq_left ht] using congrFun h ⟨i, ht⟩
    · intro h
      funext i
      simpa only [first, g, dite_eq_left i.isLt] using h i (mem_range.mpr i.isLt)
  rw [Measure.map_apply (measurable_first n) (measurableSet_singleton _), he,
    law, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
  have hb (i : ℕ) : ProbabilityTheory.uniformOn (Set.univ : Set Bool) {g i} = (2 : ℝ≥0∞)⁻¹ := by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
    simp
  rw [Finset.prod_congr rfl fun i _ => hb i]
  simp [Bits, ← ENNReal.inv_pow]

theorem event (n : ℕ) (p : Bits n → Prop) :
    law.real {u | p (first n u)} = pr p := by
  classical
  let s := {x | p x}
  have hs : MeasurableSet s := (Set.toFinite s).countable.measurableSet
  change (law (first n ⁻¹' s)).toReal = _
  rw [← Measure.map_apply (measurable_first n) hs, projected,
    ProbabilityTheory.uniformOn_univ, Measure.count_apply_finite s (Set.toFinite s), ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, pr]
  simp [s]

theorem average (n : ℕ) (g : Bits n → ℕ) :
    (∫⁻ u, (g (first n u) : ℝ≥0∞) ∂law) =
      ENNReal.ofReal (ex (fun x => (g x : ℝ))) := by
  have hm : Measurable (fun x => (g x : ℝ≥0∞)) := measurable_of_countable _
  rw [← lintegral_map hm (measurable_first n), projected, lintegral_fintype, ex,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_sum_of_nonneg (by
      intro i _; exact Nat.cast_nonneg _)]
  have he (x : Bits n) : ProbabilityTheory.uniformOn (Set.univ : Set (Bits n)) {x} =
      (Fintype.card (Bits n) : ℝ≥0∞)⁻¹ := by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, one_div]
  simp only [he, ENNReal.ofReal_natCast, ← Finset.sum_mul, div_eq_mul_inv]

end RangeLIS.Lower.Whole.Tapes.FairTape
