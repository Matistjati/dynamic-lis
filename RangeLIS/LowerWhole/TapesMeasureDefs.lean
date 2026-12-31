module

public import RangeLIS.LowerWhole.TapesLimits
public import Mathlib.Probability.ProductMeasure

/-!
# Infinite fair tapes

An independent interpretation of the finite-prefix hypotheses in `TapesDefs`. Here
the random tape is an actual sequence of independent fair bits with the product measure.
Use the nonnegative extended integral so divergence is charged infinite time. The
headline theorems use only counting on finite types.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole.Tapes.FairTape

open MeasureTheory
open scoped ENNReal

abbrev Tape := ℕ → Bool

noncomputable def law : Measure Tape :=
  Measure.infinitePi fun _ : ℕ => ProbabilityTheory.uniformOn (Set.univ : Set Bool)

def first (n : ℕ) (u : Tape) : Bits n := fun i => u i.val

def segment (n : ℕ) (u : Tape) := List.ofFn (first n u)

variable (f : List Bool → Result)

/-- The time of the fixed stream on a single tape, including preprocessing. -/
noncomputable def time (u : Tape) : ℝ≥0∞ := ⨆ n, ((f (segment n u)).2 : ℝ≥0∞)

/-- Eventually the simulation finishes with the requested answer. -/
def success (j r : ℕ) : Set Tape := {u | ∃ n, Cert f j r (segment n u)}

def Replies (out : List ℕ) : Prop :=
  ∀ (j : ℕ) (hj : j < out.length), 2 / 3 ≤ law.real (success f j out[j])

def Budget (E : ℝ) : Prop :=
  0 ≤ E ∧ (∫⁻ u, time f u ∂law) ≤ ENNReal.ofReal E

def Agrees : Prop :=
  (∀ out, Answers f out ↔ Replies f out) ∧ (∀ E, Expected f E ↔ Budget f E) ∧
  (∀ E, Expected f E → ∀ᵐ u ∂law, ∃ n, (f (segment n u)).2 < n)

end RangeLIS.Lower.Whole.Tapes.FairTape
