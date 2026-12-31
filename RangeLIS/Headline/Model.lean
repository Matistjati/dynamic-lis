module

public import RangeLIS.KTreeRun
public import RangeLIS.Steps
public import RangeLIS.BlockCapDefs
public import DynLIS.PrefixQueryCorrect

/-!
# Headline theorems: the shared vocabulary

A part of a larger file of the development: only what the theorems and tests of this project use, `prob`.
-/

@[expose] public section

namespace RangeLIS.Headline

open RangeLIS Finset

variable {Ω : Type*}

/-! ### Correctness of a randomised structure -/

open Classical in
/-- The probability of `p ω` for `ω` uniform in the finite set `space`. -/
noncomputable def prob (space : Finset Ω) (p : Ω → Prop) : ℝ :=
  ((space.filter p).card : ℝ) / space.card

end RangeLIS.Headline
