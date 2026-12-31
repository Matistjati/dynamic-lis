module

public import RangeLIS.PrefixAlg
public import RangeLIS.Headline.Model
public import RangeLIS.BlockCapCostTree
public import RangeLIS.BlockCapTree

/-!
# The structure of R2 with stored pivots: what the theorems with exponents say (definitions only)

A part of a larger file of the development: only what the theorems and tests of this project use, `lg`.
-/

@[expose] public section

namespace RangeLIS.PivotAlg

open Headline Finset

/-- `⌊log₂(n + 2)⌋ + 1`, at least `2`. -/
def lg (n : ℕ) : ℕ := Nat.log 2 (n + 2) + 1

end RangeLIS.PivotAlg
