module

public import RangeLIS.BelowHalf.StoreMaskRead
public import RangeLIS.BelowHalf.OrderGrid

/-!
# Part 3: the contracts fit together on the grid

A part of a larger file of the development: only what the theorems and tests of this project use, `part`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Store

open Steps DynLIS.CubeBlock Ord WaveLIS
open DynLIS.CubeOuter (Price)

variable {Z : List Point} {a b s t lo hi : ℤ} {n κ : ℕ}

/-- The scores of the strip for the sites `s … t` and the arguments `lo … hi`. -/
def part (Z : List Point) (a b s t lo hi : ℤ) : PMat :=
  gridMat Z (fun i => s ≤ i ∧ i ≤ t) (fun j => lo ≤ j ∧ j ≤ hi) (fun i => (a, i)) fun j => (b, j)

end RangeLIS.BelowHalf.Store
