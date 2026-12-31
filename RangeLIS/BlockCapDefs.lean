module

public import RangeLIS.CostModel
public import RangeLIS.StaticDefs

/-!
# The static-block capped structure of R1 and R2, in the shared cost model (definitions only)

A part of a larger file of the development: only what the theorems and tests of this project use, `cellPts`.
-/

@[expose] public section

namespace RangeLIS

open Steps

/-! ### Nodes and trees of a block -/

/-- The present points of the `len` cells from `lo` on, in position order. -/
def cellPts (A : Array (Option ℤ)) : ℕ → ℕ → Steps (List Pt)
  | _, 0 => do tick; return []
  | lo, len + 1 => do
    tick
    let r ← cellPts A (lo + 1) len
    return match A.getD lo none with
      | some v => (lo, v) :: r
      | none => r

end RangeLIS
