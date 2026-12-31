module

public import RangeLIS.UpdateDefs
public import RangeLIS.InstanceRun

/-!
# The transposed capped kernel tree (definitions only)

A part of a larger file of the development: only what the theorems and tests of this project use, `inPos`, `posC`.
-/

@[expose] public section

namespace RangeLIS

/-! ### Layer 1: the position kernel, from the specification -/

/-- Is the point's position in `[a, b)`? On the position grid this is the grid window `(a, b]`. -/
def inPos (a b : ℕ) (p : Pt) : Bool := decide (a ≤ p.1 ∧ p.1 < b)

/-- The τ-capped position-window matrix of a point list (in position order) on the position
grid: `min(τ, LIS of the values of the points at positions a .. b−1)`. -/
def posC (τ : ℕ) (D : List Pt) (a b : ℕ) : ℕ :=
  min (lis ((D.filter (inPos a b)).map Prod.snd)) τ

end RangeLIS
