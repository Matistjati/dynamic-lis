module

public import RangeLIS.Spec
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Window matrices on a key grid, and their kernels (definitions only)

A part of a larger file of the development: only what the theorems and tests of this project use, `kAt`.
-/

@[expose] public section

namespace RangeLIS

/-! ### The grid of an actual point list -/

/-- The key at grid index `i` of the universe `ks`: `⊥` (`−∞`) at `0`, else `ks[i−1]`. -/
def kAt (ks : List Key) (i : ℕ) : WithBot Key :=
  if i = 0 then ⊥ else ((ks[i - 1]? : Option Key) : WithBot Key)

end RangeLIS
