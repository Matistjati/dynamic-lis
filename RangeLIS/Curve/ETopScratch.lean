import RangeLIS.CubeOuter.CutTails
import RangeLIS.BelowHalf.Service

/-!
# Small `n`: from scratch (definitions only)

**Paper:** a statement of the longer text (`thm:main`), `sec:epochs`.

"For smaller `n` we compute every answer from scratch."  The state is the array.  A query copies its cells and runs patience sorting with a search tree for the tails (`O2.push`, the program of the library; one search, one deletion, one insertion for each number).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open Steps
open RangeLIS.BelowHalf (Service)

/-- The cells `l, …, l + k - 1`, in front of `acc`. -/
def partT (M : Array ℤ) (l : ℕ) : ℕ → List ℤ → Steps (List ℤ)
  | 0, acc => do tick; return acc
  | k + 1, acc => do tick; partT M l k (M.getD (l + k) 0 :: acc)

/-- Patience sorting: the tails of what came before, and the numbers that follow. -/
def tailsT : List ℤ → Ordnode ℤ → Steps (Ordnode ℤ)
  | [], t => do tick; return t
  | z :: L, t => do
    tick
    let t' ← DynLIS.CubeOuter.O2.push z t
    tailsT L t'

/-- **The structure for small `n`.** -/
def scratch : Service (List Bool) where
  State := Array ℤ
  start _ L := toArrayL L
  assign M p v := writeA M p v
  ask M l r := do
    tick
    if r < l then return 0 else
      let L ← partT M l (r + 1 - l) []
      let t ← tailsT L .nil
      tick
      return Ordnode.size t

end RangeLIS.Curve.Top
