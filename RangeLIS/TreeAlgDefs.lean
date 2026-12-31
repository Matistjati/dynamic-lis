module

public import RangeLIS.SqrtAlgDefs
public import RangeLIS.StaticMain
public import RangeLIS.ProductIndexDefs

/-!
# The transposed kernel tree with stored points, every operation counted (definitions only)

A part of a larger file of the development: only what the theorems and tests of this project use, `searchS`.
-/

@[expose] public section

namespace RangeLIS.TreeAlg

open Steps SqrtAlg

/-- The least `i` in `[lo, hi)` that passes the test `P`, if `P` stays true once it is true; `hi` if none passes. -/
def searchS (P : ℕ → Steps Bool) (lo hi : ℕ) : Steps ℕ := do
  tick
  if h : lo < hi then
    let e ← P ((lo + hi) / 2)
    if e then searchS P lo ((lo + hi) / 2) else searchS P ((lo + hi) / 2 + 1) hi
  else return hi
termination_by hi - lo

end RangeLIS.TreeAlg
