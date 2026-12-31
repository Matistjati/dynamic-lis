module

public import RangeLIS.KernelDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Log

/-!
# Theorem U as an algorithm: definitions only

A part of a larger file of the development: only what the theorems and tests of this project use, `bsearch`.
-/

@[expose] public section

namespace RangeLIS

/-! ### Binary search -/

/-- Least `b ∈ [lo, hi)` with `P b` (correct when `P` is monotone there), `hi` if there is
none; with the number of probes of `P`. -/
def bsearch (P : ℕ → Bool) (lo hi : ℕ) : ℕ × ℕ :=
  if h : lo < hi then
    if P ((lo + hi) / 2) then
      ((bsearch P lo ((lo + hi) / 2)).1, (bsearch P lo ((lo + hi) / 2)).2 + 1)
    else
      ((bsearch P ((lo + hi) / 2 + 1) hi).1, (bsearch P ((lo + hi) / 2 + 1) hi).2 + 1)
  else (hi, 0)
termination_by hi - lo

end RangeLIS
