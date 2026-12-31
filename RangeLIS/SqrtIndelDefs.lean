module

public import RangeLIS.SqrtAlgDefs

/-!
# The √N structure under insertions and deletions, with every operation counted (definitions only)

A part of a larger file of the development: only what the theorems and tests of this project use, `Op`, `del`, `ins`,
`insL`, `delL`, `digitsS`.
-/

@[expose] public section

namespace RangeLIS.SqrtIndel

open Steps SqrtAlg

/-- An operation: insert the value `y` in front of the element with number `i` (at the end for `i = n`), or delete the
element with number `i`. Elements are numbered from 0. -/
inductive Op where
  | ins (i : ℕ) (y : ℤ)
  | del (i : ℕ)

/-! ### One block changes -/

/-- Insert `y` in front of the element with number `i` of a list. -/
def insL (y : ℤ) : ℕ → List ℤ → Steps (List ℤ)
  | _, [] => do tick; return [y]
  | 0, z :: l => do tick; return y :: z :: l
  | i + 1, z :: l => do tick; let r ← insL y i l; return z :: r

/-- Delete the element with number `i` of a list; the element is returned too. -/
def delL : ℕ → List ℤ → Steps (Option ℤ × List ℤ)
  | _, [] => do tick; return (none, [])
  | 0, z :: l => do tick; return (some z, l)
  | i + 1, z :: l => do tick; let r ← delL i l; return (r.1, z :: r.2)

/-! ### The lengths of the blocks -/

/-- The number of binary digits of `n`. -/
def digitsS (n : ℕ) : Steps ℕ := do
  tick
  if n = 0 then return 0
  else
    let r ← digitsS (n / 2)
    return r + 1
termination_by n
decreasing_by omega

end RangeLIS.SqrtIndel
