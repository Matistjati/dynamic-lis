module

public import RangeLIS.LowerSmall.Defs
public import RangeLIS.LowerRand.Asm

/-!
# `thm:lower` and `thm:lower-rand` as stated: definitions (deterministic part)

A part of a larger file of the development: only what the theorems and tests of this project use, `iroot`.
-/

@[expose] public section

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small

/-! ### Computable block sizes -/

/-- The largest `k ≤ m` with `k^q ≤ m`. -/
def iroot (q m : ℕ) : ℕ := Nat.findGreatest (fun k => k ^ q ≤ m) m

end RangeLIS.Lower.Final
