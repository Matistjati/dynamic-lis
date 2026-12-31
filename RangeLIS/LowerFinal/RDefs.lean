module

public import RangeLIS.LowerFinal.Defs

/-!
# `thm:lower-rand` as stated: definitions (randomised part)

A part of a larger file of the development: only what the theorems and tests of this project use, `ceilRoot`, `powQ`,
`budPreQ`, `budRunQ`.
-/

@[expose] public section

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Rand

/-! ### The algorithm -/

/-- The least `k` with `k^q ≥ m`. -/
def ceilRoot (q m : ℕ) : ℕ := if iroot q m ^ q = m then iroot q m else iroot q m + 1

/-- `⌈N^a⌉` for rational `a ≥ 0`. -/
def powQ (N : ℕ) (a : ℚ) : ℕ := ceilRoot a.den (N ^ a.num.toNat)

/-- Preprocessing budget `⌈24·KP·N^cP⌉`. -/
def budPreQ (cP : ℕ) (KP : ℚ) (N : ℕ) : ℕ := ⌈24 * KP * (N : ℚ) ^ cP⌉₊

/-- Run budget `⌈24·((N + nR)·cU·⌈N^a⌉ + (N + nC)·cU·⌈N^b⌉)⌉`. -/
def budRunQ (cU a b : ℚ) (n N R C : ℕ) : ℕ :=
  ⌈24 * (((N : ℚ) + n * R) * (cU * powQ N a) + ((N : ℚ) + n * C) * (cU * powQ N b))⌉₊

end RangeLIS.Lower.Final
