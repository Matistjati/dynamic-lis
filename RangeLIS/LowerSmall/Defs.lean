module

public import RangeLIS.Lower.Chain

/-!
# Theorem `thm:lower` of the paper, as stated: structures for values in `{1, …, 2N}` (definitions)

A part of a larger file of the development: only what the theorems and tests of this project use, `SmallVal`,
`SmallArr`.
-/

@[expose] public section

namespace RangeLIS.Lower.Small

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer

/-! ### Small values -/

/-- `y ∈ {1, …, 2N}`. -/
def SmallVal (N : ℕ) (y : ℤ) : Prop := 1 ≤ y ∧ y ≤ 2 * (N : ℤ)

/-- Every entry of `a` is in `{1, …, 2|a|}`. -/
def SmallArr (a : List ℤ) : Prop := ∀ y ∈ a, SmallVal a.length y

end RangeLIS.Lower.Small
