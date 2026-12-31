module

public import RangeLIS.CubeOuter.SizeWords
public import RangeLIS.CubeSpace.Defs

/-!
# Every number in the state of the whole-array program: the list

**`Words.state B C A E J W`**: all numbers that the state `W` of `cubeSpace` stores are between `-B` and `B`, except
* the budgets: the one of a round of a block is at most `E`, the one of a job for the next structure at most `J`;
* the insides of the leg and short indices: at most `C`, and the sums in their stores of weighted cells at most `A` (`Words.inside`,
  `RangeLIS/CubeOuter/SizeWords.lean`).

This file and part 1 are only the list. Each definition takes one type apart by the pattern of its constructor, so every field occurs. The theorem is
`Words.stored_small` (`SizeClosed.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Words

open RangeLIS.Corridor (Later)

variable (B C A : ℤ)

/-- A logged assignment: a position and a value. -/
def op : DirectLIS.Op → Prop
  | (x, v) => (x : ℤ) ≤ B ∧ |v| ≤ B

/-- An array of the program, as a list. -/
def arr (a : Arr) : Prop := ∀ o ∈ a, opt B o

/-- What a job for the next structure will give. -/
def made (E : ℕ) : Slow.Chain BlockT × Arr → Prop
  | (g, a) => chain B C A E g ∧ arr B a

/-- The next structure: in the making, or catching up. -/
def next (E : ℕ) : Space.Next (Slow.Chain BlockT) → Prop
  | .making job a log => later (made B C A E) job ∧ arr B a ∧ ∀ o ∈ log, op B o
  | .running g a => chain B C A E g ∧ arr B a

/-- **The state of `cubeSpace`.** -/
def state (E J : ℕ) : Space.State (Slow.Chain BlockT) → Prop
  | ⟨bound, budget, serve, nxt, log, ring, age⟩ => (bound : ℤ) ≤ B ∧ budget ≤ J ∧ chain B C A E serve ∧ next B C A E nxt ∧ (∀ o ∈ log, op B o) ∧
      (∀ o ∈ ring, op B o) ∧ (age : ℤ) ≤ B

end DynLIS.CubeOuter.Words
