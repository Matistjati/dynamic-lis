import RangeLIS.Machine.RamIO

/-!
# The first theorem, on a word RAM

The same as `Final.IntervalLIS` at the end of `Statement.lean`, with the same numbers, but the machine is that of `Ram.lean`: a program is a list of RAM instructions, and the memory has the
number of cells that is written in `Size`, with the input in it. Of `Statement.lean` only the problem is used (`Op`, `lis`, `answer`, `Correct`) and what the bounds mean (`Each`, `bits`), not
its machine. `Ram.Play` is explained in `RamIO.lean`. This is a definition; `RamMain.lean` proves it, without hypotheses.

The memory has `N` cells, but the program can only use addresses that are words, so never more than `2 ^ w` cells.
-/

set_option autoImplicit false

namespace RangeLIS.Ram

open RangeLIS.Final (Op answer Correct Each bits)

/-- **First theorem on the RAM.** Range LIS, deterministic, for every `α` between `0` and `1`: an assignment takes `n^(1 - α + ε)` instructions and a query `n^(α + ε)`, preprocessing takes
`n^(1 + ε)` instructions, and the memory has so many cells, all times **one** factor `C · bits`, for at most `n ^ a` operations on words of `w = (1000 + 2 a) · bits` bits. `bits` is about
`log₂ (n + B)`. **There is one program for all `a`, `ε`, `α`, `n` and `B`**; `C` depends only on `a` and `ε`. The program gets the empty tape, the array, `B`, `⌈(n + 1)^α⌉` and the number `w`
of bits; it does not get `ε`, and `w` does not depend on `ε`. -/
def IntervalLIS : Prop :=
  ∃ P : Program, ∀ (a : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℕ,
    ∀ (α : ℝ) (n B : ℕ) (A : List (Option ℤ)) (policy : List ℤ → Op) (s : ℕ),
    0 ≤ α → α ≤ 1 → A.length = n → 1 ≤ n → (∀ y, some y ∈ A → |y| ≤ B) → (∀ seen, (policy seen).Ok n B) → s ≤ n ^ a →
    let w := (1000 + 2 * a) * bits n B
    let b := C * bits n B
    let N := ⌊(n : ℝ) ^ (1 + ε) * b⌋₊
    ∃ es, Play ⟨w, N⟩ P w [] A B ⌈((n : ℝ) + 1) ^ α⌉₊ policy N s es ∧
      Each ⌊(n : ℝ) ^ (1 - α + ε) * b⌋₊ ⌊(n : ℝ) ^ (α + ε) * b⌋₊ es ∧ Correct answer A es

end RangeLIS.Ram
