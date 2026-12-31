import RangeLIS.Machine.RamIO

/-!
# The third theorem, on a word RAM

The same as `BelowRoom.BelowHalfLIS` (`BelowRoomClaim.lean`), but the machine is that of `Ram.lean`: a program is a list of RAM instructions, and the memory has the number of cells that is written in `Size`. At the
start the memory holds the random bits, one in each cell, then the array; the cells of both are counted. Of `Statement.lean` only the problem is used (`Op`, `answer`, `Correct`) and what the bounds mean (`Amortised`,
`bits`), not its machine. `Ram.Play` is explained in `RamIO.lean`. This is a definition; it is proved in `RamBelowJoin.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Ram

open RangeLIS.Final (Op Correct Amortised bits)

/-- **Third theorem on the RAM.** Range LIS with both operations in `n^(4/9)` instructions up to logarithms, for arrays without empty entries. The memory starts with `r = 512 (2 a + c + 12) · bits ^ 2` fair bits. The factor
is `b = C · bits ^ k`; words have `w = W · bits` bits; `bits` is about `log₂ (n + B)`.
**On every string of random bits**, for any number of operations, also after wrong answers: the memory has `n b` cells, whatever the number of operations is, and the program never uses another address; preprocessing takes at
most `n b` instructions; every single query takes at most `n^(4/9) b` instructions, and in every prefix of the run the assignments take together at most so many times their number. **For each fixed array and policy**, with
probability at least `1 - (64 (n + 2))^(-(c + 1))` all answers to the first `n ^ a` operations are right, in a run with these times.

The machine is deterministic: with the same random bits, array and policy all runs have the same operations and answers, also for different `s` (`Play.same_take` in `RamSame.lean`). The time in an event is an upper bound of the
number of instructions (`Halts`).

The program and `W`, `C`, `k` depend only on `a` and `c`. They are chosen one after the other: the program and `k` do not depend on the word size; `W` can be any number that is large enough for them; `C` is then a constant
times `W` (`Third.explicit` in `RamMainBelow.lean`).
**With numbers** (`Third.numbers` in `RamBelowNumbers.lean`): `k = 214`; every `W ≥ 12200 + 32 (a + c)`; `C = 2 ^ (4112 + 5 (a + c)) · W`. So a word has at least 12200 times as many bits as the numbers of the input: more than any computer
has in one word, but `O(log (n + B))`. All `n b` cells have addresses of `w` bits. The program gets the random bits, the array, `B` and the number `w`.

What it does not say:
* **It is about growth only.** `n^(4/9) b < n` means `n > b^(9/5)`. For the `k = 214` of the proof and `B = n` this would be so only from about `n = 2^4699` on if `C` were 1, and with the `C` of the proof (`a = c = 0`) from about
  `n = 2^12677` on. Nobody has tried to make the numbers small.
* The policy chooses each operation from the answers so far, and sees nothing else: no times, no memory, not the random bits. These stay in the memory; that the program reads them only in preprocessing is not said here. -/
def BelowHalfLIS : Prop :=
  ∀ a c : ℕ, ∃ (P : Program) (W C k : ℕ), ∀ (n B : ℕ) (A : List ℤ) (policy : List ℤ → Op), A.length = n → 1 ≤ n → (∀ y ∈ A, |y| ≤ B) →
    (∀ seen, (policy seen).Ok n B ∧ ∀ x, policy seen ≠ .assign x none) →
    let w := W * bits n B
    let b := C * bits n B ^ k
    let r := 512 * (2 * a + c + 12) * bits n B ^ 2
    let play := fun (ω : Fin r → Bool) => Play ⟨w, n * b⟩ P w ((List.ofFn ω).map Bool.toNat) (A.map some) B 0 policy (n * b)
    (∀ ω s, ∃ es, play ω s es ∧ Amortised ⌊(n : ℝ) ^ (4 / 9 : ℝ) * b⌋₊ es) ∧
    (1 - 1 / (64 * ((n : ℝ) + 2)) ^ (c + 1)) * 2 ^ r ≤ Nat.card {ω : Fin r → Bool // ∀ s ≤ n ^ a, ∃ es, play ω s es ∧ Amortised ⌊(n : ℝ) ^ (4 / 9 : ℝ) * b⌋₊ es ∧ Correct Final.answer (A.map some) es}

end RangeLIS.Ram
