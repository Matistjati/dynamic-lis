import RangeLIS.Machine.RamIO

/-!
# The second theorem, on a word RAM

The same as `CubeFinal.WholeLIS` (`CubeFinalStmt.lean`), with the same numbers, but the machine is that of `Ram.lean`: a program is a list of RAM instructions, and the memory has the number of cells
that is written in `Size`. At the start the memory holds the random words, then the array; the cells of both are counted. Of `Statement.lean` only the problem is used (`Op`, `lis`, `Correct`) and what the
bounds mean (`Each`, `bits`), not its machine. `Ram.Play` is explained in `RamIO.lean`. This is a definition; `RamMainWhole.lean` proves it, without hypotheses.
-/

set_option autoImplicit false

namespace RangeLIS.Ram

open RangeLIS.Final (Op Correct Each bits)

/-- **Second theorem on the RAM.** The LIS of the whole array after every assignment: each operation is an assignment (`isAssign`), and the number that comes back with it is the length after it. The memory
starts with `r` random words of `w` bits, which do not depend on the array and the policy. With probability at least `1 - n^(-e)` everything is right **and** every assignment takes `n^(1/3)` instructions, after
preprocessing in `n` instructions and with `n` cells of memory, all times **one** factor `C · d ^ 3 · bits ^ 47`, for at most `n ^ a` assignments. Here `d = 2 a + e + 8`, `bits` is about `log₂ (n + B)`,
`w = (1000 + d) · bits` and `r = 64 d · bits`, so there are `64 d (1000 + d) · bits ^ 2` random bits.
**There is one program and one `C` for all `a`, `e`, `n` and `B`.** The program gets the random words, the array, `r`, `n`, `B`, `d` and the number `w` of bits. So this is
**Monte Carlo, also for time and memory**: on the other random words nothing is said, also not that the program halts. Entries may be empty at the start, but no assignment empties one. (`n = 1` is left out because the claim would be empty: the probability
would be at least `0`. For the same reason nothing is claimed for `e = 0`, not even that an answer is right.)

What it does not say:
* **It is about growth only.** Because of `bits ^ 47`, the bound `n^(1/3) b` is above `n` for all `n` up to about `2 ^ 676`, even with `C = 1`, and with the proved `C = 2 ^ 1000` up to about `n = 2 ^ 2300`.
* The policy sees the answers, not the random words, the memory or the times. On good random words the answers are the true lengths, so it can do no more than a fixed sequence of assignments.

The proof gives `C = 2 ^ 1000`, whatever `a`, `e`, `n` and `B` are (`Second.explicit` in `RamMainWhole.lean`). With this `C` all `n b` cells have addresses of `w` bits. -/
def WholeLIS : Prop :=
  ∃ (P : Program) (C : ℕ), ∀ (a e n B : ℕ) (A : List (Option ℤ)) (policy : List ℤ → Op) (s : ℕ),
    A.length = n → 2 ≤ n → (∀ y, some y ∈ A → |y| ≤ B) →
    (∀ seen, (policy seen).Ok n B ∧ (policy seen).isAssign ∧ ∀ x, policy seen ≠ .assign x none) → s ≤ n ^ a →
    let d := 2 * a + e + 8
    let w := (1000 + d) * bits n B
    let r := 64 * d * bits n B
    let b := C * d ^ 3 * bits n B ^ 47
    let t := ⌊(n : ℝ) ^ (1 / 3 : ℝ) * b⌋₊
    (1 - 1 / (n : ℝ) ^ e) * (2 ^ w) ^ r ≤ Nat.card {ω : Fin r → Fin (2 ^ w) //
      let tape := (List.ofFn ω).map (·.val)
      ∃ es, Play ⟨w, n * b⟩ P w tape A B d policy (n * b) s es ∧ Each t t es ∧ Correct (fun A _ => Final.lis A) A es}

end RangeLIS.Ram
