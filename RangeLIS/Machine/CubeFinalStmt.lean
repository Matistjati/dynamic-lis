import RangeLIS.Machine.CubeJobs
import RangeLIS.Machine.CubeRoomRun

/-!
# The second theorem, and the two conditions of its programs

`WholeLIS`: the statement. It uses only definitions of `Statement.lean`; all other imports of this file are for `StartOk` and `StepOk`. It is proved in `CubeFinalWhole.lean` (`whole_lis`). This file has only definitions.

`StartOk`, `StepOk`: the conditions `StartSafe`, `StepSafe` of the two programs hold for the settings, tapes and states of the run that `WholeLIS` is about: the numbers fit into words, and each job that is ordered costs at
most `lim` steps. They are proved in `CubeFinalJoin.lean` (`start_ok`, `step_ok`). They speak only
* for a setting whose `lim` is above a large polynomial (`Wide`), as the word size of `WholeLIS` gives it;
* on a tape that supports a set `As` of arrays (the arrays of the run), so on a good tape;
* for the array at the start, which is in `As`; and for a state that `StateOk` (`CubeJobs.lean`) says to be right, that is stored in the machine (so its numbers fit), and an assignment in the array that stays in `As`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeFinal

open DynLIS.CubeOuter (side)
open DirectLIS (repetitions)
open Final (Tree Op Play Each Correct bits)

/-- **Second theorem.** The LIS of the whole array after every assignment: each operation is an assignment (`isAssign`), and the number that comes back with it is the length after it. The tape of random words does not
depend on the array and the policy. With probability at least `1 - n^(-e)` everything is right **and** every assignment takes `n^(1/3)` steps, after preprocessing in `n` steps and with space `n`, all times **one** factor
`C · d ^ 3 · bits ^ 47`, for at most `n ^ a` assignments. Here `d = 2 a + e + 8`; words have `(1000 + d) · bits` bits, and the tape has `64 d · bits` words, so there are `64 d (1000 + d) · bits ^ 2` random bits.
**There is one pair of programs and one `C` for all `a`, `e`, `n` and `B`.** `init` is given `B` and `d`; the word size, which programs can read, is given by `d`, `B` and the length of the array, so it tells them nothing
else. On the other tapes nothing is said, also not that the program ends. Cells may be empty at the start, but no assignment empties one. (`n = 1` is left out because the claim would be empty: the probability
would be at least `0`. For the same reason nothing is claimed for `e = 0`, not even that an answer is right.)

What it does not say:
* **It is about growth only.** Because of `bits ^ 47`, the bound `n^(1/3) b` is above `n` for all `n` up to about `2 ^ 676`, even with `C = 1`.
* The policy sees the answers, not the random words, the memory or the times. On a good tape the answers are the true lengths, so it can do no more than a fixed sequence of assignments.
* Space is the number of pairs that can be reached (`Play`). A machine with addresses has to use the dead ones again; that this can be done is another theorem. The tape is not counted. -/
def WholeLIS : Prop :=
  ∃ (init prog : Tree) (C : ℕ), ∀ (a e n B : ℕ) (A : List (Option ℤ)) (policy : List ℤ → Op) (s : ℕ),
    A.length = n → 2 ≤ n → (∀ y, some y ∈ A → |y| ≤ B) →
    (∀ seen, (policy seen).Ok n B ∧ (policy seen).isAssign ∧ ∀ x, policy seen ≠ .assign x none) → s ≤ n ^ a →
    let d := 2 * a + e + 8
    let w := (1000 + d) * bits n B
    let r := 64 * d * bits n B
    let b := C * d ^ 3 * bits n B ^ 47
    let t := ⌊(n : ℝ) ^ (1 / 3 : ℝ) * b⌋₊
    (1 - 1 / (n : ℝ) ^ e) * (2 ^ w) ^ r ≤ Nat.card {ω : Fin r → Fin (2 ^ w) //
      let tape := (List.ofFn ω).map (·.val)
      ∃ es, Play w tape tape init prog (.pair (.num B) (.num d)) A policy (n * b) (n * b) s es ∧ Each t t es ∧ Correct (fun A _ => Final.lis A) A es}

/-! ### The conditions of the two programs -/

/-- What is known of the setting `σ` in a run with `n` cells, values up to `B`, and the parameter `q` (it is `d` above). `room` and `slow` are about the constants of the programs. -/
structure Wide (σ : Setting) (n B q : ℕ) : Prop where
  whole : σ.W = σ.L
  slow : σ.Slow 2
  room : σ.Room topQ
  /-- so every number that is polynomial in `q` and `n + B` fits, also with the constants of the budgets, and a job of so many steps can be counted -/
  big : 2 ^ 700 * ((q + 1) ^ 10 * (n + B + 3) ^ 60) ≤ σ.lim
  /-- `lim` is about the root of the largest number in a word -/
  square : ∀ z : ℤ, z.natAbs < σ.lim ^ 2 → σ.fits z
  /-- Some number does not fit. This is so on every machine (`matches_real` in `CubeFinalReal.lean`), but `Setting` allows a setting where every integer fits, and there the conditions inside a block, which are inequalities
  with `2 ^ (L / 2)` (`BlocksSafe.Room`), are not known. So this field only leaves out settings that are no machine: `StartOk` and `StepOk` ask less, and `WholeLIS` does not change. -/
  real : ∃ y : ℤ, σ.fits y = false

/-- **The conditions of preprocessing hold.** -/
def StartOk : Prop := ∀ (σ : Setting) (n B q : ℕ) (words : ℕ → ℕ) (a₀ : DynLIS.Arr) (As : Finset DynLIS.Arr), 2 ≤ n → 8 ≤ q → Wide σ n B q → a₀.length = n → (∀ y, some y ∈ a₀ → |y| ≤ B) →
  let T := side (n + 3); let R := repetitions (n + 3) q; let ω := CubeRoom.table words T R
  OnTape σ R words → a₀ ∈ As → DirectLIS.Fixed.Supports T 1 n As ω → StartSafe σ T R B ω a₀

/-- **The conditions of an assignment hold**, `op`, after the assignments `ops` on the array `a₀`. This is more than `wholeLIS_of` needs: there `σ` matches the machine with the word size of `WholeLIS`, `As` are the arrays of
one run, and `W` is a state of this run. So a counterexample here would not refute `WholeLIS`. That all hypotheses can hold together: `step_possible` in `CubeFinalStep.lean`. -/
def StepOk : Prop := ∀ (σ : Setting) (n B q : ℕ) (words : ℕ → ℕ) (a₀ : DynLIS.Arr) (As : Finset DynLIS.Arr), 2 ≤ n → 8 ≤ q → Wide σ n B q → a₀.length = n → (∀ y, some y ∈ a₀ → |y| ≤ B) →
  let T := side (n + 3); let R := repetitions (n + 3) q; let ω := CubeRoom.table words T R
  OnTape σ R words → DirectLIS.Fixed.Supports T 1 n As ω →
  ∀ (ops : List (ℕ × ℤ)) (W : CubeState) (op : ℕ × ℤ), Jobs.StateOk T (T ^ 2) R n B ω As a₀ ops W → (∃ u, DataR σ (T, R, W) u) → op.1 < n → |op.2| ≤ B →
    DynLIS.CubeOuter.Space.Along As a₀ (ops ++ [op]) → StepSafe σ T R ω W op

end RangeLIS.Machine.CubeFinal
