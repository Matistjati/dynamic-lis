module

public import RangeLIS.Headline.CubeTime
public import Tests.Lib.CubeRuns
public meta import RangeLIS.Headline.CubeTime
public meta import Tests.Lib.CubeRuns

/-!
# Tests of `RangeLIS.Headline.CubeTime`: the statement, and the program `cubeOps` against brute force

**The statement.** `Claim` is the first half of the theorem, copied, for any structure. Proved here:
1. `brute_good`: the contract `ChainGood` can be met by a structure that recomputes the LIS and **says** that this costs nothing. So the conclusion
   alone says nothing about an algorithm: it must be the counted program `cubeOps`, whose steps are checked by reading and by `Checks/Charges.lean`.
2. `zero_fails`: a structure that always answers 0 does not satisfy the conclusion.
3. `slow_fails`: a structure with right answers that pays one step for every cell at every assignment does not satisfy it: the time is claimed.

**The program.** Runs of `ops` (`Tests/Lib/CubeRuns.lean`), which is `cubeOps` for the constants of the algorithm (`ops_real`, by `rfl`), in the
interpreter, compared after every assignment with brute force: the answer and the tails at every boundary. Every
expected line fails the file if it is not met.
1. The real constants (blocks of 25 cells): no answer is wrong. With 400 no pivot is needed in arrays of this size, so this does not test the
   sampling.
2. Small constants (1 in place of 400, `T = 2`, `M = 8`): right with every rank on the tape, and wrong without ranks. So pivots decide answers here.
3. Planted errors must be seen. One of them needs an array of its own, `rise` (below).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Headline.CubeTimeTest

open DynLIS.CubeOuter DirectLIS

def Claim (k : ℕ) {State : ℕ → ℕ → ℕ → Type} (O : ∀ T M R, ChainOps (State T M R) M R) : Prop :=
  ∀ a e : ℕ, ∃ C : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ((w * R : ℕ) : ℝ) ≤ C * Real.log n ^ 2 ∧
      ∀ (B : ℕ) (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ seen, |(policy seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          Fine (O T (T ^ 2) R) B a₀ policy s (n * (C * Real.log (n + B) ^ k)) (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ k) T words

/-- It is the statement of the theorem. -/
example : Claim 46 fun T M R => cubeOps T M R := CubeTime.1

/-- It is the statement of the conditional theorem. -/
example {State : ℕ → ℕ → ℕ → Type} (O : ∀ T M R, ChainOps (State T M R) M R) {P : Price} {c : ℕ} (hc : 1 ≤ c)
    (good : ∀ T R, 5 ≤ T → ChainGood (O T (T ^ 2) R) P T c) : Claim (P.e + 2) O := (cubeTime_of O rfl hc good).1

/-- Right answers from the definition; every assignment is said to cost `f` of the number of cells, preprocessing nothing. -/
def brute (f : ℕ → ℕ) (M R : ℕ) : ChainOps DynLIS.Arr M R :=
  ⟨fun _ _ a => ⟨a, 0⟩, fun _ a o => ⟨(apply a o, DynLIS.lis (DynLIS.vals (apply a o))), f a.length⟩⟩

theorem brute_good (T M R c : ℕ) : ChainGood (brute (fun _ => 0) M R) ⟨0, 0⟩ T c := by
  intro adv a₀ s B ω _ _ _ _ _
  have key : ∀ (s : ℕ) (a : DynLIS.Arr) (h : List ℕ), play (brute (fun _ => 0) M R) adv ω s a h = (truth adv a h s, 0) := by
    intro s
    induction s with
    | zero => intro a h; rfl
    | succ s ih =>
      intro a h
      have e := ih (apply a (adv h)) (DynLIS.lis (DynLIS.vals (apply a (adv h))) :: h)
      unfold brute at e
      simp [play, brute, truth, e]
  refine ⟨Nat.zero_le _, ?_, ?_⟩
  · exact congrArg Prod.fst (key s a₀ [])
  · exact (congrArg Prod.snd (key s a₀ [])).le.trans (Nat.zero_le _)

/-- The hypothesis can be met, so both theorems speak about something. -/
example : Claim 2 fun _ M R => brute (fun _ => 0) M R := (cubeTime_of _ rfl le_rfl fun T R _ => brute_good T (T ^ 2) R 1).1

theorem prob_none {Ω : Type*} {space : Finset Ω} {p : Ω → Prop} (h : ∀ ω, ¬ p ω) : prob space p = 0 := by
  classical
  unfold prob
  rw [Finset.filter_eq_empty_iff.mpr fun ω _ => h ω]
  simp

/-- Always answers 0, at no cost. -/
def zero (M R : ℕ) : ChainOps Unit M R := ⟨fun _ _ _ => ⟨(), 0⟩, fun _ _ _ => ⟨((), 0), 0⟩⟩

theorem zero_fails (k : ℕ) : ¬ Claim k fun _ M R => zero M R := by
  intro h
  obtain ⟨C, h⟩ := h 1 1
  have := (h [none, none] 2 rfl le_rfl).2 5 (fun _ => (0, 5)) 1 (by simp) (by simp) (by norm_num)
  rw [prob_none] at this
  · norm_num at this
  · rintro words ⟨right, -⟩
    refine right ⟨0, by decide, ?_⟩
    change some 0 ≠ some (DynLIS.lis (DynLIS.vals (DynLIS.applyOps [none, none] [(0, 5)])))
    decide

theorem slow_fails (k : ℕ) : ¬ Claim k fun _ M R => brute id M R := by
  intro h
  obtain ⟨C, h⟩ := h 1 1
  obtain ⟨K, K0, rate⟩ := O8.log_rate k 0 (show (0 : ℝ) < 1 / 3 by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (max C 0 * K)
  let n := (m + 2) ^ 3
  have h2 : 2 ≤ n := (show 2 ≤ m + 2 by omega).trans (Nat.le_self_pow (by decide) _)
  have := (h (List.replicate n none) n (by simp) h2).2 (n ^ 0) (fun _ => (0, 0)) 1 (by simp) (by simp) (by rw [pow_one]; omega)
  rw [prob_none] at this
  · have n2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have : (1 : ℝ) / (n : ℝ) ^ 1 ≤ 1 / 2 := by rw [pow_one]; exact one_div_le_one_div_of_le (by norm_num) n2
    linarith
  · rintro words ⟨-, -, steps⟩
    have s1 := steps 1 le_rfl
    have cost : (cubeRun (brute id (side (n + 3) ^ 2) (repetitions (n + 3) (2 * 1 + 8 + 1))) (n ^ 0) (List.replicate n none)
        (fun _ => (0, 0)) (side (n + 3)) words 1).2 = n := by simp [cubeRun, play, brute]
    rw [cost] at s1
    have root : (n : ℝ) ^ (1 / 3 : ℝ) = m + 2 := by
      have : (n : ℝ) = ((m : ℝ) + 2) ^ (3 : ℕ) := by simp only [n]; push_cast; ring
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have cube : (n : ℝ) = ((m : ℝ) + 2) ^ 3 := by simp only [n]; push_cast; ring
    have l := rate n h2
    rw [root] at l s1
    have l0 : 0 ≤ Real.log (n + (n ^ 0 : ℕ)) ^ k := pow_nonneg (Real.log_nonneg (by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h2
      have := Nat.cast_nonneg (α := ℝ) (n ^ 0); linarith)) k
    have m0 : (0 : ℝ) < m + 2 := by positivity
    have up : C * (m + 2) * Real.log (n + (n ^ 0 : ℕ)) ^ k ≤ max C 0 * (m + 2) * (K * (m + 2)) := by
      have := le_max_left C 0
      have := le_max_right C 0
      gcongr
    have : ((m : ℝ) + 2) ^ 3 ≤ max C 0 * K * (m + 2) ^ 2 := by
      rw [← cube]; push_cast at s1 up ⊢; linarith
    have : max C 0 * K * (m + 2) ^ 2 < (m + 2) * (m + 2) ^ 2 := by gcongr; linarith
    nlinarith

end RangeLIS.Headline.CubeTimeTest

/-! ### Runs of the program -/

namespace Smoke.Cube

/-- Print the counters; fail if the run is not as expected. -/
def expect (name : String) (right : Bool) (run : Unit → Tally) : IO Unit := do
  let t₀ ← IO.monoMsNow
  let t := run ()
  let ok := t.wrong = 0 ∧ t.badTails = 0
  IO.println s!"{name}: {t.str}"
  IO.println s!"  {(← IO.monoMsNow) - t₀} ms"
  if t.tooBig ≠ 0 then throw (IO.userError s!"{name}: not a test")
  if right then unless ok do throw (IO.userError s!"{name}: WRONG")
  else if ok then throw (IO.userError s!"{name}: the error was not seen")

/-- The first pivot of every window, or none: rank `ρ` in one repetition. -/
def onlyRank (ρ : ℕ) : DirectLIS.Tape (DirectLIS.Shared.Scale 8) 1 := fun _ _ => ρ

/-- Three points below, then ways to go on. If 45 comes to cell 5, chains through the first point grow at the columns 46 and 47 only: not at 45, the
first key that the walk looks at, and not at 48, the last one for which this pivot is responsible. The only test that sees it is the one at the
first key where the second half of the pivot grew. The answer goes from 5 to 6, by `12 16 20 45 46 47` with the last point in the next block. -/
def rise : Array (Option ℤ) := #[some 12, some 16, some 20, some 47, some 48, none, some 46, some 44, some 47]

def riseRun (m : Mut) : Tally := play m 1 1 2 8 1 2 60 (onlyRank 1) rise 1 (fun _ _ _ => (5, 45)) true

#guard DynLIS.lis (DynLIS.vals rise.toList) = 5 ∧ DynLIS.lis (DynLIS.vals (rise.toList.set 5 (some 45))) = 6

/-- `0 4 8 … 28`, and −5 comes to cell 1: the answer goes from 8 to 7, and only a pivot sees it. -/
def lowRun (ρ : ℕ) : Tally := play .none 1 1 2 8 1 2 60 (onlyRank ρ)
  ((Array.range 8).map fun (x : ℕ) => some (4 * (x : ℤ))) 1 (fun _ _ _ => (1, -5)) true

/-- Two assignments to three blocks of 8 random cells. -/
def small (m : Mut) : Tally := play m 1 8 2 8 1 8 50 (onlyRank 1) (array 0 17 50 2) 2 (assignment 0 17 50 2) true

end Smoke.Cube

open Smoke.Cube

#eval expect "the program, 400 and blocks of 25" true fun _ =>
  play .none 400 1 5 25 1 5 30 (words 1 5 25 1) (array 1 30 30 1) 2 (assignment 1 30 30 1) true
#eval expect "pivot of rank 1" true fun _ => lowRun 1
#eval expect "no ranks" false fun _ => lowRun 1000
#eval expect "rise, the program" true fun _ => riseRun .none
#eval expect "rise, first key of growth not tested" false fun _ => riseRun .gain
#eval expect "three blocks, the program" true fun _ => small .none
#eval expect "one tail not moved" false fun _ => small .tail
#eval expect "row trees not repaired" false fun _ => small .tree
#eval expect "old transfer of a strip" false fun _ => small .strip
#eval expect "wave stops at a strip" false fun _ => small .wave
#eval expect "no walk" false fun _ => small .walk
#eval expect "change stops after one block" false fun _ => small .halt

#eval IO.println "CUBE SMOKE: every line as expected, if there is no error above"
