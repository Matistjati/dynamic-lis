module

public import RangeLIS.CubeSpace.SizeInv
public import RangeLIS.CubeSpace.SizeNumbers

/-!
# The size of the numbers that the whole-array program stores

**`stored_small`**: for the program of `RangeLIS.Headline.CubeSpace` with its parameters (`T = side (n + 3)`, `M = T²`, `R = repetitions (n + 3) q`),
for every array of `n` cells with values of `-B … B`, **every** table of ranks, every policy with values of `-B … B` and positions up to `X`, and
after **any** number `s` of assignments, all numbers in the state are small:
* outside the leg and short indices they are between `-Λ` and `Λ`, `Λ = 128 (n + B + X + 3)`;
* inside an index at most `innerBound ≤ 2^23 S³`, and the sums in its stores of weighted cells at most `sumBound ≤ 2^30 S⁴`, `S = n + B + 3`
  (`inner_small`);
* the budgets are `roundBudget` and `jobBudget` (`SizeNumbers.lean`): about `2^300` and `2^302` times powers of logarithms and `n^(1/3)`, below
  `2^600 q² S³`.

So all numbers have `O(log (n + B + X))` bits: `4 log₂ (n + B + X + 3) + 34` are enough for every number but the budgets (`bounds_bits`), and a budget has
at least 301 (`budgets_large`) and at most `605 + 2 log₂ q + 3 log₂ S` (`budgets_bits`).

**What "all numbers in the state" means is `Words.state`** (`SizeWords.lean`, and with it `RangeLIS/CubeOuter/SizeWords.lean` and
`RangeLIS/CubeBlock/SizeNums.lean`): it goes through all types by the patterns of their constructors.

**`X` is necessary.** The program compares a position with `n` before it uses it, but it stores the assignment in its logs as it came. For positions in the array `X = n`
(`stored_valid`).

**Not in the statement:** numbers that exist only during an assignment (for those of a question to a block see `RangeLIS/CubeOuter/SizeAsk.lean`); the
lengths of lists and arrays; for a job that is not finished the partial results (the value that it will have is covered, and all that it was given);
`unpaid` of a job, which the cost model counts and the program does not have.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Words

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open Space (reached Next)
open O7 (Blocks bd strip)

variable {M R T N b X : ℕ} {B : ℤ}

/-- `cubeSlow` satisfies what the wrapper uses, on every tape. -/
theorem cube_kept (hT : 4 ≤ T) (tm : T ≤ M) (W : Wide N M b B) (ω : Tape (Shared.Scale M) R) :
    Kept (cubeSlow T M R) N b ω (ChainFine (Life T M N b B) T M N b (Slow.height M) (Slow.budgetS cubePrice (whole N M b) R 1).val) where
  start ha := start_fine (cube_clocked (by omega) tm W) hT ha cubePrice 1
  step o ha hv h := assign_fine (cube_clocked (by omega) tm W) (Nat.lt_pow_succ_log_self (by norm_num) M).le (by omega) hT ha h o hv

theorem op_words {o : Op} (h : OpFine b X o) (hb : (b : ℤ) ≤ B) (hX : (X : ℤ) ≤ B) : op B o := ⟨by have := h.1; omega, h.2.trans hb⟩

theorem arr_words {a : Arr} (h : Okay N b a) (hb : (b : ℤ) ≤ B) : arr B a := fun o ho => opt_iff.2 fun v hv => by
  subst hv; exact (h.vals v (by simpa [DynLIS.vals] using ho)).trans hb

/-- From the invariant to the traversal. -/
theorem SpaceFine.words {J E : ℕ} (hT : 4 ≤ T) (tm : T ≤ M) (W : Wide N M b B) (hX : (X : ℤ) ≤ B) {V : Space.State (Slow.Chain BlockT)}
    (h : SpaceFine M N b X J (ChainFine (Life T M N b B) T M N b (Slow.height M) E) V) : state B (innerBound (whole N M b)) (sumBound (whole N M b) T) E J V := by
  obtain ⟨h1, h2, ⟨a, a1, a2⟩, h4, h5, h6, h7⟩ := h
  have hb : (b : ℤ) ≤ B := by have := W.tails; omega
  have hm := W.rooms
  have T1 : 1 ≤ T := by omega
  refine ⟨by omega, h2.le, a2.words T1 tm W a1, ?_, fun o ho => op_words (h5 o ho) hb hX, fun o ho => op_words (h6 o ho) hb hX, by omega⟩
  revert h4
  cases V.next with
  | making job a' log =>
    rintro ⟨-, ⟨j1, j2⟩, q, l⟩
    exact ⟨⟨j2.words T1 tm W j1, arr_words j1 hb⟩, arr_words q hb, fun o ho => op_words (l o ho) hb hX⟩
  | running g a' =>
    rintro ⟨-, ⟨a'', j1, j2⟩, q⟩
    exact ⟨j2.words T1 tm W j1, arr_words q hb⟩

/-- **For all parameters** `4 ≤ T ≤ M` and all `R`. -/
theorem stored (hT : 4 ≤ T) (tm : T ≤ M) (W : Wide N M b B) (hX : (X : ℤ) ≤ B) {a₀ : Arr} (hN : a₀.length = N) {adv : Adversary}
    (hv : Within b adv a₀) (hp : ∀ seen, (adv seen).1 ≤ X) (ω : Tape (Shared.Scale M) R) (s : ℕ) :
    let E := cubeSpace T M R
    state B (innerBound (whole N M b)) (sumBound (whole N M b) T) (Slow.budgetS cubePrice (whole N M b) R 1).val (Space.budgetS startPrice N M b R 1).val
      (reached E adv ω s (E.start b ω a₀).val []).1 := by
  have K := cube_kept (R := R) hT tm W ω
  exact SpaceFine.words hT tm W hX (K.reached (by omega) startPrice 1 (fun h => ⟨hp h, hv.2 h⟩) s [] (K.begin (by omega) startPrice 1 ⟨hN, hv.1⟩))

/-- The bounds for the insides of the indices, as powers of `n + B + 3`. -/
theorem inner_small (n B : ℕ) :
    let m := n + side (n + 3) ^ 2 + B + 3
    innerBound m ≤ 2 ^ 23 * ((n : ℤ) + B + 3) ^ 3 ∧ sumBound m (side (n + 3)) ≤ 2 ^ 30 * ((n : ℤ) + B + 3) ^ 4 := by
  intro m
  obtain ⟨p1, p2, p3, -⟩ := params_small n 0
  have hm : (m : ℤ) + 1 ≤ 27 * ((n : ℤ) + B + 3) := by unfold m; omega
  have ht : ((side (n + 3) : ℕ) : ℤ) + 1 ≤ 26 * ((n : ℤ) + B + 3) := by omega
  have hc : ((m : ℤ) + 1) ^ 3 ≤ (27 * ((n : ℤ) + B + 3)) ^ 3 := pow_le_pow_left₀ (by omega) hm 3
  have s0 : (0 : ℤ) ≤ (n : ℤ) + B + 3 := by omega
  generalize (n : ℤ) + B + 3 = S at *
  have s3 : 0 ≤ S ^ 3 := by positivity
  have s4 : 0 ≤ S ^ 4 := by positivity
  constructor
  · rw [inner_eq]; nlinarith
  · calc _ ≤ 1128 * (((side (n + 3) : ℕ) : ℤ) + 1) * ((m : ℤ) + 1) ^ 3 := sum_le _ _
      _ ≤ 1128 * (26 * S) * (27 * S) ^ 3 := by gcongr
      _ = 1128 * 26 * 27 ^ 3 * S ^ 4 := by ring
      _ ≤ _ := by nlinarith

/-- **The number of bits**, sign not included: `4 log₂ (n + B + X + 3) + 34` are enough for every stored number that is not a budget. -/
theorem bounds_bits (n B X : ℕ) :
    let m := n + side (n + 3) ^ 2 + B + 3
    let L := Nat.log 2 (n + B + X + 3)
    128 * ((n : ℤ) + B + X + 3) < 2 ^ (L + 8) ∧ innerBound m < 2 ^ (3 * L + 26) ∧ sumBound m (side (n + 3)) < 2 ^ (4 * L + 34) := by
  intro m L
  obtain ⟨h1, h2⟩ := inner_small n B
  have h : (n : ℤ) + B + X + 3 < 2 ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + B + X + 3)
  have s0 : (0 : ℤ) ≤ (n : ℤ) + B + 3 := by omega
  have hS : (n : ℤ) + B + 3 < 2 ^ (L + 1) := by omega
  have p3 := pow_lt_pow_left₀ hS s0 (show 3 ≠ 0 by norm_num)
  have p4 := pow_lt_pow_left₀ hS s0 (show 4 ≠ 0 by norm_num)
  refine ⟨?_, h1.trans_lt ?_, h2.trans_lt ?_⟩
  · calc _ < (128 * 2 ^ (L + 1) : ℤ) := by omega
      _ = _ := by ring
  · calc _ < (2 ^ 23 * (2 ^ (L + 1)) ^ 3 : ℤ) := by omega
      _ = _ := by ring
  · calc _ < (2 ^ 30 * (2 ^ (L + 1)) ^ 4 : ℤ) := by omega
      _ = _ := by ring

/-- `128 (n + B + X + 3)` is large enough. -/
theorem wide_params (n B X : ℕ) : Wide n (side (n + 3) ^ 2) B (128 * ((n : ℤ) + B + X + 3)) := by
  have h : ((side (n + 3) ^ 2 : ℕ) : ℤ) ≤ 25 * (n + 3) := by exact_mod_cast (params_small n 0).2.2.1
  exact ⟨by omega, by omega, by omega⟩

/-- **All numbers that the whole-array program stores**, on every tape, against every policy, after any number of assignments. -/
theorem stored_small (n q B X : ℕ) (a₀ : Arr) (hn : a₀.length = n) (policy : List ℕ → ℕ × ℤ) (hv : Within B policy a₀)
    (hp : ∀ seen, (policy seen).1 ≤ X) (ω : Tape (Shared.Scale (side (n + 3) ^ 2)) (repetitions (n + 3) q)) (s : ℕ) :
    let T := side (n + 3)
    let E := cubeSpace T (T ^ 2) (repetitions (n + 3) q)
    state (128 * ((n : ℤ) + B + X + 3)) (innerBound (n + T ^ 2 + B + 3)) (sumBound (n + T ^ 2 + B + 3) T) (roundBudget n B q) (jobBudget n B q)
      (reached E policy ω s (E.start B ω a₀).val []).1 := by
  intro T E
  obtain ⟨p1, p2, -⟩ := params_small n q
  have := stored (R := repetitions (n + 3) q) (by omega) p2 (wide_params n B X) (by omega) hn hv hp ω s
  rw [cube_budget, space_budget] at this
  exact this

/-- **The same in the words of `CubeSpace`**: for every value of the random words, and a policy that stays in the array. -/
theorem stored_valid (a e : ℕ) (a₀ : Arr) (n : ℕ) (hn : a₀.length = n) (B : ℕ) (policy : List ℕ → ℕ × ℤ) (h₀ : ∀ y, some y ∈ a₀ → |y| ≤ B)
    (hv : ∀ seen, |(policy seen).2| ≤ B) (hp : ∀ seen, (policy seen).1 < n) (s : ℕ) :
    let T := side (n + 3)
    let R := repetitions (n + 3) (2 * a + 8 + e)
    let E := cubeSpace T (T ^ 2) R
    ∀ words : Fin R → Fin (2 ^ Shared.width T (T ^ 2)),
      state (256 * ((n : ℤ) + B + 2)) (innerBound (n + T ^ 2 + B + 3)) (sumBound (n + T ^ 2 + B + 3) T) (roundBudget n B (2 * a + 8 + e))
        (jobBudget n B (2 * a + 8 + e))
        (reached E policy (DynLIS.Headline.ranks T (T ^ 2) words) s (E.start B (DynLIS.Headline.ranks T (T ^ 2) words) a₀).val []).1 := by
  intro T R E words
  obtain ⟨p1, p2, -⟩ := params_small n (2 * a + 8 + e)
  have w := wide_params n B n
  have w' : Wide n (T ^ 2) B (256 * ((n : ℤ) + B + 2)) := ⟨by omega, w.rooms.trans (by omega), by omega⟩
  have := stored (R := R) (X := n) (by omega) p2 w' (by omega) hn ⟨fun v h => h₀ v (by simpa [DynLIS.vals] using h), hv⟩ (fun h => (hp h).le)
    (DynLIS.Headline.ranks T (T ^ 2) words) s
  rw [cube_budget, space_budget] at this
  exact this

/-- **A position is stored as it came**, also one outside the array: after the first assignment it is in the log. -/
theorem position_stored (T M R x : ℕ) (W : Space.State (Slow.Chain BlockT)) (ω : Tape (Shared.Scale M) R) (hW : W.age = 0) :
    ((x, 0) : Op) ∈ ((cubeSpace T M R).step ω W (x, 0)).val.1.log := by
  change ((x, 0) : Op) ∈ (Space.stepS (cubeSlow T M R) ω W (x, 0)).val.1.log
  simp only [Space.stepS, val_bind]
  rw [ite_eq_right (by omega)]
  exact List.mem_cons_self

end DynLIS.CubeOuter.Words
