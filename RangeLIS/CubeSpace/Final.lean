module

public import RangeLIS.CubeSpace.Real
public import RangeLIS.CubeOuter.SlowFinal

/-!
# The cube-root structure in near-linear space: the program

`cubeSpace T M R` is `cubeSlow T M R` (`CubeOuter/SlowFinal.lean`), built again in the background in every period of `2M` assignments. In the first
half of a period every assignment pays `(2^302 (R + 1) lg^44 m + 4) (N / M + 2)` steps for this, `m = N + M + B + 3` (`space_budget`).

* `cube_start`: this is enough to build a `cubeSlow`, so no job is ever late. The proofs give the price `⟨2^300 + 344, 44⟩` for building one, from
  `cube_enough`, and `2^301` is larger.
* `space_worst`: the program satisfies `ChainWorst` with a price in numbers.
* `space_right`: for **every** other budget `Q` of the wrapper all answers are right too, and the memory (`Memory.lean`) stays bounded.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open DirectLIS Space

/-- The price of the budget, `⟨2^301, 44⟩`: so `2^301 · lg^44 m`, times `(R + 1) (1 + 1)`; as a numeral, like `cubePrice`. -/
def startPrice : Price := ⟨0x2000000000000000000000000000000000000000000000000000000000000000000000000000, 44⟩

theorem startPrice_c : startPrice.c = 2 ^ 301 := by decide +kernel

/-- **The whole structure.** -/
def cubeSpace (T M R : ℕ) := spaceOps (cubeSlow T M R) startPrice 1

/-- What the program computes in preprocessing as the part of the job that each of the first `M` assignments of a period pays. -/
theorem space_budget (N M B R : ℕ) :
    (budgetS startPrice N M B R 1).val = (2 ^ 302 * (R + 1) * lg (N + M + B + 3) ^ 44 + 4) * (N / M + 2) := by
  rw [(budgetS_ok _ _ _ _ _ _).1]
  unfold share Price.unit
  rw [show 2 ^ 302 = 2 * 2 ^ 301 from Nat.pow_succ', startPrice_c, show startPrice.e = 44 from rfl]
  generalize 2 ^ 301 = x
  ring

/-- **Building a `cubeSlow`:** the budget is enough. -/
theorem cube_start (T M R : ℕ) : ChainStart (cubeSlow T M R) startPrice T 1 := by
  obtain ⟨inv, h⟩ := block_good.2.2 M R T 1
  have start : ChainStart (cubeSlow T M R) ⟨2 * cubePrice.c + 300 + 44, 44⟩ T 1 :=
    chainStart coverStmt cube_enough (show 1 ≤ 44 by norm_num) cubePrice _ inv T 1 (fun n l r => (h n l r).1) fun n l r => (h n l r).2
  exact start.mono (Q := startPrice) (by decide +kernel) le_rfl

/-- **The program satisfies the contract with a bound for every single assignment**, with a price in numbers. -/
theorem space_worst (T M R : ℕ) : ChainWorst (cubeSpace T M R) (spacePrice ⟨26 * 2 ^ 299 + 344, 44⟩ startPrice) T 1 :=
  spaceWorst (cube_worst T M R) (cube_start T M R) le_rfl (show 1 ≤ 44 by norm_num)

/-- **For every budget `Q` of the wrapper**, also for one that is much too small: all answers are right, the ledger stays below `6 M` times the
bound for an assignment plus three times that for a job, and it counts all that is stored. -/
theorem space_right (Q : Price) (T M R : ℕ) (adv : Adversary) (a₀ : Arr) (s B : ℕ) (ω : Tape (Shared.Scale M) R) (ht : 5 ≤ T) (tm : T ≤ M)
    (hB : Within B adv a₀) (ok : Fixed.Supports T 1 a₀.length (Fixed.history adv a₀ [] s) ω) :
    let E := spaceOps (cubeSlow T M R) Q 1
    (play E adv ω s (E.start B ω a₀).val []).1 = truth adv a₀ [] s ∧
    (ledger E adv ω s (E.start B ω a₀).val [] ⟨0, 0, 0⟩).total ≤
      6 * M * rateE ⟨26 * 2 ^ 299 + 344, 44⟩ Q T a₀.length M B R 1 + 3 * jobE startPrice a₀.length M B R 1 ∧
    Recent (cubeSlow T M R) E adv ω B a₀ s :=
  any_budget (cube_worst T M R) (cube_start T M R) Q ht tm le_rfl hB ok

/-- The constant of the final theorem, from the price of `space_worst`; the kernel compares two numbers. -/
theorem space_const {q : ℕ} (hq : 1 ≤ q) :
    151 * O8.mainConst (spacePrice ⟨26 * 2 ^ 299 + 344, 44⟩ startPrice) 1 q ≤ 2 ^ 671 * (q : ℝ) ^ 2 := by
  have h := RangeLIS.Headline.mainConst_le (spacePrice ⟨26 * 2 ^ 299 + 344, 44⟩ startPrice) le_rfl hq
  have h' : 151 * (5 * (576 + 56628 * (spacePrice ⟨26 * 2 ^ 299 + 344, 44⟩ startPrice).c * 6 ^ 44) * 30 ^ 46) ≤ 2 ^ 671 := by decide +kernel
  have h' := Nat.cast_le (α := ℝ).2 h'
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at h'
  calc _ ≤ 151 * (_ * (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 151 * _ * (q : ℝ) ^ 2 := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h' (sq_nonneg _)

end DynLIS.CubeOuter
