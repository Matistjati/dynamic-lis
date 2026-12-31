module

public import RangeLIS.CubeOuter.SlowRun
public import RangeLIS.CubeOuter.Final

/-!
# The program without expensive assignments, put together

`cubeSlow T M R` has the blocks of `cubeOps T M R` (`Algorithm.lean`), in the chain of `SlowDefs.lean`, where a round pays
`2^300 (R + 1)² lg^44 n` steps (`cube_budget`; `n` is the number of cells, plus `M`, the bound for the values, and 3).

**Where the two numbers 2^299 and 44 of the budget come from.** The proofs give a price for one unit of work of a block, as a number that can be
computed (`Slow.enough`, from `block_good`). The kernel computes its exponent, 44, and checks that its constant, about `6 · 10^89`, is at most
`2^299` (`cube_unit_e`, `cube_unit_c`). So the budget is enough (`cube_enough`), and no job is ever late.

* `cube_worst`: the program satisfies `ChainWorst` with the price `⟨26 · 2^299 + 344, 44⟩`.
* `cube_right`: for **every** other budget all answers are right too, on every table of ranks that supports the history.

No hypotheses. Nothing depends on `T`, `M`, `R`, the array or the assignments.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open DirectLIS

/-- The price of the budget, `⟨2^299, 44⟩`: so `2^299 · lg^44 n`, times `(R + 1)² (1 + 1)`. It is written as a numeral, because a power in a program
would be work. -/
def cubePrice : Price := ⟨0x800000000000000000000000000000000000000000000000000000000000000000000000000, 44⟩

theorem cubePrice_c : cubePrice.c = 2 ^ 299 := by decide +kernel

/-- **The whole structure.** A layer is kept if it has at most its average size, as in `cubeOps`. -/
def cubeSlow (T M R : ℕ) := slowOps (O7.Blocks.of (blockAt M R T 1)) cubePrice T 1

/-- What the program computes in preprocessing as the budget of a round. -/
theorem cube_budget (n R : ℕ) : (Slow.budgetS cubePrice n R 1).val = 2 ^ 300 * (R + 1) ^ 2 * lg n ^ 44 := by
  rw [(Slow.budgetS_ok _ _ _ _).1]
  unfold Slow.budget Price.unit
  rw [show 2 ^ 300 = 2 * 2 ^ 299 from Nat.pow_succ', cubePrice_c, show cubePrice.e = 44 from rfl]
  generalize 2 ^ 299 = x
  ring

/-- The exponent of the unit of work; the kernel computes it. -/
theorem cube_unit_e : (Slow.enough block_good.1 block_good.2.1).1.e = 44 := by decide +kernel

/-- Its constant; the kernel computes it and compares. -/
theorem cube_unit_c : (Slow.enough block_good.1 block_good.2.1).1.c ≤ 2 ^ 299 := by decide +kernel

/-- **The budget is enough** for a unit of work. -/
theorem cube_enough : Slow.Enough cubePrice block_good.1 block_good.2.1 := fun n => by
  refine ((Slow.enough block_good.1 block_good.2.1).2 n).trans ?_
  unfold Price.unit
  rw [cube_unit_e, cubePrice_c]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cube_unit_c)

/-- **All answers are right for every budget** `Q`, also for one that is much too small. -/
theorem cube_right (Q : Price) (T M R : ℕ) (adv : Adversary) (a₀ : Arr) (s B : ℕ) (ω : Tape (Shared.Scale M) R)
    (ht : 5 ≤ T) (tm : T ≤ M) (hB : Within B adv a₀) (ok : Fixed.Supports T 1 a₀.length (Fixed.history adv a₀ [] s) ω) :
    let O := slowOps (O7.Blocks.of (blockAt M R T 1)) Q T 1
    (play O adv ω s (O.start B ω a₀).val []).1 = truth adv a₀ [] s := by
  obtain ⟨P₁, P₂, h⟩ := block_good
  obtain ⟨inv, h⟩ := h M R T 1
  exact chainRight coverStmt Q (O7.Blocks.of (blockAt M R T 1)) inv T 1 (fun n l r => (h n l r).1) (fun n l r => (h n l r).2) adv a₀ s B ω ht tm hB ok

/-- **The program satisfies the contract with a bound for every single assignment**, with a price in numbers. -/
theorem cube_worst (T M R : ℕ) : ChainWorst (cubeSlow T M R) ⟨26 * 2 ^ 299 + 344, 44⟩ T 1 := by
  obtain ⟨inv, h⟩ := block_good.2.2 M R T 1
  have worst : ChainWorst (cubeSlow T M R) ⟨26 * cubePrice.c + 344, 44⟩ T 1 :=
    chainWorst coverStmt cube_enough (show 1 ≤ 44 by norm_num) _ inv T 1 (fun n l r => (h n l r).1) fun n l r => (h n l r).2
  rwa [cubePrice_c] at worst

end DynLIS.CubeOuter
