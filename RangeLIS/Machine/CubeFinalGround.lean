import RangeLIS.Machine.CubeFinalFar
import RangeLIS.Machine.CubeFit
import RangeLIS.Machine.CubeSafeAssign
import RangeLIS.Machine.CubeSafeSpace

/-!
# All that the conditions ask of the machine follows from `Wide`

The theorems about the conditions of the program assume inequalities between the parameters and the word (`Ground`, `ChainRoom`, `ChainStep`, `ChainCheap`, and bounds for the budgets and the jobs). Here all of them are proved from
`Wide σ n B q`, for the parameters of the program: `T = side (n + 3)`, blocks of `T ^ 2` cells, `R = repetitions (n + 3) q`. So the word size of `WholeLIS` is large enough for each of them.
All numbers of the chain are compared with `lim`, those inside a block with `2 ^ (L / 2)`.

Only arithmetic; nothing about the states of the program.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeFinal

open DynLIS.CubeOuter (side cubePrice startPrice Price.unit)
open DynLIS.CubeOuter.O7 (big)
open DirectLIS (repetitions)

variable {σ : Setting} {n B q : ℕ}

/-- **`Ground`**: the machine is large enough for the operations of a block. -/
theorem Wide.ground (w : Wide σ n B q) (hq : 1 ≤ q) : CubeSafe.Ground σ (side (n + 3)) (side (n + 3) ^ 2) (repetitions (n + 3) q) n B := by
  obtain ⟨h1, h2, h3⟩ := sizes n B
  refine ⟨by omega, h2, ⟨w.real, ?_, DynLIS.CubeBlock.K9.grown_pos, ?_⟩, ?_, w.le (k := 5) (i := 0) (j := 1) (by rw [pow_zero, pow_one]; omega)⟩
  · change 1 ≤ DynLIS.CubeOuter.Words.innerBound _
    rw [DynLIS.CubeOuter.Words.inner_eq]
    have : ∀ m : ℕ, 1 ≤ 280 * ((m : ℤ) + 1) ^ 3 := fun m => by
      have : (1 : ℤ) ≤ ((m : ℤ) + 1) ^ 3 := one_le_pow₀ (by omega)
      omega
    exact this _
  · refine (far_room (n := n) (B := B) (q := q) (T := side (n + 3)) (w := n + side (n + 3) ^ 2 + B + 3) (by omega) (by omega)).trans ?_
    unfold BlocksSafe.Far
    exact_mod_cast w.far (k := 152) (i := 0) (j := 16) le_rfl
  · unfold BlocksSafe.Far
    exact_mod_cast (far_walk B hq (M := side (n + 3) ^ 2) (by omega)).trans (w.far (k := 40) (i := 1) (j := 3) le_rfl)

/-- `ChainStep`, with it `ChainRoom`: the numbers of the chain. -/
theorem Wide.chain (w : Wide σ n B q) {a : DynLIS.Arr} (ha : a.length = n) :
    ChainStep σ σ.lim a n (side (n + 3) ^ 2) B (DynLIS.CubeOuter.Slow.height (side (n + 3) ^ 2)) (side (n + 3)) := by
  obtain ⟨h1, h2, h3⟩ := sizes n B
  have M0 : side (n + 3) ^ 2 ≠ 0 := by omega
  have d1 : 2 ^ DynLIS.CubeOuter.Slow.height (side (n + 3) ^ 2) ≤ 2 * side (n + 3) ^ 2 := by
    unfold DynLIS.CubeOuter.Slow.height
    rw [pow_succ]; have := Nat.pow_log_le_self 2 M0; omega
  have big := w.le (m := 2 ^ 8 * (n + B + 3)) (k := 8) (i := 0) (j := 1) (by rw [pow_zero, pow_one, one_mul])
  exact ⟨⟨σ.lim_le, by omega, ha, by omega, (Nat.lt_pow_succ_log_self (by norm_num) _).le⟩, by omega, by omega⟩

/-- The jobs of the blocks. -/
theorem Wide.cheap (w : Wide σ n B q) (hq : 1 ≤ q) :
    ChainCheap σ (side (n + 3)) (side (n + 3) ^ 2) (Jobs.unitE n (side (n + 3) ^ 2) B (repetitions (n + 3) q)) (Jobs.unitE n (side (n + 3) ^ 2) B (repetitions (n + 3) q)) := by
  obtain ⟨h1, h2, h3⟩ := sizes n B
  have s2 : n + B + 3 ≤ (n + B + 3) ^ 2 := Nat.le_self_pow (by norm_num) _
  refine ⟨le_rfl, ?_, w.unit hq (by omega)⟩
  have := w.unit (u := 1) hq (by omega)
  rwa [one_mul] at this

/-- The budget of a round, as the program computes it. -/
theorem Wide.round (w : Wide σ n B q) (hq : 1 ≤ q) :
    cubePrice.c * (Nat.log 2 (n + side (n + 3) ^ 2 + B + 3 + 2) + 1) ^ cubePrice.e * ((repetitions (n + 3) q + 1) * (repetitions (n + 3) q + 1) * (1 + 1)) ≤ σ.lim := by
  refine le_of_eq_of_le ?_ (w.cheap hq).budget
  unfold Jobs.unitE DynLIS.CubeOuter.Slow.budget DynLIS.CubeOuter.Price.unit DynLIS.CubeOuter.lg DynLIS.CubeOuter.O7.big
  generalize cubePrice.c = c; generalize cubePrice.e = e
  ring

/-- The budget of an assignment for the next structure. -/
theorem Wide.share (w : Wide σ n B q) (hq : 1 ≤ q) : DynLIS.CubeOuter.Space.share startPrice n (side (n + 3) ^ 2) B (repetitions (n + 3) q) 1 ≤ σ.lim := by
  have h := DynLIS.CubeOuter.space_budget n (side (n + 3) ^ 2) B (repetitions (n + 3) q)
  rw [(DynLIS.CubeOuter.Space.budgetS_ok _ _ _ _ _ _).1] at h
  have e : DynLIS.CubeOuter.Space.share startPrice n (side (n + 3) ^ 2) B (repetitions (n + 3) q) 1 = DynLIS.CubeOuter.Words.jobBudget n B q := h
  rw [e]
  refine (DynLIS.CubeOuter.Words.budgets_small n B hq).2.trans (w.le (k := 600) (i := 2) (j := 3) ?_)
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ q) 2))

/-- The same number, as `Space.startS` computes it. -/
theorem Wide.first (w : Wide σ n B q) (hq : 1 ≤ q) :
    (startPrice.c * (Nat.log 2 (n + side (n + 3) ^ 2 + B + 3 + 2) + 1) ^ startPrice.e * ((repetitions (n + 3) q + 1) * (1 + 1)) + 4) * (n / side (n + 3) ^ 2 + 2) ≤ σ.lim := by
  refine le_of_eq_of_le ?_ (w.share hq)
  unfold DynLIS.CubeOuter.Space.share DynLIS.CubeOuter.Price.unit DynLIS.CubeOuter.lg
  generalize startPrice.c = c; generalize startPrice.e = e
  ring

end RangeLIS.Machine.CubeFinal
