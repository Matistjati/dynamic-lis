import RangeLIS.Machine.CubeFinalStmt
import RangeLIS.CubeSpace.SizeNumbers

/-!
# The numbers of the second theorem

Words have `L = (1000 + q) · bits n B` bits and `lim = 2 ^ (L / 2)`; `q` is `2 a + e + 8`.

* `big_lim`: `lim` is above `2 ^ 700 (q + 1) ^ 10 (n + B + 3) ^ 60`. `Wide.le`: so is every smaller product of this kind.
* `unit_le`, `job_le`: the bounds of `CubeJobs.lean` for the jobs are at most `lim`. These two are for the proofs of `StartSafe` and `StepSafe`.
* `start_cost`, `step_cost`: on a good tape the counted steps are at most `n X` and `n ^ (1 / 3) X`, `X = 2 ^ 671 q² bits ^ 46`. `cost_lim`: these are at most `lim`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 800

namespace RangeLIS.Machine.CubeFinal

open DynLIS.CubeOuter (side cubePrice startPrice cubeSlow cubeSpace spacePrice)
open DirectLIS (repetitions)
open Final (bits)

variable {σ : Setting} {n B q : ℕ}

/-! ### The word size -/

theorem lt_pow_bits (n B : ℕ) : n + B + 1 < 2 ^ bits n B := by
  unfold bits; rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) _

theorem two_le_bits (hn : 2 ≤ n) : 2 ≤ bits n B := by
  have : 1 ≤ Nat.log2 (n + B + 1) := by rw [Nat.log2_eq_log_two]; exact Nat.log_pos (by norm_num) (by omega)
  unfold bits; omega

theorem bits_le_sum (n B : ℕ) : bits n B ≤ n + B + 3 := by
  have := Nat.log_lt_self 2 (x := n + B + 1) (by omega)
  unfold bits; rw [Nat.log2_eq_log_two]; omega

theorem tenth (q : ℕ) : (q + 1) ^ 10 ≤ 2 ^ (q + 40) := by
  have h : q / 10 < 2 ^ (q / 10) := Nat.lt_two_pow_self
  have h1 : q + 1 ≤ 2 ^ (q / 10 + 4) := by rw [pow_add]; omega
  calc (q + 1) ^ 10 ≤ (2 ^ (q / 10 + 4)) ^ 10 := Nat.pow_le_pow_left h1 10
    _ = 2 ^ ((q / 10 + 4) * 10) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem big_lim (hn : 2 ≤ n) (B q : ℕ) : 2 ^ 700 * ((q + 1) ^ 10 * (n + B + 3) ^ 60) ≤ 2 ^ ((1000 + q) * bits n B / 2) := by
  have h := lt_pow_bits n B
  have h2 := two_le_bits (B := B) hn
  generalize bits n B = β at *
  have h3 : n + B + 3 ≤ 2 ^ (β + 1) := by rw [pow_succ]; omega
  have h4 : q * 2 ≤ q * β := Nat.mul_le_mul_left _ h2
  calc _ ≤ 2 ^ 700 * (2 ^ (q + 40) * (2 ^ (β + 1)) ^ 60) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (tenth q) (Nat.pow_le_pow_left h3 60))
    _ = 2 ^ (700 + (q + 40 + (β + 1) * 60)) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) ((Nat.le_div_iff_mul_le (by norm_num)).2 (by rw [Nat.add_mul 1000]; omega))

/-- **What is a small number.** -/
theorem small_le {k i j m l : ℕ} (big : 2 ^ 700 * ((q + 1) ^ 10 * (n + B + 3) ^ 60) ≤ l) (h : m ≤ 2 ^ k * ((q + 1) ^ i * (n + B + 3) ^ j)) (hk : k ≤ 700 := by norm_num)
    (hi : i ≤ 10 := by norm_num) (hj : j ≤ 60 := by norm_num) : m ≤ l :=
  h.trans ((Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hk) (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hi) (Nat.pow_le_pow_right (by omega) hj))).trans big)

theorem Wide.le {k i j m : ℕ} (w : Wide σ n B q) (h : m ≤ 2 ^ k * ((q + 1) ^ i * (n + B + 3) ^ j)) (hk : k ≤ 700 := by norm_num) (hi : i ≤ 10 := by norm_num)
    (hj : j ≤ 60 := by norm_num) : m ≤ σ.lim := small_le w.big h hk hi hj

/-! ### The jobs -/

open DynLIS.CubeOuter.Words (roundBudget jobBudget budgets_small) in
/-- `u` rounds of a block. -/
theorem unit_le {u : ℕ} (hq : 1 ≤ q) (hu : u ≤ 2 ^ 50 * (n + B + 3) ^ 2) :
    u * Jobs.unitE n (side (n + 3) ^ 2) B (repetitions (n + 3) q) ≤ 2 ^ 650 * ((q + 1) ^ 2 * (n + B + 3) ^ 5) := by
  have e : Jobs.unitE n (side (n + 3) ^ 2) B (repetitions (n + 3) q) = roundBudget n B q := by
    have h := DynLIS.CubeOuter.cube_budget (n + side (n + 3) ^ 2 + B + 3) (repetitions (n + 3) q)
    rw [(DynLIS.CubeOuter.Slow.budgetS_ok _ _ _ _).1] at h
    exact h
  rw [e]
  calc _ ≤ 2 ^ 50 * (n + B + 3) ^ 2 * (2 ^ 600 * q ^ 2 * (n + B + 3) ^ 3) := Nat.mul_le_mul hu (budgets_small n B hq).1
    _ = 2 ^ 650 * (q ^ 2 * (n + B + 3) ^ 5) := by
      rw [show (650 : ℕ) = 50 + 600 by norm_num, pow_add 2 50 600]
      generalize (2 : ℕ) ^ 50 = x; generalize (2 : ℕ) ^ 600 = y; ring
    _ ≤ _ := by gcongr; omega

open DynLIS.CubeOuter.Words (roundBudget jobBudget budgets_small) in
/-- The next structure is built. -/
theorem job_le (hq : 1 ≤ q) :
    DynLIS.CubeOuter.Space.jobE startPrice n (side (n + 3) ^ 2) B (repetitions (n + 3) q) 1 ≤ 2 ^ 605 * ((q + 1) ^ 2 * (n + B + 3) ^ 4) := by
  have M1 : 1 ≤ side (n + 3) ^ 2 := Nat.one_le_pow _ _ (by have := DynLIS.CubeOuter.O8.side_five (n + 3); omega)
  have e : DynLIS.CubeOuter.Space.share startPrice n (side (n + 3) ^ 2) B (repetitions (n + 3) q) 1 = jobBudget n B q := by
    have h := DynLIS.CubeOuter.space_budget n (side (n + 3) ^ 2) B (repetitions (n + 3) q)
    rw [(DynLIS.CubeOuter.Space.budgetS_ok _ _ _ _ _ _).1] at h
    exact h
  have sq : side (n + 3) ^ 2 ≤ 2 ^ 5 * (n + B + 3) := by have := DynLIS.CubeOuter.O8.side_sq (n := n + 3) (by omega); omega
  refine (DynLIS.CubeOuter.Space.jobE_le M1 startPrice n B _ 1).trans ?_
  rw [e]
  calc _ ≤ 2 ^ 5 * (n + B + 3) * (2 ^ 600 * q ^ 2 * (n + B + 3) ^ 3) := Nat.mul_le_mul sq (budgets_small n B hq).2
    _ = 2 ^ 605 * (q ^ 2 * (n + B + 3) ^ 4) := by
      rw [show (605 : ℕ) = 5 + 600 by norm_num, pow_add 2 5 600]
      generalize (2 : ℕ) ^ 5 = x; generalize (2 : ℕ) ^ 600 = y; ring
    _ ≤ _ := by gcongr; omega

theorem Wide.unit {u : ℕ} (w : Wide σ n B q) (hq : 1 ≤ q) (hu : u ≤ 2 ^ 50 * (n + B + 3) ^ 2) : u * Jobs.unitE n (side (n + 3) ^ 2) B (repetitions (n + 3) q) ≤ σ.lim := w.le (unit_le hq hu)
theorem Wide.job (w : Wide σ n B q) (hq : 1 ≤ q) : DynLIS.CubeOuter.Space.jobE startPrice n (side (n + 3) ^ 2) B (repetitions (n + 3) q) 1 ≤ σ.lim := w.le (job_le hq)

/-- The rounds that a job of a block needs, also inside an assignment: `M + 1` between two assignments (`Jobs.slot_rounds`), and some more for each of `k` new events (`JobOk.push`). -/
theorem rounds_le (n B : ℕ) {k : ℕ} (hk : k ≤ 2 ^ 20) :
    side (n + 3) ^ 2 + 1 + k * (side (n + 3) + side (n + 3) ^ 2 / side (n + 3) + 2) ≤ 2 ^ 50 * (n + B + 3) ^ 2 := by
  have five := DynLIS.CubeOuter.O8.side_five (n + 3)
  have sq := DynLIS.CubeOuter.O8.side_sq (n := n + 3) (by omega)
  have a : side (n + 3) ≤ side (n + 3) ^ 2 := Nat.le_self_pow (by norm_num) _
  have b := Nat.div_le_self (side (n + 3) ^ 2) (side (n + 3))
  have c : n + B + 3 ≤ (n + B + 3) ^ 2 := Nat.le_self_pow (by norm_num) _
  have d := Nat.mul_le_mul hk (show side (n + 3) + side (n + 3) ^ 2 / side (n + 3) + 2 ≤ 51 * (n + B + 3) by omega)
  omega

/-! ### The counted steps -/

/-- Everything but the power of `n`. -/
def costX (n B q : ℕ) : ℕ := 2 ^ 671 * q ^ 2 * bits n B ^ 46

theorem log_le_bits (hn : 2 ≤ n) (B : ℕ) : 0 ≤ Real.log (n + B) ∧ Real.log (n + B) ≤ bits n B := by
  have h1 : (1 : ℝ) ≤ n + B := by exact_mod_cast (by omega : 1 ≤ n + B)
  refine ⟨Real.log_nonneg h1, ?_⟩
  have h2 : ((n : ℝ) + B) ≤ 2 ^ bits n B := by exact_mod_cast (by have := lt_pow_bits n B; omega : n + B ≤ 2 ^ bits n B)
  calc Real.log (n + B) ≤ Real.log (2 ^ bits n B) := Real.log_le_log (by linarith) h2
    _ = bits n B * Real.log 2 := Real.log_pow _ _
    _ ≤ bits n B * 1 := by gcongr; have := Real.log_two_lt_d9; linarith
    _ = _ := mul_one _

/-- The price of `cubeSpace`. -/
abbrev price : DynLIS.CubeOuter.Price := spacePrice ⟨26 * 2 ^ 299 + 344, 44⟩ startPrice

theorem const_le (hn : 2 ≤ n) (B : ℕ) (hq : 1 ≤ q) : DynLIS.CubeOuter.O8.mainConst price 1 q * Real.log (n + B) ^ 46 ≤ (costX n B q : ℕ) := by
  obtain ⟨l0, l1⟩ := log_le_bits hn B
  have c := DynLIS.CubeOuter.space_const hq
  have c0 := DynLIS.CubeOuter.O8.mainConst_nonneg price 1 q
  unfold costX
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  refine mul_le_mul (le_trans ?_ c) (pow_le_pow_left₀ l0 l1 46) (pow_nonneg l0 _) (by positivity)
  exact le_mul_of_one_le_left c0 (by norm_num)

/-- **One assignment** on a good tape. -/
theorem step_cost (hn : 2 ≤ n) (B : ℕ) (hq : 1 ≤ q) {x : ℕ}
    (h : x ≤ DynLIS.CubeOuter.Space.rateE ⟨26 * 2 ^ 299 + 344, 44⟩ startPrice (side (n + 3)) n (side (n + 3) ^ 2) B (repetitions (n + 3) q) 1 +
      DynLIS.CubeOuter.Space.lateE startPrice startPrice n (side (n + 3) ^ 2) B (repetitions (n + 3) q) 1) :
    (x : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (costX n B q : ℕ) := by
  have five := DynLIS.CubeOuter.O8.side_five (n + 3)
  have h1 := h.trans (DynLIS.CubeOuter.Space.rate_le (P := ⟨26 * 2 ^ 299 + 344, 44⟩) (Q := startPrice) le_rfl 1 five (Nat.one_le_pow _ _ (by omega)))
  have h2 := DynLIS.CubeOuter.O8.steps_le (B := B) (N := n) price 1 (show 3 ≤ n + 3 by omega) (by omega) hq 1
  rw [Nat.one_mul, show n + 3 + side (n + 3) ^ 2 + B = n + side (n + 3) ^ 2 + B + 3 by omega] at h2
  have h3 := DynLIS.CubeOuter.O8.steps_real (B := B) price 1 hn (s := 1) (h1.trans h2)
  rw [Nat.cast_one, one_mul] at h3
  refine h3.trans ?_
  have h4 := mul_le_mul_of_nonneg_left (const_le hn B hq) (Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 3 : ℝ))
  refine le_trans (le_of_eq ?_) h4
  change _ * _ * Real.log (n + B) ^ 46 = _
  ring

/-- **Preprocessing** on a good tape. -/
theorem start_cost {a₀ : DynLIS.Arr} (hN : a₀.length = n) (hn : 2 ≤ n) (hB : ∀ y, some y ∈ a₀ → |y| ≤ B) (hq : 1 ≤ q) {ω : DirectLIS.Tape (DirectLIS.Shared.Scale (side (n + 3) ^ 2)) (repetitions (n + 3) q)}
    (ok : DirectLIS.Fixed.Supports (side (n + 3)) 1 n {a₀} ω) :
    ((cubeSpace (side (n + 3)) (side (n + 3) ^ 2) (repetitions (n + 3) q)).start B ω a₀).cost ≤ n * costX n B q := by
  have five := DynLIS.CubeOuter.O8.side_five (n + 3)
  have run := (DynLIS.CubeOuter.space_worst (side (n + 3)) (side (n + 3) ^ 2) (repetitions (n + 3) q) (fun _ => (0, 0)) a₀ 0 B ω five (Nat.le_self_pow (by norm_num) _) le_rfl
    ⟨fun v hv => hB v (by simpa [DynLIS.vals] using hv), fun _ => by simp⟩ (by rw [hN]; exact ok)).1
  rw [hN] at run
  have h2 := DynLIS.CubeOuter.O8.prep_le (B := B) (N := n) price 1 (show 3 ≤ n + 3 by omega) (by omega) hq
  rw [show n + 3 + side (n + 3) ^ 2 + B = n + side (n + 3) ^ 2 + B + 3 by omega] at h2
  have h3 := DynLIS.CubeOuter.O8.prep_real (B := B) price 1 hn (q := q) (run.trans h2)
  have h4 := h3.trans (mul_le_mul_of_nonneg_left (const_le hn B hq) (Nat.cast_nonneg n))
  have h5 : side (n + 3) ^ 2 ≤ side (n + 3) ^ 2 := le_rfl
  have h6 := (Nat.cast_le (α := ℝ)).2 (Nat.le_add_left ((cubeSpace (side (n + 3)) (side (n + 3) ^ 2) (repetitions (n + 3) q)).start B ω a₀).cost
    (DirectLIS.Shared.width (side (n + 3)) (side (n + 3) ^ 2) * repetitions (n + 3) q))
  exact_mod_cast h6.trans h4

/-- Without numerals, so that nobody computes with them. -/
theorem cost_any (x n q p b S : ℕ) (h1 : n ≤ S) (h2 : b ≤ S) (h3 : q ≤ p) : n * (x * q ^ 2 * b ^ 46) ≤ x * (p ^ 2 * S ^ 47) := by
  calc _ ≤ S * (x * p ^ 2 * S ^ 46) := by gcongr
    _ = _ := by ring

theorem cost_sum (x y n p S c l : ℕ) (hx : 4 ≤ x) (hp : 1 ≤ p) (h : n + 3 ≤ S) (h1 : c ≤ x * (p ^ 2 * S ^ 47)) (h2 : y = x * 2) (h3 : y * (p ^ 2 * S ^ 47) ≤ l) : c + 2 * n + 8 ≤ l := by
  have two : 2 * n + 8 ≤ x * (p ^ 2 * S ^ 47) := by
    calc 2 * n + 8 ≤ 4 * (1 * S) := by omega
      _ ≤ _ := Nat.mul_le_mul hx (Nat.mul_le_mul (Nat.one_le_pow _ _ hp) (Nat.le_self_pow (by norm_num) _))
  rw [h2, Nat.mul_right_comm, Nat.mul_two] at h3
  omega

/-- Both are at most `lim`. -/
theorem cost_lim (n B q : ℕ) : n * costX n B q + 2 * n + 8 ≤ 2 ^ 700 * ((q + 1) ^ 10 * (n + B + 3) ^ 60) :=
  cost_sum (2 ^ 671) (2 ^ 672) n (q + 1) (n + B + 3) _ _ (show 2 ^ 2 ≤ 2 ^ 671 from Nat.pow_le_pow_right (by norm_num) (by norm_num)) (Nat.le_add_left _ _) (by omega)
    (cost_any _ n q (q + 1) _ (n + B + 3) (by omega) (bits_le_sum n B) (Nat.le_succ q)) (pow_succ 2 671) (small_le (k := 672) (i := 2) (j := 47) le_rfl le_rfl)

end RangeLIS.Machine.CubeFinal
