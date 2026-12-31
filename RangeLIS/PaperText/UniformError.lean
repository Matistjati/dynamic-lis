import RangeLIS.PaperText.MPartsCube
import RangeLIS.PaperText.UniformNums

/-!
# Theorem 1.1 of paper 1: the number of the random numbers as `q·lg n`

**Paper:** §"Every single assignment", proof of Theorem 1.1 of paper 1: "As `t ≤ n^B`, this is at most `n^{-B}` for some `Q = O(log n)`, where the constant depends on `B` only."  `error_bound` (`CParams.lean`) says that such a `Q` exists.
**`error_lg`**: `Q = q·lg n` will do, with one natural number `q` that depends on `B` only. So a program can compute `Q`.
-/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText DynLIS.CubeOuter

/-- `lg n ≤ 5 log n`. -/
theorem lg_le_log {n : ℕ} (hn : 2 ≤ n) : (lg n : ℝ) ≤ 5 * Real.log n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 2 ^ Nat.log 2 (n + 2) ≤ n ^ 2 := (Nat.pow_log_le_self 2 (by omega)).trans (by nlinarith)
  have h2 : (2 : ℝ) ^ Nat.log 2 (n + 2) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h1
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_pow] at h3
  have h4 := Real.log_two_gt_d9
  have h5 := Real.log_le_log (by norm_num) hn'
  have h6 : (0 : ℝ) ≤ (Nat.log 2 (n + 2) : ℕ) := Nat.cast_nonneg _
  have e : (lg n : ℝ) = (Nat.log 2 (n + 2) : ℕ) + 1 := by unfold lg; push_cast; ring
  rw [e]; push_cast at h3 ⊢; nlinarith

/-- `log n ≤ lg n`. -/
theorem log_le_lg {n : ℕ} (hn : 2 ≤ n) : Real.log n ≤ lg n := by
  have h1 : (n : ℝ) ≤ (2 : ℝ) ^ lg n := by exact_mod_cast (Uni.lt_two_lg n).le
  have h2 := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  exact h2.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h3)

/-- "The random numbers have `⌈log₂(1600 M)⌉` bits": at most `30 log n`. -/
theorem bits_le {n U : ℕ} (hn : 2 ≤ n) : (bits (cubePar n U).M : ℝ) ≤ 30 * Real.log n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h1, -, -, -⟩ := cubePar_S (U := U) hn
  obtain ⟨m1, -, -⟩ := cubePar_sum (U := U) hn
  have m2 : ((cubePar n U).M : ℝ) ≤ 4 * n := m1.trans (by
    have : (n : ℝ) ^ (2/3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at this; linarith)
  have M0 : 1 ≤ (cubePar n U).M := Nat.one_le_pow _ _ (by omega)
  have h5 : 1 < 1600 * (cubePar n U).M := by omega
  have h6 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h5
  have h7 : ((2 : ℝ) ^ (Nat.clog 2 (1600 * (cubePar n U).M)).pred) ≤ (n : ℝ) ^ 14 := by
    have : ((2 : ℝ) ^ (Nat.clog 2 (1600 * (cubePar n U).M)).pred) ≤ 1600 * (cubePar n U).M := by exact_mod_cast h6.le
    have h8 : (2 : ℝ) ^ 13 ≤ (n : ℝ) ^ 13 := pow_le_pow_left₀ (by norm_num) hn' 13
    have : (n : ℝ) ^ 14 = n ^ 13 * n := by ring
    nlinarith
  have h8 := Real.log_le_log (by positivity) h7
  rw [Real.log_pow, Real.log_pow] at h8
  have h9 := Real.log_two_gt_d9
  have h10 : (bits (cubePar n U).M : ℝ) ≤ ((Nat.clog 2 (1600 * (cubePar n U).M)).pred : ℕ) + 1 := by
    unfold bits; exact_mod_cast (by rw [Nat.pred_eq_sub_one]; omega : Nat.clog 2 (1600 * (cubePar n U).M) ≤ (Nat.clog 2 (1600 * (cubePar n U).M)).pred + 1)
  have h11 : (0 : ℝ) ≤ ((Nat.clog 2 (1600 * (cubePar n U).M)).pred : ℕ) := Nat.cast_nonneg _
  have h12 := Real.log_le_log (by norm_num) hn'
  push_cast at h8; nlinarith

/-- **`error_bound` with `Q = q·lg n`.** -/
theorem error_lg {B : ℝ} (hB : 1 ≤ B) : ∃ (q : ℕ) (K : ℝ), ∀ n U : ℕ, 2 ≤ n →
    ((q * lg n * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ ((q * lg n : ℕ) : ℝ) ≤ K * Real.log n ∧ ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B →
      ((cubePar n U).n' + 4 * t : ℝ) * (2 * (cubePar n U).M) ^ 2 * (31 / 32) ^ (q * lg n) ≤ (n : ℝ) ^ (-B) := by
  obtain ⟨K, h⟩ := error_bound hB
  refine ⟨⌈K⌉₊, 150 * ⌈K⌉₊, fun n U hn => ?_⟩
  obtain ⟨Q, -, q2, q3⟩ := h n U hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have l0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have k0 : (0 : ℝ) ≤ ⌈K⌉₊ := Nat.cast_nonneg _
  have l1 := lg_le_log hn
  have b := bits_le (U := U) hn
  have a1 : ((⌈K⌉₊ * lg n : ℕ) : ℝ) ≤ ⌈K⌉₊ * (5 * Real.log n) := by push_cast; exact mul_le_mul_of_nonneg_left l1 k0
  have le : Q ≤ ⌈K⌉₊ * lg n := by
    have : (Q : ℝ) ≤ ((⌈K⌉₊ * lg n : ℕ) : ℝ) := by
      push_cast
      calc (Q : ℝ) ≤ K * Real.log n := q2
        _ ≤ ⌈K⌉₊ * Real.log n := mul_le_mul_of_nonneg_right (Nat.le_ceil _) l0
        _ ≤ _ := mul_le_mul_of_nonneg_left (log_le_lg hn) k0
    exact_mod_cast this
  refine ⟨?_, a1.trans ?_, fun t ht => (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) le) (by positivity)).trans (q3 t ht)⟩
  · rw [Nat.cast_mul]
    calc _ ≤ (⌈K⌉₊ * (5 * Real.log n)) * (30 * Real.log n) := mul_le_mul a1 b (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  · have : 0 ≤ (⌈K⌉₊ : ℝ) * Real.log n := mul_nonneg k0 l0
    linarith

end RangeLIS.PaperText.Cube
