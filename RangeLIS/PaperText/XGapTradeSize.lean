import RangeLIS.PaperText.XGapTrade
import RangeLIS.PaperText.XGapMemory

/-!
# Paper 2 with insertions, deletions and empty places: the sizes

"The structure with `2X` in place of `n` and `4S` in place of `S`.  This is allowed, since `4S ≤ 4n < 2X` and `(2X)³ ≤ (24n)³ ≤ 4⁷ S⁷`."  Here `X = slotN n`.  "All bounds grow by at most a constant factor": `log_double`, `query_double`.  The number of requests and the probability: `odds_double`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.BelowHalf.Odds (tapes numBits)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.Below.Trade (Fit tradeText TradeStores trade_all power_fit power_real)

/-! ### Sizes -/

theorem slotN_ge (n : ℕ) : 2 * n ≤ slotN n := by
  have h0 := two_le_lg n
  have h1 : n < lg n * (n / lg n + 1) := Nat.lt_mul_div_succ n (by omega)
  have h2 : n / lg n < 2 ^ slotH n := Nat.lt_pow_succ_log_self (by norm_num) _
  have h3 : lg n * (n / lg n + 1) ≤ lg n * 2 ^ slotH n := Nat.mul_le_mul_left _ h2
  rw [slotN, slotS, Nat.mul_assoc]; omega

variable {n S : ℕ}

theorem fit_double (h : Fit n S) : Fit (2 * slotN n) (4 * S) := by
  have h1 := slotN_ge n
  have h2 := slotN_le' (n := n) (by have := h.two; have := h.le; omega)
  refine ⟨by have := h.two; omega, by have := h.le; omega, ?_⟩
  calc (2 * slotN n) ^ 3 ≤ (24 * n) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 13824 * n ^ 3 := by ring
    _ ≤ 16384 * S ^ 7 := Nat.mul_le_mul (by norm_num) h.pow
    _ = (4 * S) ^ 7 := by ring

section reals
variable (h : Fit n S)
include h

theorem n_two : 2 ≤ n := h.two.trans h.le

theorem log_one : 1 ≤ Real.logb 2 n := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast n_two h
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact this

theorem log_double : 0 ≤ Real.logb 2 ((2 * slotN n : ℕ) : ℝ) ∧ Real.logb 2 ((2 * slotN n : ℕ) : ℝ) ≤ 6 * Real.logb 2 n := by
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast n_two h
  have h1 : ((2 * slotN n : ℕ) : ℝ) ≤ 24 * n := by exact_mod_cast (by have := slotN_le' (n := n) (by have := n_two h; omega); omega : 2 * slotN n ≤ 24 * n)
  have h2 : (1 : ℝ) ≤ ((2 * slotN n : ℕ) : ℝ) := by exact_mod_cast (by have := slotN_ge n; have := n_two h; omega : 1 ≤ 2 * slotN n)
  refine ⟨Real.logb_nonneg (by norm_num) h2, ?_⟩
  calc _ ≤ Real.logb 2 (24 * n) := Real.logb_le_logb_of_le (by norm_num) (by linarith) h1
    _ = Real.logb 2 24 + Real.logb 2 n := Real.logb_mul (by norm_num) (by positivity)
    _ ≤ 5 + Real.logb 2 n := by
        have : Real.logb 2 24 ≤ 5 := by
          rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
        linarith
    _ ≤ _ := by linarith [log_one h]

theorem lg_real : (lg n : ℝ) ≤ 3 * Real.logb 2 n := by
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast n_two h
  have h1 : (Nat.log 2 (n + 2) : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := Real.natLog_le_logb _ _
  have h2 : Real.logb 2 ((n + 2 : ℕ) : ℝ) ≤ Real.logb 2 (2 * n) := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by push_cast; linarith)
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at h2
  have h3 : (lg n : ℝ) = Nat.log 2 (n + 2) + 1 := by rw [lg]; push_cast; ring
  rw [h3]; linarith [log_one h]

theorem query_double : (((2 * slotN n : ℕ) : ℝ) / ((4 * S : ℕ) : ℝ) ^ 2) ^ 4 + √(((2 * slotN n : ℕ) : ℝ) / ((4 * S : ℕ) : ℝ)) ≤ 6 * (((n : ℝ) / (S : ℝ) ^ 2) ^ 4 + √((n : ℝ) / S)) := by
  have h1 : ((2 * slotN n : ℕ) : ℝ) ≤ 24 * n := by exact_mod_cast (by have := slotN_le' (n := n) (by have := n_two h; omega); omega : 2 * slotN n ≤ 24 * n)
  have S0 : (0 : ℝ) < S := by exact_mod_cast (by have := h.two; omega : 0 < S)
  have a1 : ((2 * slotN n : ℕ) : ℝ) / ((4 * S : ℕ) : ℝ) ^ 2 ≤ 3 / 2 * ((n : ℝ) / (S : ℝ) ^ 2) := by
    calc _ ≤ 24 * (n : ℝ) / ((4 * S : ℕ) : ℝ) ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
      _ = _ := by push_cast; field_simp; ring
  have a2 : ((2 * slotN n : ℕ) : ℝ) / ((4 * S : ℕ) : ℝ) ≤ 6 ^ 2 * ((n : ℝ) / S) := by
    calc _ ≤ 24 * (n : ℝ) / ((4 * S : ℕ) : ℝ) := div_le_div_of_nonneg_right h1 (by positivity)
      _ = 6 * ((n : ℝ) / S) := by push_cast; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have a3 := pow_le_pow_left₀ (by positivity) a1 4
  have a4 := Real.sqrt_le_sqrt a2
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at a4
  rw [mul_pow] at a3
  have a5 : 0 ≤ ((n : ℝ) / (S : ℝ) ^ 2) ^ 4 := by positivity
  have a6 : ((3 : ℝ) / 2) ^ 4 ≤ 6 := by norm_num
  linarith [mul_le_mul_of_nonneg_right a6 a5]

theorem one_le_query : 1 ≤ ((n : ℝ) / (S : ℝ) ^ 2) ^ 4 + √((n : ℝ) / S) := by
  have S0 : (0 : ℝ) < S := by exact_mod_cast (by have := h.two; omega : 0 < S)
  have : 1 ≤ √((n : ℝ) / S) := by
    rw [Real.one_le_sqrt, one_le_div S0]; exact_mod_cast h.le
  linarith [show 0 ≤ ((n : ℝ) / (S : ℝ) ^ 2) ^ 4 by positivity]

/-- "`t ≤ n^B` operations on the list are" few enough "operations on `A'`"; and the probability. -/
theorem odds_double {B : ℝ} (hB : 1 ≤ B) : ((⌊(n : ℝ) ^ B⌋₊ * (5 * lg n ^ 2 + 1) : ℕ) : ℝ) ≤ ((2 * slotN n : ℕ) : ℝ) ^ (B + 3) ∧ ((2 * slotN n : ℕ) : ℝ) ^ (-(B + 3)) ≤ (n : ℝ) ^ (-B) := by
  have n2 := n_two h
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have e1 : 4 * n ≤ 2 * slotN n := by have := slotN_ge n; omega
  have e2 : (n : ℝ) ≤ ((2 * slotN n : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * slotN n)
  have N0 : (0 : ℝ) < ((2 * slotN n : ℕ) : ℝ) := by linarith
  constructor
  · have h1 : ((⌊(n : ℝ) ^ B⌋₊ : ℕ) : ℝ) ≤ ((2 * slotN n : ℕ) : ℝ) ^ B := (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by linarith) e2 (by linarith))
    have h2 : 5 * lg n ^ 2 + 1 ≤ (2 * slotN n) ^ 3 := by
      have l1 : lg n ≤ 2 * n := (lg_le n).trans (by omega)
      calc 5 * lg n ^ 2 + 1 ≤ 5 * (2 * n) ^ 2 + 1 := by gcongr
        _ ≤ (4 * n) ^ 3 := by nlinarith [Nat.mul_le_mul n2 (Nat.le_refl (n * n)), Nat.mul_le_mul n2 n2]
        _ ≤ _ := Nat.pow_le_pow_left e1 3
    rw [Real.rpow_add N0, Nat.cast_mul]
    refine mul_le_mul h1 ?_ (Nat.cast_nonneg _) (by positivity)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast h2
  · calc _ ≤ ((2 * slotN n : ℕ) : ℝ) ^ (-B) := Real.rpow_le_rpow_of_exponent_le (n1.trans e2) (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by linarith) e2 (by linarith)

end reals

end RangeLIS.PaperText.XGap
