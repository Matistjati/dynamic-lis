module

public import RangeLIS.LowerRand.Good
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Assembly: the cost of `romvChain` on every execution

A part of a larger file of the development: only what the theorems and tests of this project use, `copies_le`.
-/

@[expose] public section

namespace RangeLIS.Lower.Rand

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer

theorem copies_le {s : ℝ} (hs : 0 < s) :
    ∀ n : ℕ, 1 ≤ n → (2 * copiesHalf n : ℝ) ≤ 72 * (96 + 8 / s) * (n : ℝ) ^ s := by
  intro n hn
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set L := Nat.log 2 (48 * n ^ 4)
  have hpow : 2 ^ L ≤ 48 * n ^ 4 := Nat.pow_log_le_self 2 (by positivity)
  have hpowr : (2 : ℝ) ^ L ≤ 48 * (n : ℝ) ^ 4 := by exact_mod_cast hpow
  have hlog : (L : ℝ) * Real.log 2 ≤ Real.log 48 + 4 * Real.log n := by
    have e1 : Real.log (48 * (n : ℝ) ^ 4) = Real.log 48 + 4 * Real.log n := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    rw [← e1, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hpowr
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl48 : Real.log 48 ≤ 47 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 48 by norm_num); linarith
  have hln : Real.log n ≤ (n : ℝ) ^ s / s := Real.log_le_rpow_div (by positivity) hs
  have hns : (1 : ℝ) ≤ (n : ℝ) ^ s := Real.one_le_rpow hN hs.le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hL : (L : ℝ) ≤ 2 * (47 + 4 * ((n : ℝ) ^ s / s)) := by nlinarith
  have e : (2 * copiesHalf n : ℝ) = 72 * ((L : ℝ) + 1) := by
    simp only [copiesHalf]; push_cast; ring
  rw [e]
  have h8 : 8 * ((n : ℝ) ^ s / s) = 8 / s * (n : ℝ) ^ s := by ring
  have h8' : 0 ≤ 8 / s := by positivity
  nlinarith

end RangeLIS.Lower.Rand
