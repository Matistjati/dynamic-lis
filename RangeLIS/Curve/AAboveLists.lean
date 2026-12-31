import RangeLIS.Curve.AAboveStatements
import RangeLIS.Curve.AGrowMain

/-!
# Lists above one third: the proof

**Paper:** `lem:regions`, `def:group`.

**`above_lists`**: `AboveLists Φ` from `AboveText Φ` alone, with `lists_one` for one `n` and one `S`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Above

open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.XGap
open RangeLIS.Gap (slotN)
open RangeLIS.Curve.Ind (Step)
open RangeLIS.Curve.Top

section numbers
variable {n S : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hS : (n : ℝ) ^ (1 / 3 + ε) ≤ S)
include hn hS

theorem one_le_S (hε : 0 < ε) : (1 : ℝ) ≤ S := (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)).trans hS

/-- "`(2X)^(1/3+ε) ≤ (24n)^(1/3+ε) ≤ 5 n^(1/3+ε) ≤ 5S` for `ε ≤ 1/6`." -/
theorem less_range (hε : 0 < ε) : ((2 * slotN n : ℕ) : ℝ) ^ (1 / 3 + min ε (1 / 6)) ≤ (lessS S (2 * slotN n) : ℕ) := by
  obtain ⟨N2, -, N24, -⟩ := slots_facts hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have N1 : (1 : ℝ) ≤ ((2 * slotN n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * slotN n)
  have m0 : 0 < min ε (1 / 6 : ℝ) := lt_min hε (by norm_num)
  have m1 := min_le_left ε (1 / 6 : ℝ)
  have m2 := min_le_right ε (1 / 6 : ℝ)
  have r : (24 : ℝ) ^ (1 / 3 + min ε (1 / 6)) ≤ 5 := by
    calc _ ≤ (24 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = √24 := (Real.sqrt_eq_rpow 24).symm
      _ ≤ 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [lessS, Nat.cast_min]
  refine le_min ?_ ?_
  · calc _ ≤ (24 * (n : ℝ)) ^ (1 / 3 + min ε (1 / 6)) := Real.rpow_le_rpow (by linarith) N24 (by linarith)
      _ = 24 ^ (1 / 3 + min ε (1 / 6)) * (n : ℝ) ^ (1 / 3 + min ε (1 / 6)) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 5 * S := mul_le_mul r ((Real.rpow_le_rpow_of_exponent_le n1 (by linarith)).trans hS) (by positivity) (by norm_num)
      _ = _ := by push_cast; rfl
  · calc _ ≤ ((2 * slotN n : ℕ) : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le N1 (by linarith)
      _ = _ := Real.rpow_one _

/-- "The bound for a query becomes `√(2X / min(5S, 2X)) ≤ max(√(24n/(5S)), 1) = O(√(n/S))`." -/
theorem less_query (hε : 0 < ε) (hS' : S ≤ n) : √(((2 * slotN n : ℕ) : ℝ) / (lessS S (2 * slotN n) : ℕ)) ≤ 3 * √((n : ℝ) / S) := by
  obtain ⟨N2, -, N24, -⟩ := slots_facts hn
  have s1 := one_le_S hn hS hε
  have sn : (S : ℝ) ≤ n := by exact_mod_cast hS'
  have N0 : (0 : ℝ) < ((2 * slotN n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * slotN n)
  have r1 : 1 ≤ (n : ℝ) / S := (one_le_div (by linarith)).2 sn
  have key : ((2 * slotN n : ℕ) : ℝ) / (lessS S (2 * slotN n) : ℕ) ≤ 9 * ((n : ℝ) / S) := by
    rcases Nat.le_total (5 * S) (2 * slotN n) with c | c
    · rw [lessS, min_eq_left c, div_le_iff₀ (by push_cast; linarith)]
      have : 9 * ((n : ℝ) / S) * ((5 * S : ℕ) : ℝ) = 45 * n := by push_cast; field_simp; ring
      rw [this]; linarith
    · rw [lessS, min_eq_right c, div_self N0.ne']; linarith
  calc _ ≤ √(9 * ((n : ℝ) / S)) := Real.sqrt_le_sqrt key
    _ = 3 * √((n : ℝ) / S) := by rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end numbers

/-- **cor:lists for thm:above-third.** -/
theorem above_lists {Φ : ℕ → Step} (h : AboveText Φ) : AboveLists Φ := by
  intro ε B hε hB
  obtain ⟨N, κ, D₀, H⟩ := h (min ε (1 / 6)) (B + 3) (lt_min hε (by norm_num)) (by linarith)
  set D := |D₀|
  have hD : 0 ≤ D := abs_nonneg _
  set E := D * 6 ^ κ
  have hE : 0 ≤ E := by positivity
  refine ⟨N, κ + 2, 46656 * D + 300 * E + 1000, fun n S hn hS hS' => ?_⟩
  set D' := 46656 * D + 300 * E + 1000
  have hD' : 0 ≤ D' := by positivity
  obtain ⟨N2, -, N24, -⟩ := slots_facts hn
  obtain ⟨T1, T2⟩ := H (2 * slotN n) (lessS S (2 * slotN n)) N2 (less_range hn hS hε) (min_le_right _ _)
  obtain ⟨l0, l1⟩ := log_slots hn
  obtain ⟨o1, o2⟩ := odds_slots hn hB
  have L1 := one_logb hn
  have lgL : (lg n : ℝ) ≤ 3 * Real.logb 2 n := (PaperText.E.lg_le_log hn).1
  have s1 := one_le_S hn hS hε
  have sn : (S : ℝ) ≤ n := by exact_mod_cast hS'
  have w1 : 1 ≤ √((n : ℝ) / S) := Real.one_le_sqrt.2 ((one_le_div (by linarith)).2 sn)
  have w3 := less_query hn hS hε hS'
  have ss : ((lessS S (2 * slotN n) : ℕ) : ℝ) ≤ 5 * S := by exact_mod_cast min_le_left (5 * S) (2 * slotN n)
  set L := Real.logb 2 (n : ℝ)
  set w := √((n : ℝ) / S)
  set LN := Real.logb 2 ((2 * slotN n : ℕ) : ℝ)
  have k1 : 1 ≤ L ^ κ := one_le_pow₀ L1
  have k2 : 1 ≤ L ^ 2 := one_le_pow₀ L1
  have kk : L ^ (κ + 2) = L ^ κ * L ^ 2 := pow_add L κ 2
  have k3 : L ^ κ ≤ L ^ (κ + 2) := pow_le_pow_right₀ L1 (by omega)
  have k4 : L ^ 2 ≤ L ^ (κ + 2) := pow_le_pow_right₀ L1 (by omega)
  have k5 : L ≤ L ^ 2 := by nlinarith
  -- a bound for the array in terms of `n`
  have up : ∀ x y : ℝ, 0 ≤ x → x ≤ y → D * (x * LN ^ κ) ≤ E * (y * L ^ κ) := fun x y hx hy => by
    calc _ ≤ D * (y * (6 * L) ^ κ) := mul_le_mul_of_nonneg_left (mul_le_mul hy (pow_le_pow_left₀ l0 l1 κ) (by positivity) (hx.trans hy)) hD
      _ = _ := by rw [mul_pow]; ring
  intro Lk bits
  refine ⟨?_, fun z => ?_⟩
  · have b1 : (bits : ℝ) ≤ D * LN ^ 6 := T1.trans (mul_le_mul_of_nonneg_right (le_abs_self D₀) (by positivity))
    calc _ ≤ D * (6 * L) ^ 6 := b1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0 l1 6) hD)
      _ = 46656 * D * L ^ 6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simp only [D']; linarith) (by positivity)
  have T3 := T2.up (le_abs_self D₀) (by positivity) (by positivity) (by positivity)
  refine Facts.lists (by positivity) (lists_one (S := fun m => aboveText Φ N m (lessS S m)) (St := fun m => AboveStores Φ N m (lessS S m)) z (by omega) (by positivity) (by positivity) (by positivity) T3 o1 o2 ?_ ?_ ?_)
  · have u := up _ _ (Nat.cast_nonneg _) N24
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have a1 : (n : ℝ) * L ^ κ ≤ n * L ^ (κ + 2) := mul_le_mul_of_nonneg_left k3 n0
    have a2 : (n : ℝ) ≤ n * L ^ (κ + 2) := le_mul_of_one_le_right n0 (k1.trans k3)
    have a3 := mul_le_mul_of_nonneg_left a1 hE
    have a4 : (24 * E + 300) * (n * L ^ (κ + 2)) ≤ D' * (n * L ^ (κ + 2)) := mul_le_mul_of_nonneg_right (by simp only [D']; linarith) (by positivity)
    linarith
  · have u := up _ _ (Nat.cast_nonneg _) ss
    have a1 : (1 : ℝ) ≤ S * L ^ κ := one_le_mul_of_one_le_of_one_le s1 k1
    have a2 : (lg n : ℝ) ^ 2 ≤ 9 * L ^ 2 := by
      calc _ ≤ (3 * L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) lgL 2
        _ = _ := by ring
    calc _ ≤ 5 * (9 * L ^ 2) * ((5 * E + 21) * (S * L ^ κ)) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = (225 * E + 945) * (S * L ^ (κ + 2)) := by rw [kk]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simp only [D']; linarith) (by positivity)
  · have u := up _ _ (Real.sqrt_nonneg _) w3
    have w0 : 0 ≤ w := by linarith
    have a3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k3 w0) hE
    have a4 : L ^ (κ + 2) ≤ w * L ^ (κ + 2) := le_mul_of_one_le_left (by positivity) w1
    have a5 : (3 * E + 11) * (w * L ^ (κ + 2)) ≤ D' * (w * L ^ (κ + 2)) := mul_le_mul_of_nonneg_right (by simp only [D']; linarith) (by positivity)
    linarith

end RangeLIS.Curve.Above
