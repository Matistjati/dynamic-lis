import RangeLIS.PaperText.YGapListCost

/-!
# The constants for lists: from `slotN n ≤ 12 n` positions to `n` places

`K` and `C` are those for `slotN n` positions, `constL K C` and `C+2` those for `n` places. The two logarithms are the `5 lg² n` assignments of an insertion or deletion.
-/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.GapList

open RangeLIS.PaperText RangeLIS.Gap
open RangeLIS.PivotAlg (lg)

noncomputable def constL (K : ℝ) (C : ℕ) : ℝ := 1800 * 5 ^ C * K

variable {n : ℕ}

theorem le_slotN (n : ℕ) : n ≤ slotN n := (fits n).cap.trans (by rw [slotN, Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _))

/-- `log(12(n+U)) ≤ 5 log(n+U)`. -/
theorem log_slotN (hn : 2 ≤ n) (U : ℕ) : 0 ≤ Real.log (slotN n + U) ∧ Real.log (slotN n + U) ≤ 5 * Real.log (n + U) := by
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (slotN n : ℝ) ≤ 12 * n := by exact_mod_cast slotN_le' (by omega : 1 ≤ n)
  have h3 : (n : ℝ) ≤ slotN n := by exact_mod_cast le_slotN n
  have hU : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  rw [show 5 * Real.log (n + U) = Real.log (((n : ℝ) + U) ^ 5) by rw [Real.log_pow]; norm_num]
  refine Real.log_le_log (by linarith) ?_
  have h4 : (2 : ℝ) ≤ (n : ℝ) + U := by linarith
  have h5 : (2 : ℝ) ^ 4 ≤ ((n : ℝ) + U) ^ 4 := pow_le_pow_left₀ (by norm_num) h4 4
  calc (slotN n : ℝ) + U ≤ 2 ^ 4 * ((n : ℝ) + U) := by linarith
    _ ≤ ((n : ℝ) + U) ^ 4 * ((n : ℝ) + U) := mul_le_mul_of_nonneg_right h5 (by linarith)
    _ = _ := by ring

theorem lg_log (hn : 2 ≤ n) (U : ℕ) : (lg n : ℝ) ≤ 5 * Real.log (n + U) := by
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hU : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have h2 := Real.log_two_gt_d9
  have h3 : Real.log 2 ≤ Real.log (n + U) := Real.log_le_log (by norm_num) (by linarith)
  have h4 : (Nat.log 2 (n + 2) : ℝ) * Real.log 2 ≤ 2 * Real.log (n + U) := by
    rw [← Real.log_pow, show 2 * Real.log (n + U) = Real.log (((n : ℝ) + U) ^ 2) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    calc (2 : ℝ) ^ Nat.log 2 (n + 2) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      _ ≤ ((n : ℝ) + U) ^ 2 := by push_cast; nlinarith
  unfold lg
  push_cast
  have h5 : (0 : ℝ) ≤ Nat.log 2 (n + 2) := Nat.cast_nonneg _
  nlinarith

theorem cbrt_slotN (hn : 2 ≤ n) : (slotN n : ℝ) ^ (1/3 : ℝ) ≤ 3 * (n : ℝ) ^ (1/3 : ℝ) := by
  have h2 : (slotN n : ℝ) ≤ 12 * n := by exact_mod_cast slotN_le' (by omega : 1 ≤ n)
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  calc (slotN n : ℝ) ^ (1/3 : ℝ) ≤ (27 * (n : ℝ)) ^ (1/3 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    _ = 3 * (n : ℝ) ^ (1/3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) h0, show (27 : ℝ) = 3 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num

/-- **The time of operations**: `z` bounds one assignment. -/
theorem grow_ops (hn : 2 ≤ n) (U C : ℕ) {K z : ℝ} (hK : 0 ≤ K) (h5 : 5 ≤ z) (hz : z ≤ K * (slotN n : ℝ) ^ (1/3 : ℝ) * Real.log (slotN n + U) ^ C) :
    (5 * (lg n : ℝ) ^ 2 + 1) * z + (85 * (lg n : ℝ) ^ 2 + 4 * lg n + 6) ≤ constL K C * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ (C + 2) ∧
    2 * z + 4 * lg n + 23 ≤ constL K C * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ (C + 2) := by
  obtain ⟨l0, l1⟩ := log_slotN hn U
  have g1 := lg_log hn U
  have g2 : (2 : ℝ) ≤ lg n := by exact_mod_cast two_le_lg n
  have c := cbrt_slotN hn
  have hL : 0 ≤ Real.log (n + U) := by linarith
  set L := Real.log (n + U)
  set l : ℝ := ((lg n : ℕ) : ℝ)
  have b1 : z ≤ K * (3 * (n : ℝ) ^ (1/3 : ℝ)) * (5 * L) ^ C := hz.trans (by gcongr)
  have b2 : l ^ 2 ≤ 25 * L ^ 2 := by nlinarith
  have b3 : 600 * L ^ 2 * z ≤ constL K C * (n : ℝ) ^ (1/3 : ℝ) * L ^ (C + 2) := by
    calc 600 * L ^ 2 * z ≤ 600 * L ^ 2 * (K * (3 * (n : ℝ) ^ (1/3 : ℝ)) * (5 * L) ^ C) := mul_le_mul_of_nonneg_left b1 (by positivity)
      _ = _ := by unfold constL; rw [mul_pow, pow_add]; ring
  have b4 : 24 * l ^ 2 * z ≤ 600 * L ^ 2 * z := by nlinarith
  have b5 : 4 ≤ l ^ 2 := by nlinarith
  have b6 : 5 * l ^ 2 ≤ l ^ 2 * z := by nlinarith
  have b7 : 4 * z ≤ l ^ 2 * z := by nlinarith
  have b8 : 2 * l ≤ l ^ 2 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Preprocessing, and memory**: `z n` more for the layout. -/
theorem grow_prep (hn : 2 ≤ n) (U C : ℕ) {K x z : ℝ} (hK : 0 ≤ K) (h2 : z ≤ 15 * (K * Real.log (n + U) ^ C)) (hx : x ≤ K * slotN n * Real.log (slotN n + U) ^ C) :
    x + z * n ≤ constL K C * n * Real.log (n + U) ^ (C + 2) := by
  obtain ⟨l0, l1⟩ := log_slotN hn U
  have h1 : (slotN n : ℝ) ≤ 12 * n := by exact_mod_cast slotN_le' (by omega : 1 ≤ n)
  have h3 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 := Real.log_two_gt_d9
  have hU : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have h5 : Real.log 2 ≤ Real.log (n + U) := Real.log_le_log (by norm_num) (by linarith)
  set L := Real.log (n + U)
  have hL : 0 ≤ L := by linarith
  have b1 : x ≤ K * (12 * n) * (5 * L) ^ C := hx.trans (by gcongr)
  have b2 : 1 ≤ 3 * L ^ 2 := by nlinarith
  have b3 : (1 : ℝ) ≤ 5 ^ C := one_le_pow₀ (by norm_num)
  have b0 : 0 ≤ (n : ℝ) * (K * L ^ C) := by positivity
  have b4 : z * (n : ℝ) ≤ 15 * (n * (K * L ^ C)) := by nlinarith
  have b5 : (n : ℝ) * (K * L ^ C) ≤ 5 ^ C * (n * (K * L ^ C)) := le_mul_of_one_le_left b0 b3
  have b6 : x + z * n ≤ 27 * (5 ^ C * (n * (K * L ^ C))) := by
    have : K * (12 * n) * (5 * L) ^ C = 12 * (5 ^ C * (n * (K * L ^ C))) := by rw [mul_pow]; ring
    linarith
  have b7 : 0 ≤ (5 : ℝ) ^ C * (n * (K * L ^ C)) := by positivity
  calc x + z * n ≤ 27 * (5 ^ C * (n * (K * L ^ C))) * 1 := by linarith
    _ ≤ 27 * (5 ^ C * (n * (K * L ^ C))) * (3 * L ^ 2) := mul_le_mul_of_nonneg_left b2 (by linarith)
    _ ≤ 1800 * (5 ^ C * (n * (K * L ^ C))) * L ^ 2 := by nlinarith [mul_nonneg b7 (sq_nonneg L)]
    _ = _ := by unfold constL; rw [pow_add]; ring

/-- The random bits. -/
theorem grow_bits (hn : 2 ≤ n) (C : ℕ) {K x y : ℝ} (hK : 0 ≤ K) (hx : x ≤ K * Real.log (slotN n : ℝ) ^ 2) (hy : y ≤ K * Real.log (slotN n : ℝ)) :
    x ≤ constL K C * Real.log n ^ 2 ∧ y ≤ constL K C * Real.log n := by
  obtain ⟨l0, l1⟩ := log_slotN hn 0
  rw [Nat.cast_zero, add_zero, add_zero] at l1
  rw [Nat.cast_zero, add_zero] at l0
  have hL : 0 ≤ Real.log n := by linarith
  have b3 : (1 : ℝ) ≤ 5 ^ C := one_le_pow₀ (by norm_num)
  have b4 : K ≤ 5 ^ C * K := le_mul_of_one_le_left hK b3
  have b5 : 0 ≤ (5 : ℝ) ^ C * K := by positivity
  unfold constL
  constructor
  · calc x ≤ K * (5 * Real.log n) ^ 2 := hx.trans (by gcongr)
      _ = 25 * K * Real.log n ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · calc y ≤ K * (5 * Real.log n) := hy.trans (by gcongr)
      _ = 5 * K * Real.log n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hL

/-- The number of operations and the probability. -/
theorem horizon_list (hn : 2 ≤ n) {B0 : ℝ} (hB : 1 ≤ B0) {t : ℕ} (ht : (t : ℝ) ≤ (n : ℝ) ^ B0) :
    ((t * slotN n : ℕ) : ℝ) ≤ ((slotN n + 1 : ℕ) : ℝ) ^ (B0 + 1) ∧ 1 - (n : ℝ) ^ (-B0) ≤ 1 - ((slotN n + 1 : ℕ) : ℝ) ^ (-(B0 + 1)) := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3 : (n : ℝ) ≤ slotN n := by exact_mod_cast le_slotN n
  obtain ⟨a, b⟩ := Gap.horizon_ops (hn.trans (le_slotN n)) hB (ht.trans (Real.rpow_le_rpow h1.le h3 (by linarith)))
  exact ⟨a, le_trans (sub_le_sub_left (Real.rpow_le_rpow_of_nonpos h1 h3 (by linarith)) 1) b⟩

end RangeLIS.PaperText.Cube.GapList
