import RangeLIS.PaperText.SweepWhole

/-!
# The constants for the whole array: from `sizeW n = O(n lg² n)` positions to `n` places

`K` and `C` are those for `sizeW n` positions, `constT K C` and `C + 7` those for `n` places.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Sweep.Whole
open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.Cube
open RangeLIS.PaperText.Cube.GapList (lg_log)
open RangeLIS.Gap (two_le_lg lg_le)

noncomputable def constT (K : ℝ) (C : ℕ) : ℝ := 10 ^ 12 * 16 ^ C * K

variable {n : ℕ}

theorem log_half (hn : 2 ≤ n) (U : ℕ) : 1 ≤ 2 * Real.log (n + U) := by
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hU : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have := Real.log_two_gt_d9
  have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ n + U by linarith)
  linarith

theorem up_log {L : ℝ} (h : 1 ≤ 2 * L) {a b : ℕ} (hab : a ≤ b) : L ^ a ≤ 2 ^ (b - a) * L ^ b := by
  have h0 : 0 ≤ L := by linarith
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left, pow_add]
  calc L ^ a = L ^ a * 1 := (mul_one _).symm
    _ ≤ L ^ a * (2 * L) ^ c := mul_le_mul_of_nonneg_left (one_le_pow₀ h) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem size_log (hn : 2 ≤ n) (U : ℕ) : (sizeW n : ℝ) ≤ 28800 * Real.log (n + U) ^ 2 * n := by
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (sizeW n : ℝ) ≤ 768 * (lg n : ℝ) ^ 2 * ((n : ℝ) + 1) := by exact_mod_cast sizeW_le n
  have h3 := lg_log hn U
  have h4 : (lg n : ℝ) ^ 2 ≤ (5 * Real.log (n + U)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
  calc (sizeW n : ℝ) ≤ 768 * (lg n : ℝ) ^ 2 * ((n : ℝ) + 1) := h2
    _ ≤ 768 * (5 * Real.log (n + U)) ^ 2 * (1.5 * n) := by gcongr; linarith
    _ = _ := by ring

theorem log_size (hn : 2 ≤ n) (U : ℕ) : 0 ≤ Real.log (sizeW n + U) ∧ Real.log (sizeW n + U) ≤ 16 * Real.log (n + U) := by
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (n : ℝ) + 1 ≤ sizeW n := by exact_mod_cast le_sizeW n
  have hU : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  rw [show 16 * Real.log (n + U) = Real.log (((n : ℝ) + U) ^ 16) by rw [Real.log_pow]; norm_num]
  refine Real.log_le_log (by linarith) ?_
  have h2 : (sizeW n : ℝ) ≤ 768 * (lg n : ℝ) ^ 2 * ((n : ℝ) + 1) := by exact_mod_cast sizeW_le n
  have h5 : (lg n : ℝ) ≤ n + 2 := by exact_mod_cast lg_le n
  have h6 : (sizeW n : ℝ) ≤ 768 * (2 * (n : ℝ)) ^ 2 * (2 * n) := h2.trans (by gcongr <;> linarith)
  set s : ℝ := (n : ℝ) + U with hs
  have s2 : 2 ≤ s := by linarith
  have ns : (n : ℝ) ≤ s := by linarith
  have n3 : (n : ℝ) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by linarith) ns 3
  have s3 : s ≤ s ^ 3 := by nlinarith [mul_self_nonneg s, mul_pos (show (0 : ℝ) < s by linarith) (show (0 : ℝ) < s by linarith)]
  have s13 : (2 : ℝ) ^ 13 ≤ s ^ 13 := pow_le_pow_left₀ (by norm_num) s2 13
  have s0 : 0 ≤ s ^ 3 := by positivity
  calc (sizeW n : ℝ) + U ≤ 6144 * (n : ℝ) ^ 3 + s := by nlinarith
    _ ≤ 2 ^ 13 * s ^ 3 := by nlinarith
    _ ≤ s ^ 13 * s ^ 3 := mul_le_mul_of_nonneg_right s13 s0
    _ = _ := by ring

theorem cbrt_size (hn : 2 ≤ n) (U : ℕ) : (sizeW n : ℝ) ^ (1/3 : ℝ) ≤ 40 * Real.log (n + U) * (n : ℝ) ^ (1/3 : ℝ) := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h1 := log_half hn U
  have h2 := size_log hn U
  set L := Real.log (n + U)
  have L0 : 0 ≤ L := by linarith
  have h3 : (sizeW n : ℝ) ≤ (40 * L) ^ 3 * n := h2.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg L0 L0, mul_nonneg (mul_nonneg L0 L0) (show 0 ≤ 2 * L - 1 by linarith)]) h0)
  calc (sizeW n : ℝ) ^ (1/3 : ℝ) ≤ ((40 * L) ^ 3 * n) ^ (1/3 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) h3 (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) h0, ← Real.rpow_natCast (40 * L) 3, ← Real.rpow_mul (by positivity)]; norm_num

/-- **The time of one operation**: `z` bounds one assignment. -/
theorem grow_ops (hn : 2 ≤ n) (U C : ℕ) {K z : ℝ} (hK : 0 ≤ K) (h5 : 5 ≤ z) (hz : z ≤ K * (sizeW n : ℝ) ^ (1/3 : ℝ) * Real.log (sizeW n + U) ^ C) :
    (910 * (lg n : ℝ) ^ 4 + 1) * z + (910 * (lg n : ℝ) ^ 4 + 750000 * (lg n : ℝ) ^ 6 + 2) ≤ constT K C * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ (C + 7) := by
  obtain ⟨l0, l1⟩ := log_size hn U
  have g1 := lg_log hn U
  have g2 : (1 : ℝ) ≤ lg n := by exact_mod_cast (show 1 ≤ lg n by have := two_le_lg n; omega)
  have c := cbrt_size hn U
  have hL := log_half hn U
  set L := Real.log (n + U)
  have L0 : 0 ≤ L := by linarith
  set l : ℝ := ((lg n : ℕ) : ℝ)
  have b1 : z ≤ K * (40 * L * (n : ℝ) ^ (1/3 : ℝ)) * (16 * L) ^ C := hz.trans (by gcongr)
  have b2 : l ^ 6 ≤ 15625 * L ^ 6 := (pow_le_pow_left₀ (by linarith) g1 6).trans (le_of_eq (by ring))
  have b3 : l ^ 4 ≤ l ^ 6 := pow_le_pow_right₀ g2 (by norm_num)
  have b4 : 1 ≤ l ^ 6 := one_le_pow₀ g2
  have b5 : l ^ 6 * 1 ≤ l ^ 6 * z := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have b6 : l ^ 4 * z ≤ l ^ 6 * z := mul_le_mul_of_nonneg_right b3 (by linarith)
  have b7 : 1 * z ≤ l ^ 6 * z := mul_le_mul_of_nonneg_right b4 (by linarith)
  calc _ ≤ 752000 * (l ^ 6 * z) := by linarith
    _ ≤ 752000 * (15625 * L ^ 6 * (K * (40 * L * (n : ℝ) ^ (1/3 : ℝ)) * (16 * L) ^ C)) := by gcongr
    _ = 470000000000 * 16 ^ C * K * (n : ℝ) ^ (1/3 : ℝ) * L ^ (C + 7) := by rw [mul_pow, pow_add]; ring
    _ ≤ _ := by unfold constT; gcongr; norm_num

/-- **Preprocessing, and memory**: `y` for the layout. -/
theorem grow_prep (hn : 2 ≤ n) (U C : ℕ) {K x y : ℝ} (hK : 0 ≤ K) (h1 : 1 ≤ K * Real.log (n + U) ^ C) (hy : y ≤ 100000 * (lg n : ℝ) ^ 3 * (n + 1) + 100 * sizeW n) (hx : x ≤ K * sizeW n * Real.log (sizeW n + U) ^ C) :
    x + y ≤ constT K C * n * Real.log (n + U) ^ (C + 7) := by
  obtain ⟨l0, l1⟩ := log_size hn U
  have g1 := lg_log hn U
  have s := size_log hn U
  have hL := log_half hn U
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set L := Real.log (n + U)
  have L0 : 0 ≤ L := by linarith
  have u2 := up_log hL (show 2 ≤ 7 by norm_num)
  have u3 := up_log hL (show 3 ≤ 7 by norm_num)
  norm_num at u2 u3
  have b3 : (lg n : ℝ) ^ 3 ≤ (5 * L) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) g1 3
  have L7 : 0 ≤ L ^ 7 * n := by positivity
  have e3 : L ^ 3 * n ≤ 16 * (L ^ 7 * n) := by nlinarith
  have e2 : L ^ 2 * n ≤ 32 * (L ^ 7 * n) := by nlinarith
  have y1 : y ≤ 400000000 * (L ^ 7 * n) := by
    have : 100000 * (lg n : ℝ) ^ 3 * (n + 1) ≤ 100000 * (5 * L) ^ 3 * (1.5 * n) := by gcongr; linarith
    have e : 100000 * (5 * L) ^ 3 * (1.5 * n) = 18750000 * (L ^ 3 * n) := by ring
    linarith
  have one : (1 : ℝ) ≤ 16 ^ C := one_le_pow₀ (by norm_num)
  have y2 : L ^ 7 * n ≤ 16 ^ C * K * n * L ^ (C + 7) := by
    calc L ^ 7 * n = 1 * 1 * (L ^ 7 * n) := by ring
      _ ≤ 16 ^ C * (K * L ^ C) * (L ^ 7 * n) := by gcongr
      _ = _ := by rw [pow_add]; ring
  have x1 : x ≤ 921600 * (16 ^ C * K * n * L ^ (C + 7)) := by
    calc x ≤ K * (28800 * L ^ 2 * n) * (16 * L) ^ C := hx.trans (by gcongr)
      _ = 28800 * 16 ^ C * K * L ^ C * (L ^ 2 * n) := by rw [mul_pow]; ring
      _ ≤ 28800 * 16 ^ C * K * L ^ C * (32 * (L ^ 7 * n)) := by gcongr
      _ = _ := by rw [pow_add]; ring
  have nn : 0 ≤ 16 ^ C * K * n * L ^ (C + 7) := by positivity
  have e : constT K C * n * L ^ (C + 7) = 10 ^ 12 * (16 ^ C * K * n * L ^ (C + 7)) := by unfold constT; ring
  rw [e]; linarith

/-- The random bits. -/
theorem grow_bits (hn : 2 ≤ n) (C : ℕ) {K x y : ℝ} (hK : 0 ≤ K) (hx : x ≤ K * Real.log (sizeW n : ℝ) ^ 2) (hy : y ≤ K * Real.log (sizeW n : ℝ)) :
    x ≤ constT K C * Real.log n ^ 2 ∧ y ≤ constT K C * Real.log n := by
  obtain ⟨l0, l1⟩ := log_size hn 0
  rw [Nat.cast_zero, add_zero, add_zero] at l1
  rw [Nat.cast_zero, add_zero] at l0
  have hL : 0 ≤ Real.log n := by linarith
  have b3 : (1 : ℝ) ≤ 16 ^ C := one_le_pow₀ (by norm_num)
  have b4 : K ≤ 16 ^ C * K := le_mul_of_one_le_left hK b3
  have b5 : 0 ≤ (16 : ℝ) ^ C * K := by positivity
  unfold constT
  constructor
  · calc x ≤ K * (16 * Real.log n) ^ 2 := hx.trans (by gcongr)
      _ = 256 * K * Real.log n ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · calc y ≤ K * (16 * Real.log n) := hy.trans (by gcongr)
      _ = 16 * K * Real.log n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hL

/-- The number of operations and the probability. -/
theorem horizon_list (hn : 2 ≤ n) {B0 : ℝ} (hB : 1 ≤ B0) {t : ℕ} (ht : (t : ℝ) ≤ (n : ℝ) ^ B0) :
    ((t * sizeW n : ℕ) : ℝ) ≤ ((sizeW n + 1 : ℕ) : ℝ) ^ (B0 + 1) ∧ 1 - (n : ℝ) ^ (-B0) ≤ 1 - ((sizeW n + 1 : ℕ) : ℝ) ^ (-(B0 + 1)) := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 : n ≤ sizeW n := by have := le_sizeW n; omega
  have h3 : (n : ℝ) ≤ sizeW n := by exact_mod_cast h2
  obtain ⟨a, b⟩ := Gap.horizon_ops (hn.trans h2) hB (ht.trans (Real.rpow_le_rpow h1.le h3 (by linarith)))
  exact ⟨a, le_trans (sub_le_sub_left (Real.rpow_le_rpow_of_nonpos h1 h3 (by linarith)) 1) b⟩

end RangeLIS.PaperText.Sweep.Whole
