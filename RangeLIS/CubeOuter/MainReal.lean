module

public import RangeLIS.CubeOuter.MainRate

/-!
# From `lg`, `side` and prices to `log n`, `n^(1/3)` and `n^ε`

For an array of `N ≥ 2` cells, with `n = N + 3`: `lg (n + B) ≤ 30 log (N + B)` and `side n ≤ 5 N^(1/3)`. So the bounds of `mainPrice` are at most
`N · C log^k (N + B)` for preprocessing and `s · C N^(1/3) log^k (N + B)` for `s` assignments, with one constant `C = mainConst P c q` and
`k = P.e + 2`. The random bits, at most `576 q lg² n`, are counted with the preprocessing. Last, `log^k (N + N^b) ≤ K N^ε`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O8

open DirectLIS CubeOuter

theorem lg_le_log {m : ℕ} (h : 2 ≤ m) : (lg m : ℝ) ≤ 5 * Real.log m := by
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast h
  have l2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have a : (Nat.log 2 (m + 2) : ℝ) ≤ Real.log (m + 2) / Real.log 2 := by
    have := Real.natLog_le_logb (m + 2) 2
    simpa [Real.logb] using this
  have b : Real.log (m + 2) ≤ 2 * Real.log m := by
    rw [← Real.log_rpow (by linarith)]
    refine Real.log_le_log (by linarith) ?_
    norm_num
    nlinarith
  have d : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) m2
  have e : Real.log (m + 2) / Real.log 2 ≤ 5 * Real.log m - 1 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ Real.log m by linarith) (show 0 ≤ Real.log 2 - 0.6931471803 by linarith)]
  unfold lg
  push_cast
  linarith

variable {N B : ℕ}

theorem lg_real (h : 2 ≤ N) : (lg (N + 3 + B) : ℝ) ≤ 30 * Real.log (N + B) := by
  have a : lg (N + 3 + B) ≤ 6 * lg (N + B) := lg_wide (by omega)
  have b := lg_le_log (show 2 ≤ N + B by omega)
  have c : (lg (N + 3 + B) : ℝ) ≤ 6 * lg (N + B) := by exact_mod_cast a
  push_cast at b
  linarith

theorem side_real (h : 2 ≤ N) : (side (N + 3) : ℝ) ≤ 5 * (N : ℝ) ^ (1 / 3 : ℝ) := by
  have a := side_cube_le (show 3 ≤ N + 3 by omega)
  have b : side (N + 3) ^ 3 ≤ 125 * N := by omega
  have cube : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num
  refine le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity) ?_
  rw [mul_pow, cube]
  have : ((side (N + 3) ^ 3 : ℕ) : ℝ) ≤ (125 * N : ℕ) := by exact_mod_cast b
  push_cast at this
  linarith

/-- The random bits. -/
theorem bits_le {n m q : ℕ} (hn : 3 ≤ n) (h : n ≤ m) : Shared.width (side n) (side n ^ 2) * repetitions n q ≤ 576 * q * lg m ^ 2 := by
  have a : Nat.log 2 n + 1 ≤ lg m := by
    unfold lg
    have := Nat.log_mono_right (b := 2) (show n ≤ m + 2 by omega)
    omega
  have l := lg_pos m
  have w : Shared.width (side n) (side n ^ 2) ≤ 18 * lg m := (width_le hn).trans (by omega)
  unfold repetitions
  calc _ ≤ 18 * lg m * (32 * (lg m * q)) := by gcongr
    _ = 576 * q * lg m ^ 2 := by ring

/-- The constant of the final theorem; `P` and `c` are those of the chain, `q` the factor in the number of repetitions. -/
def mainConst (P : Price) (c q : ℕ) : ℝ := 5 * ((576 * q + (mainPrice P c q).c : ℕ) : ℝ) * 30 ^ (P.e + 2)

variable (P : Price) (c : ℕ) {q : ℕ}

theorem mainConst_nonneg (q : ℕ) : 0 ≤ mainConst P c q := by unfold mainConst; positivity

theorem unit_real (h : 2 ≤ N) (q : ℕ) :
    5 * (((576 * q + (mainPrice P c q).c) * lg (N + 3 + B) ^ (P.e + 2) : ℕ) : ℝ) ≤ mainConst P c q * Real.log (N + B) ^ (P.e + 2) := by
  have l := pow_le_pow_left₀ (Nat.cast_nonneg _) (lg_real (B := B) h) (P.e + 2)
  rw [mul_pow] at l
  unfold mainConst
  rw [Nat.cast_mul, Nat.cast_pow]
  calc _ = 5 * ((576 * q + (mainPrice P c q).c : ℕ) : ℝ) * (lg (N + 3 + B) : ℝ) ^ (P.e + 2) := by ring
    _ ≤ 5 * ((576 * q + (mainPrice P c q).c : ℕ) : ℝ) * (30 ^ (P.e + 2) * Real.log (N + B) ^ (P.e + 2)) := by gcongr
    _ = _ := by ring

theorem bits_real (h : 2 ≤ N) (q : ℕ) :
    ((Shared.width (side (N + 3)) (side (N + 3) ^ 2) * repetitions (N + 3) q : ℕ) : ℝ) ≤ mainConst P c q * Real.log N ^ 2 := by
  have a := bits_le (q := q) (show 3 ≤ N + 3 by omega) le_rfl
  have l := lg_real (B := 0) h
  simp only [add_zero, Nat.cast_zero] at l
  have l2 := pow_le_pow_left₀ (Nat.cast_nonneg _) l 2
  rw [mul_pow] at l2
  have p : (30 : ℝ) ^ 2 ≤ 30 ^ (P.e + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc _ ≤ ((576 * q * lg (N + 3) ^ 2 : ℕ) : ℝ) := by exact_mod_cast a
    _ = ((576 * q : ℕ) : ℝ) * (lg (N + 3) : ℝ) ^ 2 := by push_cast; ring
    _ ≤ ((576 * q : ℕ) : ℝ) * (30 ^ 2 * Real.log N ^ 2) := by gcongr
    _ ≤ (5 * ((576 * q + (mainPrice P c q).c : ℕ) : ℝ)) * (30 ^ (P.e + 2) * Real.log N ^ 2) := by
        gcongr
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) (mainPrice P c q).c]
    _ = _ := by unfold mainConst; ring

/-- Preprocessing, with the random bits. -/
theorem prep_real (h : 2 ≤ N) {x : ℕ} (hx : x ≤ (mainPrice P c q).unit (N + 3 + B) 0 * (N + 3)) :
    ((Shared.width (side (N + 3)) (side (N + 3) ^ 2) * repetitions (N + 3) q + x : ℕ) : ℝ) ≤
      N * (mainConst P c q * Real.log (N + B) ^ (P.e + 2)) := by
  have a := bits_le (q := q) (show 3 ≤ N + 3 by omega) (show N + 3 ≤ N + 3 + B by omega)
  have l := lg_pos (N + 3 + B)
  set L := lg (N + 3 + B) with hL
  have b : 576 * q * L ^ 2 ≤ 576 * q * L ^ (P.e + 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right l (by omega))
  have d : (mainPrice P c q).unit (N + 3 + B) 0 = (mainPrice P c q).c * L ^ (P.e + 2) := by simp [Price.unit, mainPrice, hL]
  rw [d] at hx
  have e : 576 * q * L ^ (P.e + 2) ≤ 576 * q * L ^ (P.e + 2) * (N + 3) := Nat.le_mul_of_pos_right _ (by omega)
  have f : Shared.width (side (N + 3)) (side (N + 3) ^ 2) * repetitions (N + 3) q + x ≤
      N * (5 * ((576 * q + (mainPrice P c q).c) * L ^ (P.e + 2))) := by
    calc _ ≤ 576 * q * L ^ (P.e + 2) * (N + 3) + (mainPrice P c q).c * L ^ (P.e + 2) * (N + 3) := by omega
      _ = (N + 3) * ((576 * q + (mainPrice P c q).c) * L ^ (P.e + 2)) := by ring
      _ ≤ (5 * N) * ((576 * q + (mainPrice P c q).c) * L ^ (P.e + 2)) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have g := unit_real P c (B := B) h q
  rw [← hL] at g
  refine (Nat.cast_le.mpr f).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul 5]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast g) (Nat.cast_nonneg _)

/-- The steps of `s` assignments together. -/
theorem steps_real (h : 2 ≤ N) {s x : ℕ} (hx : x ≤ (mainPrice P c q).unit (N + 3 + B) 0 * (s * side (N + 3))) :
    (x : ℝ) ≤ s * (mainConst P c q * (N : ℝ) ^ (1 / 3 : ℝ) * Real.log (N + B) ^ (P.e + 2)) := by
  have d : (mainPrice P c q).unit (N + 3 + B) 0 = (mainPrice P c q).c * lg (N + 3 + B) ^ (P.e + 2) := by simp [Price.unit, mainPrice]
  rw [d] at hx
  have f : x ≤ s * (((576 * q + (mainPrice P c q).c) * lg (N + 3 + B) ^ (P.e + 2)) * side (N + 3)) :=
    hx.trans (by
      calc _ = s * (((mainPrice P c q).c * lg (N + 3 + B) ^ (P.e + 2)) * side (N + 3)) := by ring
        _ ≤ _ := by gcongr; omega)
  have g := unit_real P c (B := B) h q
  have t := side_real h
  refine (Nat.cast_le.mpr f).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul _ (side (N + 3))]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  set U := (((576 * q + (mainPrice P c q).c) * lg (N + 3 + B) ^ (P.e + 2) : ℕ) : ℝ)
  have u0 : 0 ≤ U := Nat.cast_nonneg _
  calc U * side (N + 3) ≤ U * (5 * (N : ℝ) ^ (1 / 3 : ℝ)) := by gcongr
    _ = (N : ℝ) ^ (1 / 3 : ℝ) * (5 * U) := by ring
    _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (mainConst P c q * Real.log (N + B) ^ (P.e + 2)) := by gcongr
    _ = _ := by ring

/-- Powers of logarithms are below every power, also when the values are as large as `N^b`. -/
theorem log_rate (k b : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
    Real.log (N + (N ^ b : ℕ)) ^ k ≤ K * (N : ℝ) ^ ε := by
  refine ⟨((b + 2) * ((k + 1) / ε)) ^ k, by positivity, fun N h => ?_⟩
  have n2 : (2 : ℝ) ≤ N := by exact_mod_cast h
  have n0 : (0 : ℝ) ≤ N := by linarith
  have a : N + N ^ b ≤ N ^ (b + 2) := by
    have p : 0 < N ^ b := by positivity
    calc N + N ^ b ≤ N * N ^ b + N * N ^ b := by
          gcongr
          · exact Nat.le_mul_of_pos_right _ p
          · exact Nat.le_mul_of_pos_left _ (by omega)
      _ = 2 * (N * N ^ b) := by ring
      _ ≤ N * (N * N ^ b) := by gcongr
      _ = N ^ (b + 2) := by ring
  have a' : (N : ℝ) + (N ^ b : ℕ) ≤ (N : ℝ) ^ (b + 2) := by exact_mod_cast a
  have l : Real.log (N + (N ^ b : ℕ)) ≤ (b + 2) * Real.log N := by
    refine (Real.log_le_log (by positivity) a').trans (le_of_eq ?_)
    rw [Real.log_pow]; push_cast; ring
  have lo : 0 ≤ Real.log (N + (N ^ b : ℕ)) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (N ^ b); linarith)
  have δ : 0 < ε / (k + 1) := by positivity
  have r : Real.log N ≤ (k + 1) / ε * (N : ℝ) ^ (ε / (k + 1)) := by
    have := Real.log_le_rpow_div n0 δ
    calc _ ≤ _ := this
      _ = _ := by field_simp
  calc Real.log (N + (N ^ b : ℕ)) ^ k ≤ ((b + 2) * ((k + 1) / ε * (N : ℝ) ^ (ε / (k + 1)))) ^ k := by
        refine pow_le_pow_left₀ lo (l.trans ?_) k
        gcongr
    _ = ((b + 2) * ((k + 1) / ε)) ^ k * ((N : ℝ) ^ (ε / (k + 1))) ^ k := by rw [← mul_pow]; ring
    _ ≤ ((b + 2) * ((k + 1) / ε)) ^ k * (N : ℝ) ^ ε := by
        gcongr
        rw [← Real.rpow_natCast, ← Real.rpow_mul n0]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

end DynLIS.CubeOuter.O8
