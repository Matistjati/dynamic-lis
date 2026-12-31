import RangeLIS.PaperText.DBackPrice

/-! # "Every single assignment: copies in the background", 14: `G = Õ(1)`, for the parameters of the text -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

/-- The constant of a build in units: `K` is the constant for the number `Q`, and `D`, `C` belong to the prices (`cube_prices`). -/
noncomputable def buildC (K D : ℝ) (C : ℕ) : ℝ := 32 * D + 125577000 * (|K| + 2) * (15 * 2 ^ C + 4 * D)

/-- The constant of the budget. -/
noncomputable def budgetC (K D : ℝ) (C : ℕ) : ℝ :=
  20000000000 * (|K| + 2) ^ 2 * (D + 2 ^ C) * (9203 * 2 ^ C + 12210 * (5 * D + 8 * 2 ^ C)) + buildC K D C * 2 ^ (C + 1) + 6 * 2 ^ (2 * C + 6)

theorem buildC_nonneg (K : ℝ) {D : ℝ} (hD : 0 ≤ D) (C : ℕ) : 0 ≤ buildC K D C := by unfold buildC; have := abs_nonneg K; positivity

/-- "A build takes `Õ(M)` steps", for the parameters of the text. -/
theorem cube_build_le {n U Q : ℕ} (hn : 2 ≤ n) {K D : ℝ} (hD : 0 ≤ D) {C : ℕ} (hQ : (Q : ℝ) ≤ K * Real.log n) (h1 : (unitCost (cubePar n U) : ℝ) ≤ D * Real.log (n + U) ^ C)
    (h2 : ((planPrice Q (unitCost (cubePar n U)) (cubePar n U).M (cubePar n U).Y (unitCost (cubePar n U)) : ℕ) : ℝ) ≤ D * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n + U) ^ C) :
    ((buildPrice Q (cubePar n U).M (lgY (cubePar n U).Y) (unitCost (cubePar n U)) (planPrice Q (unitCost (cubePar n U)) (cubePar n U).M (cubePar n U).Y (unitCost (cubePar n U))) : ℕ) : ℝ) ≤
      buildC K D C * ((n : ℝ) ^ (1/3 : ℝ)) ^ 2 * Real.log (n + U) ^ (C + 5) := by
  obtain ⟨m1, -, -⟩ := cubePar_sum (U := U) hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have l2 : 1 / 2 ≤ Real.log n := by have := Real.log_two_gt_d9; have := Real.log_le_log (by norm_num) hn'; linarith
  have lN : Real.log n ≤ Real.log (n + U) := Real.log_le_log (by linarith) (by linarith)
  have k0 := abs_nonneg K
  have e2 : (n : ℝ) ^ (2 / 3 : ℝ) = ((n : ℝ) ^ (1/3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  rw [e2] at h2 m1
  have hq : (Q : ℝ) + 1 ≤ (|K| + 2) * Real.log (n + U) := by
    have : K * Real.log n ≤ |K| * Real.log (n + U) := mul_le_mul (le_abs_self K) lN (by linarith) k0
    linarith
  have := build_sum (x := (n : ℝ) ^ (1/3 : ℝ)) (m := (Nat.log 2 (cubePar n U).M : ℕ) + 1) (l := (lgY (cubePar n U).Y : ℕ)) (M := (cubePar n U).M) (by linarith : 1 / 2 ≤ Real.log (n + U)) hD
    (by linarith : 0 ≤ |K| + 2) (Nat.cast_nonneg (unitCost (cubePar n U))) (Nat.cast_nonneg _) (by positivity) (Nat.cast_nonneg _) h1 h2 m1 hq (logs_le (U := U) hn)
  unfold buildPrice buildC; push_cast at this ⊢; exact this

/-- **`G = Õ(1)`**: the budget of a round is at most a constant times a power of the logarithm. -/
theorem cube_budget_le {n U Q : ℕ} (hn : 2 ≤ n) {K D : ℝ} (hD : 0 ≤ D) {C : ℕ} (hQ : (Q : ℝ) ≤ K * Real.log n) (h1 : (unitCost (cubePar n U) : ℝ) ≤ D * Real.log (n + U) ^ C)
    (h2 : ((planPrice Q (unitCost (cubePar n U)) (cubePar n U).M (cubePar n U).Y (unitCost (cubePar n U)) : ℕ) : ℝ) ≤ D * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n + U) ^ C) :
    (cubeBudget (cubePar n U) Q : ℝ) ≤ budgetC K D C * Real.log (n + U) ^ (2 * C + 6) := by
  have hb := cube_build_le (U := U) hn hD hQ h1 h2
  obtain ⟨hS, S1, S2, x1⟩ := cubePar_S (U := U) hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have l2 : 1 / 2 ≤ Real.log n := by have := Real.log_two_gt_d9; have := Real.log_le_log (by norm_num) hn'; linarith
  have lN : Real.log n ≤ Real.log (n + U) := Real.log_le_log (by linarith) (by linarith)
  have L0 : 1 / 2 ≤ Real.log (n + U) := by linarith
  have hE := buildC_nonneg K hD C
  have k0 := abs_nonneg K
  have x0 : (0 : ℝ) < (n : ℝ) ^ (1/3 : ℝ) := by linarith
  -- the common factor of the prices of the events, from `price_le` with `B = 0`, `β = 0`
  have hG := price_le (U := U) hn (Q := Q) (τ := unitCost (cubePar n U)) (B := 0) (β := 0) hQ
  dsimp only at hG
  obtain ⟨e1, e2⟩ := event_prices (S := (cubePar n U).S) (M := (cubePar n U).M) (Q := Q) (lam := lgY (cubePar n U).Y) (τ := unitCost (cubePar n U)) (Nat.succ_pos _) (by omega)
  generalize (Q + 1) ^ 2 * (Nat.log 2 (cubePar n U).M + 1) * lgY (cubePar n U).Y ^ 2 * (lgY (cubePar n U).Y + 2 * unitCost (cubePar n U)) = G0 at *
  have g0 : (0 : ℝ) ≤ G0 := Nat.cast_nonneg _
  have g1 : (G0 : ℝ) ≤ 20000000000 * (|K| + 2) ^ 2 * (Real.log (n + U) ^ 6 * ((unitCost (cubePar n U) : ℝ) + 1)) := by
    refine le_of_mul_le_mul_right ?_ x0
    have q1 : (G0 : ℝ) * (n : ℝ) ^ (1/3 : ℝ) ≤ 24430 * (G0 * (((0 : ℕ) : ℝ) + 6 * (cubePar n U).S + (cubePar n U).n')) := by
      have q2 : (0 : ℝ) ≤ (cubePar n U).n' := Nat.cast_nonneg _
      have q3 : (G0 : ℝ) * (n : ℝ) ^ (1/3 : ℝ) ≤ G0 * (((0 : ℕ) : ℝ) + 6 * (cubePar n U).S + (cubePar n U).n') := mul_le_mul_of_nonneg_left (by push_cast; linarith) g0
      have q4 : 0 ≤ (G0 : ℝ) * (((0 : ℕ) : ℝ) + 6 * (cubePar n U).S + (cubePar n U).n') := by positivity
      exact q3.trans (le_mul_of_one_le_left q4 (by norm_num))
    have q5 : 20000000000 * (|K| + 2) ^ 2 * (Real.log (n + U) ^ 6 * (((unitCost (cubePar n U) : ℝ) + 1) * ((n : ℝ) ^ (1/3 : ℝ) + ((0 : ℕ) : ℝ))) + ((0 : ℕ) : ℝ) / (n : ℝ) ^ (1/3 : ℝ)) =
      20000000000 * (|K| + 2) ^ 2 * (Real.log (n + U) ^ 6 * ((unitCost (cubePar n U) : ℝ) + 1)) * (n : ℝ) ^ (1/3 : ℝ) := by push_cast; ring
    rw [q5] at hG
    have q6 : (0 : ℝ) ≤ 6 * ((0 : ℕ) : ℝ) / (cubePar n U).S := by positivity
    linarith
  -- a build for one unit
  have g2 : ((cubeJobPrice (cubePar n U) Q / ((cubePar n U).M + 1) : ℕ) : ℝ) ≤ buildC K D C * Real.log (n + U) ^ (C + 5) + 4 := by
    refine Nat.cast_div_le.trans ?_
    have m0 : (0 : ℝ) < (((cubePar n U).M + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ m0]
    have m1 : ((n : ℝ) ^ (1/3 : ℝ)) ^ 2 ≤ (((cubePar n U).M + 1 : ℕ) : ℝ) := by
      have : (((cubePar n U).M : ℕ) : ℝ) = ((cubePar n U).S : ℝ) ^ 2 := by unfold Par.M; push_cast; ring
      push_cast; rw [this]
      have := pow_le_pow_left₀ x0.le S1 2; linarith
    have m2 := mul_le_mul_of_nonneg_left m1 (by positivity : 0 ≤ buildC K D C * Real.log (n + U) ^ (C + 5))
    unfold cubeJobPrice rowPriceW
    push_cast at m2 hb ⊢
    have e : (buildC K D C * Real.log (n + U) ^ (C + 5) + 4) * (((cubePar n U).M : ℝ) + 1) = buildC K D C * Real.log (n + U) ^ (C + 5) * (((cubePar n U).M : ℝ) + 1) + 4 * (cubePar n U).M + 4 := by ring
    rw [e]
    have e' : buildC K D C * ((n : ℝ) ^ (1/3 : ℝ)) ^ 2 * Real.log (n + U) ^ (C + 5) = buildC K D C * Real.log (n + U) ^ (C + 5) * ((n : ℝ) ^ (1/3 : ℝ)) ^ 2 := by ring
    rw [e'] at hb; linarith
  have g3 : locPrice Q (cubePar n U).S (cubePar n U).M (lgY (cubePar n U).Y) (unitCost (cubePar n U)) (5 * (unitCost (cubePar n U) * (cubePar n U).S)) / (cubePar n U).S ≤
      12210 * (G0 * (5 * unitCost (cubePar n U) + 8)) := Nat.div_le_of_le_mul (by rw [Nat.mul_comm (cubePar n U).S]; exact e2)
  have fin := budget_sum (C := C) L0 hD (by positivity : 0 ≤ 20000000000 * (|K| + 2) ^ 2) hE (Nat.cast_nonneg (unitCost (cubePar n U))) h1 g1
  refine le_trans ?_ fin
  unfold cubeBudget
  generalize cubeJobPrice (cubePar n U) Q / ((cubePar n U).M + 1) = z at *
  generalize locPrice Q (cubePar n U).S (cubePar n U).M (lgY (cubePar n U).Y) (unitCost (cubePar n U)) (5 * (unitCost (cubePar n U) * (cubePar n U).S)) / (cubePar n U).S = y at *
  have r1 : ((extPrice Q (cubePar n U).M (lgY (cubePar n U).Y) (unitCost (cubePar n U)) : ℕ) : ℝ) ≤ 9203 * G0 := by exact_mod_cast e1
  have r2 : (y : ℝ) ≤ 12210 * (G0 * (5 * unitCost (cubePar n U) + 8)) := by exact_mod_cast g3
  push_cast; linarith

end RangeLIS.PaperText.Cube
