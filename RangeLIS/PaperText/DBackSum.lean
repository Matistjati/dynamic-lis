import RangeLIS.PaperText.DBackBudget

/-! # "Every single assignment: copies in the background", 15: the last sums of Theorem 1.1 of paper 1 -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

/-- The constant of preprocessing without the drawing. -/
noncomputable def preC (K D : ℝ) (C : ℕ) : ℝ := 26 * buildC K D C * 2 ^ (C + 5 + 6) + 33 * 2 ^ (2 * (C + 5) + 6) + 83 * 2 ^ (2 * C + 16)

/-- The constant `K` of the theorem. It depends on the text's `B` only (by the constant `K` of the number `Q`, and `D`, `C` of the prices). -/
noncomputable def cubeC (K D : ℝ) (C : ℕ) : ℝ := (|K| + |preC K D C| + (7 * |K| + 8) * 2 ^ (2 * C + 14)) + 240 * budgetC K D C * 2 ^ 10

theorem budgetC_nonneg (K : ℝ) {D : ℝ} (hD : 0 ≤ D) (C : ℕ) : 0 ≤ budgetC K D C := by unfold budgetC; have := buildC_nonneg K hD C; have := abs_nonneg K; positivity

theorem cubeC_ge (K : ℝ) {D : ℝ} (hD : 0 ≤ D) (C : ℕ) : K ≤ cubeC K D C := by
  unfold cubeC
  have := budgetC_nonneg K hD C; have := abs_nonneg (preC K D C); have := le_abs_self K
  have : 0 ≤ (7 * |K| + 8) * 2 ^ (2 * C + 14) := by have := abs_nonneg K; positivity
  have : 0 ≤ 240 * budgetC K D C * 2 ^ 10 := by positivity
  linarith

/-- "And `Q = O(log n)` is still enough": twice the error for the exponent `B+1`. -/
theorem error_twice {n n' t M Q : ℕ} {B : ℝ} (hn : 2 ≤ n) (h : (n' + 4 * t : ℝ) * (2 * M) ^ 2 * (31 / 32) ^ Q ≤ (n : ℝ) ^ (-(B + 1))) :
    1 - (n : ℝ) ^ (-B) ≤ 1 - (2 * n' + 6 * t : ℝ) * (2 * M) ^ 2 * (31 / 32) ^ Q := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have e : (n : ℝ) ^ (-B) = n * (n : ℝ) ^ (-(B + 1)) := by
    rw [show -B = 1 + -(B + 1) by ring, Real.rpow_add n0, Real.rpow_one]
  have p := Real.rpow_nonneg n0.le (-(B + 1))
  have z : 0 ≤ (2 * M : ℝ) ^ 2 * (31 / 32) ^ Q := by positivity
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have a1 : (2 * n' + 6 * t : ℝ) * ((2 * M) ^ 2 * (31 / 32) ^ Q) ≤ 2 * (n' + 4 * t) * ((2 * M) ^ 2 * (31 / 32) ^ Q) := mul_le_mul_of_nonneg_right (by linarith) z
  have a2 := mul_le_mul_of_nonneg_right hn' p
  rw [e]
  have e1 : (2 * n' + 6 * t : ℝ) * (2 * M) ^ 2 * (31 / 32) ^ Q = (2 * n' + 6 * t : ℝ) * ((2 * M) ^ 2 * (31 / 32) ^ Q) := by ring
  have e2 : 2 * (n' + 4 * t : ℝ) * ((2 * M) ^ 2 * (31 / 32) ^ Q) = 2 * ((n' + 4 * t : ℝ) * (2 * M) ^ 2 * (31 / 32) ^ Q) := by ring
  rw [e1]; rw [e2] at a1; linarith

variable {n U Q : ℕ} {K D : ℝ} {C : ℕ}

/-- **Every single assignment.** -/
theorem assign_sum (hn : 2 ≤ n) (hD : 0 ≤ D) (hQ : (Q : ℝ) ≤ K * Real.log n) (h1 : (unitCost (cubePar n U) : ℝ) ≤ D * Real.log (n + U) ^ C)
    (h2 : ((planPrice Q (unitCost (cubePar n U)) (cubePar n U).M (cubePar n U).Y (unitCost (cubePar n U)) : ℕ) : ℝ) ≤ D * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n + U) ^ C) {x : ℕ}
    (hx : x ≤ 2 * eventPrice (cubePar n U) (cubeBudget (cubePar n U) Q) + (unitCost (cubePar n U) + 1)) :
    (x : ℝ) ≤ cubeC K D C * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ (2 * C + 16) := by
  obtain ⟨hS, S1, S2, x1⟩ := cubePar_S (U := U) hn
  have hb := cube_budget_le (U := U) hn hD hQ h1 h2
  have m2 := (cubePar_sum (U := U) hn).2.1
  have hg := (cube_budget_ok (cubePar n U) Q (by omega)).ext
  have b1 : unitCost (cubePar n U) + 3 ≤ cubeBudget (cubePar n U) Q := by
    have : 2 * unitCost (cubePar n U) + 3 ≤ cubeBudget (cubePar n U) Q := by unfold extPrice at hg; omega
    omega
  have b2 : Nat.log 2 (cubePar n U).M + 1 ≤ cubeBudget (cubePar n U) Q := by
    have p : Nat.log 2 (cubePar n U).M + 1 ≤ (Q + 1) * (Nat.log 2 (cubePar n U).M + 1) * (lgY (cubePar n U).Y ^ 2 * (lgY (cubePar n U).Y + 2 * unitCost (cubePar n U))) :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos Q)).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos (Nat.succ_pos _) 2) (Nat.add_pos_left (Nat.succ_pos _) _)))
    unfold extPrice at hg; omega
  have a := hx.trans (eventPrice_le hS b2 b1)
  have a' : (x : ℝ) ≤ 60 * (cubeBudget (cubePar n U) Q * ((cubePar n U).S + (cubePar n U).n')) := by exact_mod_cast a
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have l2 : 1 / 2 ≤ Real.log (n + U) := by have := Real.log_two_gt_d9; have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ n + U by linarith); linarith
  have L0 : 0 < Real.log (n + U) := by linarith
  have hbC := budgetC_nonneg K hD C
  have c1 : (cubeBudget (cubePar n U) Q : ℝ) * ((cubePar n U).S + (cubePar n U).n') ≤ budgetC K D C * Real.log (n + U) ^ (2 * C + 6) * (4 * (n : ℝ) ^ (1/3 : ℝ)) :=
    mul_le_mul hb (by linarith) (by positivity) (by positivity)
  have one : 1 ≤ 2 ^ 10 * Real.log (n + U) ^ 10 := by rw [← mul_pow]; exact one_le_pow₀ (by linarith)
  have c2 := mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ 240 * budgetC K D C * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ (2 * C + 6))
  have e1 : 240 * budgetC K D C * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ (2 * C + 6) * (2 ^ 10 * Real.log (n + U) ^ 10) =
    240 * budgetC K D C * 2 ^ 10 * ((n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ (2 * C + 16)) := by ring
  rw [e1] at c2
  have c3 : 240 * budgetC K D C * 2 ^ 10 * ((n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ (2 * C + 16)) ≤ cubeC K D C * ((n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ (2 * C + 16)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold cubeC
    have := abs_nonneg K; have := abs_nonneg (preC K D C)
    have : 0 ≤ (7 * |K| + 8) * 2 ^ (2 * C + 14) := by positivity
    linarith
  rw [mul_assoc (cubeC K D C)]
  linarith

/-- **Preprocessing, with the drawing.** -/
theorem pre_sum (hn : 2 ≤ n) (hD : 0 ≤ D) (hQ' : ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2) (hQ : (Q : ℝ) ≤ K * Real.log n)
    (h1 : (unitCost (cubePar n U) : ℝ) ≤ D * Real.log (n + U) ^ C)
    (h2 : ((planPrice Q (unitCost (cubePar n U)) (cubePar n U).M (cubePar n U).Y (unitCost (cubePar n U)) : ℕ) : ℝ) ≤ D * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n + U) ^ C) {d x : ℕ}
    (hd : d ≤ Q * (bits (cubePar n U).M + 3) + 2)
    (hx : x ≤ (cubePar n U).n' * (buildPrice Q (cubePar n U).M (lgY (cubePar n U).Y) (unitCost (cubePar n U)) (planPrice Q (unitCost (cubePar n U)) (cubePar n U).M (cubePar n U).Y (unitCost (cubePar n U))) +
      (cubePar n U).M * (3 * unitCost (cubePar n U) + 1) + 8) + 9 + ((cubePar n U).n' * (6 * (cubePar n U).M + 9) + 4 * (cubePar n U).n' + 9)) :
    (d : ℝ) + (x : ℕ) ≤ cubeC K D C * n * Real.log (n + U) ^ (2 * C + 16) := by
  have hb := cube_build_le (U := U) hn hD hQ h1 h2
  obtain ⟨hS, S1, S2, x1⟩ := cubePar_S (U := U) hn
  obtain ⟨m1, m2, -⟩ := cubePar_sum (U := U) hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have l1 : 1 / 2 ≤ Real.log n := by have := Real.log_two_gt_d9; have := Real.log_le_log (by norm_num) hn'; linarith
  have lN : Real.log n ≤ Real.log (n + U) := Real.log_le_log (by linarith) (by linarith)
  have L0 : 1 / 2 ≤ Real.log (n + U) := by linarith
  have e2 : (n : ℝ) ^ (2 / 3 : ℝ) = ((n : ℝ) ^ (1/3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  rw [e2] at m1
  have hE := buildC_nonneg K hD C
  have k0 := abs_nonneg K
  have x0 : (0 : ℝ) ≤ (n : ℝ) ^ (1/3 : ℝ) := by linarith
  have one : ∀ k : ℕ, 1 ≤ 2 ^ k * Real.log (n + U) ^ k := fun k => by rw [← mul_pow]; exact one_le_pow₀ (by linarith)
  have up : (unitCost (cubePar n U) : ℝ) ≤ buildC K D C * Real.log (n + U) ^ (C + 5) := by
    have b1 := mul_le_mul_of_nonneg_left (one 5) (by positivity : 0 ≤ D * Real.log (n + U) ^ C)
    have b2 : 0 ≤ 125577000 * (|K| + 2) * (15 * 2 ^ C + 4 * D) * Real.log (n + U) ^ (C + 5) := by positivity
    have e : buildC K D C * Real.log (n + U) ^ (C + 5) = D * Real.log (n + U) ^ C * (2 ^ 5 * Real.log (n + U) ^ 5) +
      125577000 * (|K| + 2) * (15 * 2 ^ C + 4 * D) * Real.log (n + U) ^ (C + 5) := by unfold buildC; ring
    rw [e]; linarith
  obtain ⟨-, s2⟩ := log_sum (B := 0) L0 x1 hE (Nat.cast_nonneg (unitCost (cubePar n U))) le_rfl (Nat.cast_nonneg _) (Nat.cast_nonneg (cubePar n U).M) up (by positivity) hb m2 m1
  rw [cube_pow] at s2
  have w : (x : ℝ) ≤ preC K D C * n * Real.log (n + U) ^ (2 * C + 16) := by
    have y1 : (x : ℝ) ≤ ((cubePar n U).n' : ℝ) * ((buildPrice Q (cubePar n U).M (lgY (cubePar n U).Y) (unitCost (cubePar n U)) (planPrice Q (unitCost (cubePar n U)) (cubePar n U).M (cubePar n U).Y (unitCost (cubePar n U))) : ℕ) +
      (cubePar n U).M * (3 * unitCost (cubePar n U) + 1) + 8) + 9 + (((cubePar n U).n' : ℝ) * (6 * (cubePar n U).M + 9) + 4 * (cubePar n U).n' + 9) := by exact_mod_cast hx
    have y2 : ((cubePar n U).n' : ℝ) * (6 * (cubePar n U).M + 9) + 4 * (cubePar n U).n' + 9 ≤ 83 * n := by
      have z1 : ((cubePar n U).n' : ℝ) * (6 * (cubePar n U).M + 9) ≤ 2 * (n : ℝ) ^ (1/3 : ℝ) * (6 * (4 * ((n : ℝ) ^ (1/3 : ℝ)) ^ 2) + 9) := mul_le_mul m2 (by linarith) (by positivity) (by positivity)
      have z2 : 2 * (n : ℝ) ^ (1/3 : ℝ) * (6 * (4 * ((n : ℝ) ^ (1/3 : ℝ)) ^ 2) + 9) = 48 * ((n : ℝ) ^ (1/3 : ℝ)) ^ 3 + 18 * (n : ℝ) ^ (1/3 : ℝ) := by ring
      have z3 : (n : ℝ) ^ (1/3 : ℝ) ≤ ((n : ℝ) ^ (1/3 : ℝ)) ^ 3 := le_self_pow₀ x1 (by norm_num)
      rw [z2] at z1; rw [cube_pow] at z1 z3; linarith
    have y3 := mul_le_mul_of_nonneg_left (one (2 * C + 16)) (by positivity : (0 : ℝ) ≤ 83 * n)
    have e : preC K D C * n * Real.log (n + U) ^ (2 * C + 16) = (26 * buildC K D C * 2 ^ (C + 5 + 6) + 33 * 2 ^ (2 * (C + 5) + 6)) * n * Real.log (n + U) ^ (2 * (C + 5) + 6) +
      83 * n * (2 ^ (2 * C + 16) * Real.log (n + U) ^ (2 * C + 16)) := by unfold preC; rw [show 2 * (C + 5) + 6 = 2 * C + 16 by ring]; ring
    rw [e]; linarith
  have hd' : (d : ℝ) ≤ ((Q * bits (cubePar n U).M : ℕ) : ℝ) + 3 * Q + 2 := by
    have e' : Q * (bits (cubePar n U).M + 3) + 2 = Q * bits (cubePar n U).M + 3 * Q + 2 := by ring
    rw [e'] at hd; exact_mod_cast hd
  refine (draw_sum hn' l1 lN hQ' hQ hd' w).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) (by positivity)
  unfold cubeC; have := budgetC_nonneg K hD C
  have : 0 ≤ 240 * budgetC K D C * 2 ^ 10 := by positivity
  linarith

end RangeLIS.PaperText.Cube
