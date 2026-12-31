import RangeLIS.PaperText.MParts

set_option linter.style.longLine false

/-! # Theorem 1.1 of paper 1 for any program for the scores, 2: `G = Õ(1)`, and the last sums -/

open Finset

namespace RangeLIS.PaperText.Cube.Whole

open RangeLIS.PaperText RangeLIS.PaperText.Cube Steps Background

variable (P : Parts)

/-- "A build takes `Õ(M)` steps", for the parameters of the text. -/
theorem cube_build_le {n U Q : ℕ} (hn : 2 ≤ n) {K D : ℝ} (hD : 0 ≤ D) {C : ℕ} (hQ : (Q : ℝ) ≤ K * Real.log n) (h1 : (unitCost P (cubePar n U) : ℝ) ≤ D * Real.log (n + U) ^ C)
    (h2 : ((planPrice Q (unitCost P (cubePar n U)) (cubePar n U).M (cubePar n U).Y (unitCost P (cubePar n U)) : ℕ) : ℝ) ≤ D * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n + U) ^ C) :
    ((buildPrice Q (cubePar n U).M (lgY (cubePar n U).Y) (unitCost P (cubePar n U)) (planPrice Q (unitCost P (cubePar n U)) (cubePar n U).M (cubePar n U).Y (unitCost P (cubePar n U))) : ℕ) : ℝ) ≤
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
    (by linarith : 0 ≤ |K| + 2) (Nat.cast_nonneg (unitCost P (cubePar n U))) (Nat.cast_nonneg _) (by positivity) (Nat.cast_nonneg _) h1 h2 m1 hq (logs_le (U := U) hn)
  unfold buildPrice buildC; push_cast at this ⊢; exact this

/-- **`G = Õ(1)`**: the budget of a round is at most a constant times a power of the logarithm. -/
theorem cube_budget_le {n U Q : ℕ} (hn : 2 ≤ n) {K D : ℝ} (hD : 0 ≤ D) {C : ℕ} (hQ : (Q : ℝ) ≤ K * Real.log n) (h1 : (unitCost P (cubePar n U) : ℝ) ≤ D * Real.log (n + U) ^ C)
    (h2 : ((planPrice Q (unitCost P (cubePar n U)) (cubePar n U).M (cubePar n U).Y (unitCost P (cubePar n U)) : ℕ) : ℝ) ≤ D * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n + U) ^ C) :
    (cubeBudget P (cubePar n U) Q : ℝ) ≤ budgetC K D C * Real.log (n + U) ^ (2 * C + 6) := by
  have hb := cube_build_le P (U := U) hn hD hQ h1 h2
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
  have hG := price_le (U := U) hn (Q := Q) (τ := unitCost P (cubePar n U)) (B := 0) (β := 0) hQ
  dsimp only at hG
  obtain ⟨e1, e2⟩ := event_prices (S := (cubePar n U).S) (M := (cubePar n U).M) (Q := Q) (lam := lgY (cubePar n U).Y) (τ := unitCost P (cubePar n U)) (Nat.succ_pos _) (by omega)
  generalize (Q + 1) ^ 2 * (Nat.log 2 (cubePar n U).M + 1) * lgY (cubePar n U).Y ^ 2 * (lgY (cubePar n U).Y + 2 * unitCost P (cubePar n U)) = G0 at *
  have g0 : (0 : ℝ) ≤ G0 := Nat.cast_nonneg _
  have g1 : (G0 : ℝ) ≤ 20000000000 * (|K| + 2) ^ 2 * (Real.log (n + U) ^ 6 * ((unitCost P (cubePar n U) : ℝ) + 1)) := by
    refine le_of_mul_le_mul_right ?_ x0
    have q1 : (G0 : ℝ) * (n : ℝ) ^ (1/3 : ℝ) ≤ 24430 * (G0 * (((0 : ℕ) : ℝ) + 6 * (cubePar n U).S + (cubePar n U).n')) := by
      have q2 : (0 : ℝ) ≤ (cubePar n U).n' := Nat.cast_nonneg _
      have q3 : (G0 : ℝ) * (n : ℝ) ^ (1/3 : ℝ) ≤ G0 * (((0 : ℕ) : ℝ) + 6 * (cubePar n U).S + (cubePar n U).n') := mul_le_mul_of_nonneg_left (by push_cast; linarith) g0
      have q4 : 0 ≤ (G0 : ℝ) * (((0 : ℕ) : ℝ) + 6 * (cubePar n U).S + (cubePar n U).n') := by positivity
      exact q3.trans (le_mul_of_one_le_left q4 (by norm_num))
    have q5 : 20000000000 * (|K| + 2) ^ 2 * (Real.log (n + U) ^ 6 * (((unitCost P (cubePar n U) : ℝ) + 1) * ((n : ℝ) ^ (1/3 : ℝ) + ((0 : ℕ) : ℝ))) + ((0 : ℕ) : ℝ) / (n : ℝ) ^ (1/3 : ℝ)) =
      20000000000 * (|K| + 2) ^ 2 * (Real.log (n + U) ^ 6 * ((unitCost P (cubePar n U) : ℝ) + 1)) * (n : ℝ) ^ (1/3 : ℝ) := by push_cast; ring
    rw [q5] at hG
    have q6 : (0 : ℝ) ≤ 6 * ((0 : ℕ) : ℝ) / (cubePar n U).S := by positivity
    linarith
  -- a build for one unit
  have g2 : ((cubeJobPrice P (cubePar n U) Q / ((cubePar n U).M + 1) : ℕ) : ℝ) ≤ buildC K D C * Real.log (n + U) ^ (C + 5) + 4 := by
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
  have g3 : locPrice Q (cubePar n U).S (cubePar n U).M (lgY (cubePar n U).Y) (unitCost P (cubePar n U)) (5 * (unitCost P (cubePar n U) * (cubePar n U).S)) / (cubePar n U).S ≤
      12210 * (G0 * (5 * unitCost P (cubePar n U) + 8)) := Nat.div_le_of_le_mul (by rw [Nat.mul_comm (cubePar n U).S]; exact e2)
  have fin := budget_sum (C := C) L0 hD (by positivity : 0 ≤ 20000000000 * (|K| + 2) ^ 2) hE (Nat.cast_nonneg (unitCost P (cubePar n U))) h1 g1
  refine le_trans ?_ fin
  unfold cubeBudget
  generalize cubeJobPrice P (cubePar n U) Q / ((cubePar n U).M + 1) = z at *
  generalize locPrice Q (cubePar n U).S (cubePar n U).M (lgY (cubePar n U).Y) (unitCost P (cubePar n U)) (5 * (unitCost P (cubePar n U) * (cubePar n U).S)) / (cubePar n U).S = y at *
  have r1 : ((extPrice Q (cubePar n U).M (lgY (cubePar n U).Y) (unitCost P (cubePar n U)) : ℕ) : ℝ) ≤ 9203 * G0 := by exact_mod_cast e1
  have r2 : (y : ℝ) ≤ 12210 * (G0 * (5 * unitCost P (cubePar n U) + 8)) := by exact_mod_cast g3
  push_cast; linarith

variable {n U Q : ℕ} {K D : ℝ} {C : ℕ}

/-- **Every single assignment.** -/
theorem assign_sum (hn : 2 ≤ n) (hD : 0 ≤ D) (hQ : (Q : ℝ) ≤ K * Real.log n) (h1 : (unitCost P (cubePar n U) : ℝ) ≤ D * Real.log (n + U) ^ C)
    (h2 : ((planPrice Q (unitCost P (cubePar n U)) (cubePar n U).M (cubePar n U).Y (unitCost P (cubePar n U)) : ℕ) : ℝ) ≤ D * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n + U) ^ C) {x : ℕ}
    (hx : x ≤ 2 * eventPrice (cubePar n U) (cubeBudget P (cubePar n U) Q) + (unitCost P (cubePar n U) + 1)) :
    (x : ℝ) ≤ cubeC K D C * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ (2 * C + 16) := by
  obtain ⟨hS, S1, S2, x1⟩ := cubePar_S (U := U) hn
  have hb := cube_budget_le P (U := U) hn hD hQ h1 h2
  have m2 := (cubePar_sum (U := U) hn).2.1
  have hg := (cube_budget_ok P (cubePar n U) Q (by omega)).ext
  have b1 : unitCost P (cubePar n U) + 3 ≤ cubeBudget P (cubePar n U) Q := by
    have : 2 * unitCost P (cubePar n U) + 3 ≤ cubeBudget P (cubePar n U) Q := by unfold extPrice at hg; omega
    omega
  have b2 : Nat.log 2 (cubePar n U).M + 1 ≤ cubeBudget P (cubePar n U) Q := by
    have p : Nat.log 2 (cubePar n U).M + 1 ≤ (Q + 1) * (Nat.log 2 (cubePar n U).M + 1) * (lgY (cubePar n U).Y ^ 2 * (lgY (cubePar n U).Y + 2 * unitCost P (cubePar n U))) :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos Q)).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos (Nat.succ_pos _) 2) (Nat.add_pos_left (Nat.succ_pos _) _)))
    unfold extPrice at hg; omega
  have a := hx.trans (eventPrice_le hS b2 b1)
  have a' : (x : ℝ) ≤ 60 * (cubeBudget P (cubePar n U) Q * ((cubePar n U).S + (cubePar n U).n')) := by exact_mod_cast a
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have l2 : 1 / 2 ≤ Real.log (n + U) := by have := Real.log_two_gt_d9; have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ n + U by linarith); linarith
  have L0 : 0 < Real.log (n + U) := by linarith
  have hbC := budgetC_nonneg K hD C
  have c1 : (cubeBudget P (cubePar n U) Q : ℝ) * ((cubePar n U).S + (cubePar n U).n') ≤ budgetC K D C * Real.log (n + U) ^ (2 * C + 6) * (4 * (n : ℝ) ^ (1/3 : ℝ)) :=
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
    (h1 : (unitCost P (cubePar n U) : ℝ) ≤ D * Real.log (n + U) ^ C)
    (h2 : ((planPrice Q (unitCost P (cubePar n U)) (cubePar n U).M (cubePar n U).Y (unitCost P (cubePar n U)) : ℕ) : ℝ) ≤ D * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n + U) ^ C) {d x : ℕ}
    (hd : d ≤ Q * (bits (cubePar n U).M + 3) + 2)
    (hx : x ≤ (cubePar n U).n' * (buildPrice Q (cubePar n U).M (lgY (cubePar n U).Y) (unitCost P (cubePar n U)) (planPrice Q (unitCost P (cubePar n U)) (cubePar n U).M (cubePar n U).Y (unitCost P (cubePar n U))) +
      (cubePar n U).M * (3 * unitCost P (cubePar n U) + 1) + 8) + 9 + ((cubePar n U).n' * (6 * (cubePar n U).M + 9) + 4 * (cubePar n U).n' + 9)) :
    (d : ℝ) + (x : ℕ) ≤ cubeC K D C * n * Real.log (n + U) ^ (2 * C + 16) := by
  have hb := cube_build_le P (U := U) hn hD hQ h1 h2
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
  have up : (unitCost P (cubePar n U) : ℝ) ≤ buildC K D C * Real.log (n + U) ^ (C + 5) := by
    have b1 := mul_le_mul_of_nonneg_left (one 5) (by positivity : 0 ≤ D * Real.log (n + U) ^ C)
    have b2 : 0 ≤ 125577000 * (|K| + 2) * (15 * 2 ^ C + 4 * D) * Real.log (n + U) ^ (C + 5) := by positivity
    have e : buildC K D C * Real.log (n + U) ^ (C + 5) = D * Real.log (n + U) ^ C * (2 ^ 5 * Real.log (n + U) ^ 5) +
      125577000 * (|K| + 2) * (15 * 2 ^ C + 4 * D) * Real.log (n + U) ^ (C + 5) := by unfold buildC; ring
    rw [e]; linarith
  obtain ⟨-, s2⟩ := log_sum (B := 0) L0 x1 hE (Nat.cast_nonneg (unitCost P (cubePar n U))) le_rfl (Nat.cast_nonneg _) (Nat.cast_nonneg (cubePar n U).M) up (by positivity) hb m2 m1
  rw [cube_pow] at s2
  have w : (x : ℝ) ≤ preC K D C * n * Real.log (n + U) ^ (2 * C + 16) := by
    have y1 : (x : ℝ) ≤ ((cubePar n U).n' : ℝ) * ((buildPrice Q (cubePar n U).M (lgY (cubePar n U).Y) (unitCost P (cubePar n U)) (planPrice Q (unitCost P (cubePar n U)) (cubePar n U).M (cubePar n U).Y (unitCost P (cubePar n U))) : ℕ) +
      (cubePar n U).M * (3 * unitCost P (cubePar n U) + 1) + 8) + 9 + (((cubePar n U).n' : ℝ) * (6 * (cubePar n U).M + 9) + 4 * (cubePar n U).n' + 9) := by exact_mod_cast hx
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

end RangeLIS.PaperText.Cube.Whole
