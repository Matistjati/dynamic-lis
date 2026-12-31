import RangeLIS.PaperText.CTimeRun

/-! # Time, 31: the sum of `thm:cube-amortised` for the algorithm of the text, with steps -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

/-- All prices of one event together, in natural numbers. -/
theorem evPrice_le {c : Par} {Q lam τ B : ℕ} (hS : 2 ≤ c.S) (hl : 1 ≤ lam) :
    evPrice c Q lam τ B ≤ 12210 * (((Q + 1) ^ 2 * (Nat.log 2 c.M + 1) * lam ^ 2 * (lam + 2 * τ)) * (B + 6 * c.S + c.n')) ∧
    τ + 1 ≤ (Q + 1) ^ 2 * (Nat.log 2 c.M + 1) * lam ^ 2 * (lam + 2 * τ) := by
  unfold evPrice locPrice extPrice
  have hL : 1 ≤ Nat.log 2 c.M + 1 := by omega
  generalize Nat.log 2 c.M + 1 = L at *
  generalize c.n' = n' at *
  generalize c.S = S at *
  have g0 : (Q + 1) * L * (lam ^ 2 * (lam + 2 * τ)) * (B + (4 * S * Q + S + 2) + S + S + 2) ≤ (Q + 1) * L * (lam ^ 2 * (lam + 2 * τ)) * ((Q + 1) * (B + 6 * S)) := by
    refine Nat.mul_le_mul_left _ ?_
    have : (Q + 1) * (B + 6 * S) = Q * B + 6 * (S * Q) + B + 6 * S := by ring
    have e : 4 * S * Q = 4 * (S * Q) := by ring
    rw [this, e]; omega
  have g1 : (Q + 1) * L * (lam ^ 2 * (lam + 2 * τ)) * ((Q + 1) * (B + 6 * S)) = ((Q + 1) ^ 2 * L * lam ^ 2 * (lam + 2 * τ)) * (B + 6 * S) := by ring
  have g2 : (Q + 1) * L * (lam ^ 2 * (lam + 2 * τ)) ≤ (Q + 1) ^ 2 * L * lam ^ 2 * (lam + 2 * τ) := by
    have : (Q + 1) ^ 2 * L * lam ^ 2 * (lam + 2 * τ) = (Q + 1) * ((Q + 1) * L * (lam ^ 2 * (lam + 2 * τ))) := by ring
    rw [this]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have g3 : lam + 2 * τ ≤ (Q + 1) ^ 2 * L * lam ^ 2 * (lam + 2 * τ) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos _) 2) hL) (pow_pos hl 2))
  rw [g1] at g0
  generalize (Q + 1) ^ 2 * L * lam ^ 2 * (lam + 2 * τ) = G at *
  generalize (Q + 1) * L * (lam ^ 2 * (lam + 2 * τ)) = a at *
  have g4 : n' * (9200 * a + 2 * τ + 3) ≤ n' * (9203 * G) := Nat.mul_le_mul_left _ (by omega)
  have g5 : n' * (9203 * G) = 9203 * (G * n') := by ring
  have g6 : G * (B + 6 * S + n') = G * (B + 6 * S) + G * n' := by ring
  have g7 : G * 1 ≤ G * (B + 6 * S) := Nat.mul_le_mul_left _ (by omega)
  rw [g5] at g4; rw [g6]
  exact ⟨by omega, by omega⟩

/-- The whole sum in real numbers: `e ≤ 2i` events, `b` builds with `b ⌊S/2⌋ ≤ e`. -/
theorem steps_le {c : Par} {Q lam τ B β i e b x : ℕ} (hS : 2 ≤ c.S) (hl : 1 ≤ lam) (he : e ≤ 2 * i) (hb : b * (c.S / 2) ≤ e)
    (hx : x ≤ e * evPrice c Q lam τ B + b * (β + 1) + i * (τ + 1)) :
    (x : ℝ) ≤ i * (24430 * ((((Q + 1) ^ 2 * (Nat.log 2 c.M + 1) * lam ^ 2 * (lam + 2 * τ) : ℕ) : ℝ) * (B + 6 * c.S + c.n')) + 6 * β / c.S) := by
  obtain ⟨h1, h2⟩ := evPrice_le (Q := Q) (τ := τ) (B := B) hS hl
  generalize (Q + 1) ^ 2 * (Nat.log 2 c.M + 1) * lam ^ 2 * (lam + 2 * τ) = G at *
  have s0 : (0 : ℝ) < c.S := by exact_mod_cast (by omega : 0 < c.S)
  have s2 : (2 : ℝ) ≤ c.S := by exact_mod_cast hS
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have b1 : b * c.S ≤ 6 * i := by
    calc b * c.S ≤ b * (3 * (c.S / 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * (b * (c.S / 2)) := by ring
      _ ≤ 6 * i := by omega
  have b2 : (b : ℝ) ≤ 6 * i / c.S := by rw [le_div_iff₀ s0]; exact_mod_cast b1
  have g1 : (1 : ℝ) ≤ G := by exact_mod_cast (by omega : 1 ≤ G)
  have g2 : ((τ : ℝ) + 1) ≤ G := by exact_mod_cast h2
  have p1 : (evPrice c Q lam τ B : ℝ) ≤ 12210 * (G * (B + 6 * c.S + c.n')) := by exact_mod_cast h1
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ c.n' := Nat.cast_nonneg _
  have β0 : (0 : ℝ) ≤ β := Nat.cast_nonneg _
  have p2 : (x : ℝ) ≤ e * evPrice c Q lam τ B + b * (β + 1) + i * (τ + 1) := by exact_mod_cast hx
  have p3 : (e : ℝ) * evPrice c Q lam τ B ≤ (2 * i) * (12210 * (G * (B + 6 * c.S + c.n'))) :=
    mul_le_mul (by exact_mod_cast he) p1 (Nat.cast_nonneg _) (by positivity)
  have p4 : (b : ℝ) * (β + 1) ≤ 6 * i / c.S * (β + 1) := mul_le_mul_of_nonneg_right b2 (by positivity)
  have p5 : 6 * (i : ℝ) / c.S * (β + 1) = i * (6 * β / c.S) + i * (6 / c.S) := by ring
  have p6 : (6 : ℝ) / c.S ≤ 3 := by rw [div_le_iff₀ s0]; linarith
  have p7 : (i : ℝ) * (6 / c.S) ≤ i * 3 := mul_le_mul_of_nonneg_left p6 i0
  have p8 : (i : ℝ) * (τ + 1) ≤ i * G := mul_le_mul_of_nonneg_left g2 i0
  have p9 : (G : ℝ) * 12 ≤ G * (B + 6 * c.S + c.n') := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have p10 : (i : ℝ) * (3 + G) ≤ i * (10 * (G * (B + 6 * c.S + c.n'))) := mul_le_mul_of_nonneg_left (by linarith) i0
  have e1 : (i : ℝ) * (24430 * (G * (B + 6 * c.S + c.n')) + 6 * β / c.S) =
    (2 * i) * (12210 * (G * (B + 6 * c.S + c.n'))) + i * (10 * (G * (B + 6 * c.S + c.n'))) + i * (6 * β / c.S) := by ring
  rw [e1]; linarith

/-- The parameters of the text: the bound in `n`, `U` and the prices. -/
theorem price_le {n U : ℕ} (hn : 2 ≤ n) {Q τ B β : ℕ} {K : ℝ} (hQ : (Q : ℝ) ≤ K * Real.log n) : let c := cubePar n U; let lam := lgY c.Y; let LN := Real.log (n + U); let x := (n : ℝ) ^ (1/3 : ℝ)
    24430 * ((((Q + 1) ^ 2 * (Nat.log 2 c.M + 1) * lam ^ 2 * (lam + 2 * τ) : ℕ) : ℝ) * (B + 6 * c.S + c.n')) + 6 * β / c.S ≤
      20000000000 * (|K| + 2) ^ 2 * (LN ^ 6 * ((τ + 1) * (x + B)) + β / x) := by
  intro c lam LN x
  obtain ⟨hS, S1, S2, x1⟩ := cubePar_S (U := U) hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have l0 : 0.69 ≤ Real.log n := by have := Real.log_two_gt_d9; have := Real.log_le_log (by norm_num) hn'; linarith
  have lN : Real.log n ≤ LN := Real.log_le_log (by linarith) (by linarith)
  have k0 := abs_nonneg K
  have a1 : (Q : ℝ) + 1 ≤ (|K| + 2) * LN := by
    have : K * Real.log n ≤ |K| * LN := mul_le_mul (le_abs_self K) lN (by linarith) k0
    linarith
  have a2 : (c.n' : ℝ) ≤ 2 * x := (cubePar_sum (U := U) hn).2.1
  have a3 : (lam : ℝ) + (Nat.log 2 c.M + 1) ≤ 15 * LN := logs_le (U := U) hn
  have t0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have β0 : (0 : ℝ) ≤ β := Nat.cast_nonneg _
  have m0 : (0 : ℝ) ≤ (Nat.log 2 c.M : ℕ) := Nat.cast_nonneg _
  have lm0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  have LN0 : 0 < LN := by linarith
  have s0 : (0 : ℝ) < c.S := by linarith
  have g1 : ((((Q + 1) ^ 2 * (Nat.log 2 c.M + 1) * lam ^ 2 * (lam + 2 * τ) : ℕ)) : ℝ) ≤ ((|K| + 2) * LN) ^ 2 * (15 * LN) * (15 * LN) ^ 2 * (15 * LN * (τ + 1)) := by
    push_cast
    have q1 : ((Q : ℝ) + 1) ^ 2 ≤ ((|K| + 2) * LN) ^ 2 := pow_le_pow_left₀ (by positivity) a1 2
    have q2 : (lam : ℝ) ^ 2 ≤ (15 * LN) ^ 2 := pow_le_pow_left₀ lm0 (by linarith) 2
    have q3 : (lam : ℝ) + 2 * τ ≤ 15 * LN * (τ + 1) := by
      have : 2 * (τ : ℝ) ≤ 15 * LN * τ := mul_le_mul_of_nonneg_right (by linarith) t0
      linarith
    exact mul_le_mul (mul_le_mul (mul_le_mul q1 (by linarith) (by positivity) (by positivity)) q2 (by positivity) (by positivity)) q3 (by positivity) (by positivity)
  have g2 : (B : ℝ) + 6 * c.S + c.n' ≤ 14 * (x + B) := by
    have : (c.S : ℝ) ≤ 2 * x := S2
    linarith
  have g3 : 6 * (β : ℝ) / c.S ≤ 6 * (β / x) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left β0 (by linarith) S1) (by norm_num)
  have g4 := mul_le_mul g1 g2 (by positivity) (by positivity)
  have e : ((|K| + 2) * LN) ^ 2 * (15 * LN) * (15 * LN) ^ 2 * (15 * LN * (τ + 1)) * (14 * (x + B)) = 708750 * (|K| + 2) ^ 2 * (LN ^ 6 * ((τ + 1) * (x + B))) := by ring
  rw [e] at g4
  have k2 : (4 : ℝ) ≤ (|K| + 2) ^ 2 := by nlinarith
  have k3 : 4 * (β / x) ≤ (|K| + 2) ^ 2 * (β / x) := mul_le_mul_of_nonneg_right k2 (by positivity)
  have k4 : 0 ≤ (|K| + 2) ^ 2 * (LN ^ 6 * ((τ + 1) * (x + B))) := by positivity
  have k5 : 0 ≤ (|K| + 2) ^ 2 * (β / x) := by positivity
  have e2 : 20000000000 * (|K| + 2) ^ 2 * (LN ^ 6 * ((τ + 1) * (x + B)) + β / x) =
    20000000000 * ((|K| + 2) ^ 2 * (LN ^ 6 * ((τ + 1) * (x + B)))) + 20000000000 * ((|K| + 2) ^ 2 * (β / x)) := by ring
  have e3 : 708750 * (|K| + 2) ^ 2 * (LN ^ 6 * ((τ + 1) * (x + B))) = 708750 * ((|K| + 2) ^ 2 * (LN ^ 6 * ((τ + 1) * (x + B)))) := by ring
  rw [e2]; rw [e3] at g4; linarith

end RangeLIS.PaperText.Cube
