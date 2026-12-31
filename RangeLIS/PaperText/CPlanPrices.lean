import RangeLIS.PaperText.CPlanPts
import RangeLIS.PaperText.DScores

/-! # The prices of the plan and of the scores, for `S = Θ(n^{1/3})` -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

/-- **The price `τ = Õ(1)`** of one operation of a search tree and of one value of the scores. -/
noncomputable def unitCost (c : Par) : ℕ := max (dictCost c.Y) (scoreCost c.M c.Y)

/-- One number that is at least all logarithms. -/
def logs (c : Par) : ℕ := lgY c.Y + (Nat.log 2 c.M + 1) + 3

theorem logs_ge (c : Par) : DynLIS.CubeOuter.lg (c.M + c.Y) ≤ logs c ∧ DynLIS.CubeOuter.lg c.M ≤ logs c ∧ LL c.Y ≤ logs c ∧ dictCost c.Y ≤ 14 * logs c := by
  have h1 : c.M + 1 ≤ 2 ^ (Nat.log 2 c.M + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 := lgY_ok c.Y
  have h3 : c.M + c.Y + 2 < 2 ^ (Nat.log 2 c.M + 1 + lgY c.Y + 1 + 1) := by
    have := Nat.mul_le_mul h1 h2
    rw [← pow_add] at this
    have e : 2 ^ (Nat.log 2 c.M + 1 + lgY c.Y + 1 + 1) = 4 * 2 ^ (Nat.log 2 c.M + 1 + lgY c.Y) := by rw [pow_succ, pow_succ]; ring
    rw [e]; nlinarith [Nat.zero_le (c.M * c.Y)]
  have h4 : Nat.log 2 (c.M + c.Y + 2) < Nat.log 2 c.M + 1 + lgY c.Y + 1 + 1 := Nat.log_lt_of_lt_pow (by omega) h3
  have h5 : Nat.log 2 (c.M + 2) ≤ Nat.log 2 (c.M + c.Y + 2) := Nat.log_mono_right (by omega)
  have h6 : Nat.log 2 (c.Y + 2) ≤ Nat.log 2 (c.M + c.Y + 2) := Nat.log_mono_right (by omega)
  have h7 : Nat.log 2 (c.Y + 3) < lgY c.Y + 2 := Nat.log_lt_of_lt_pow (by omega) (by rw [pow_add]; omega)
  have e1 : ∀ n, DynLIS.CubeOuter.lg n = Nat.log 2 (n+2) + 1 := fun n => rfl
  have e2 : ∀ n, LL n = Nat.log 2 (n+2) + 1 := fun n => rfl
  unfold logs dictCost; rw [e1, e1, e2]; omega

/-- The price of a plan in one product. -/
theorem planPrice_le {Q u M Y τ g : ℕ} (hg : 1 ≤ g) (h1 : DynLIS.CubeOuter.lg M ≤ g) (h2 : LL Y ≤ g) (h3 : lgY Y ≤ g) (h4 : Nat.log 2 M + 1 ≤ g) (hu : u ≤ τ) :
    planPrice Q u M Y τ ≤ (M + 1) * ((Q + 1) * (g ^ 3 * (1572 + 4 * τ))) := by
  have g2 : g ≤ g ^ 3 := Nat.le_self_pow (by norm_num) g
  have g3 : g ^ 2 ≤ g ^ 3 := Nat.pow_le_pow_right hg (by norm_num)
  have g1 : 1 ≤ g ^ 3 := Nat.one_le_pow _ _ hg
  have w : winPrice Q u M ≤ (Q + 1) * (τ + 45 * g) := Nat.mul_le_mul_left _ (by omega)
  have r : rowPrice Q u M Y (300 * LL Y) ≤ (M + 1) * (g * (300 * g + 1) + 11 + 3 * ((Q + 1) * (τ + 45 * g))) :=
    Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul h3 (show 300 * LL Y + 1 ≤ 300 * g + 1 by omega); omega)
  have p1 : LL Y ^ 2 ≤ g ^ 2 := Nat.pow_le_pow_left h2 2
  have s : planPrice Q u M Y τ ≤ (M + 1) * (300 * g ^ 2 + 12 * g + τ + 810) + g * ((M + 1) * (g * (300 * g + 1) + 11 + 3 * ((Q + 1) * (τ + 45 * g))) + 1) :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul h4 (by omega))
  refine s.trans ?_
  have t1 : τ ≤ g ^ 3 * τ := Nat.le_mul_of_pos_left _ g1
  have t2 : g * τ ≤ g ^ 3 * τ := Nat.mul_le_mul_right _ g2
  have q1 : ∀ x, x ≤ (Q + 1) * x := fun x => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have a1 : 300 * g ^ 2 + 12 * g + τ + 810 ≤ (Q + 1) * (g ^ 3 * (1122 + τ)) := by
    refine le_trans ?_ (q1 _); have : g ^ 3 * (1122 + τ) = 1122 * g ^ 3 + g ^ 3 * τ := by ring
    omega
  have a2 : g * (g * (300 * g + 1) + 11) + g ≤ (Q + 1) * (g ^ 3 * 313) := by
    refine le_trans ?_ (q1 _); have : g * (g * (300 * g + 1) + 11) + g = 300 * g ^ 3 + g ^ 2 + 12 * g := by ring
    omega
  have a3 : g * (3 * ((Q + 1) * (τ + 45 * g))) ≤ (Q + 1) * (g ^ 3 * (135 + 3 * τ)) := by
    have e : g * (3 * ((Q + 1) * (τ + 45 * g))) = (Q + 1) * (3 * (g * τ) + 135 * g ^ 2) := by ring
    rw [e]; refine Nat.mul_le_mul_left _ ?_
    have : g ^ 3 * (135 + 3 * τ) = 135 * g ^ 3 + 3 * (g ^ 3 * τ) := by ring
    omega
  have a4 : g ≤ (M + 1) * g := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  calc _ ≤ (M + 1) * ((300 * g ^ 2 + 12 * g + τ + 810) + (g * (g * (300 * g + 1) + 11) + g) + g * (3 * ((Q + 1) * (τ + 45 * g)))) := by
          have e : (M + 1) * ((300 * g ^ 2 + 12 * g + τ + 810) + (g * (g * (300 * g + 1) + 11) + g) + g * (3 * ((Q + 1) * (τ + 45 * g)))) =
            (M + 1) * (300 * g ^ 2 + 12 * g + τ + 810) + g * ((M + 1) * (g * (300 * g + 1) + 11 + 3 * ((Q + 1) * (τ + 45 * g)))) + (M + 1) * g := by ring
          rw [e, Nat.mul_add g, Nat.mul_one]; omega
    _ ≤ (M + 1) * ((Q + 1) * (g ^ 3 * (1122 + τ)) + (Q + 1) * (g ^ 3 * 313) + (Q + 1) * (g ^ 3 * (135 + 3 * τ))) := Nat.mul_le_mul_left _ (by omega)
    _ = (M + 1) * ((Q + 1) * (g ^ 3 * (1570 + 4 * τ))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))

/-- "`Õ(S + (r+1)(1+D/S)) = Õ(S)`", because `r D ≤ M = S²` and `2S ≤ D ≤ M`. -/
theorem plan_layer_price {S D r : ℕ} (hS : 1 ≤ S) (h1 : 2 * S ≤ D) (h2 : r * D ≤ S ^ 2) (h3 : D ≤ S ^ 2) : S + (r + 1) * (1 + D / S) ≤ 5 * S := by
  have e1 : r * (D / S) ≤ S := by
    calc r * (D / S) ≤ r * D / S := Nat.mul_div_le_mul_div_assoc _ _ _
      _ ≤ S ^ 2 / S := Nat.div_le_div_right h2
      _ = S := by rw [pow_two]; exact Nat.mul_div_cancel _ hS
  have e2 : D / S ≤ S := (Nat.div_le_div_right h3).trans (by rw [pow_two]; exact (Nat.mul_div_cancel _ hS).le)
  have e3 : 1 ≤ D / S := (Nat.one_le_div_iff hS).2 (by omega)
  have e4 : r ≤ r * (D / S) := Nat.le_mul_of_pos_right _ e3
  have : (r + 1) * (1 + D / S) = r + 1 + r * (D / S) + D / S := by ring
  omega

/-- The real numbers in `cube_prices`: `L` is the logarithm, `x = n^{1/3}`, `t` the price `τ`, `g` a bound for all logarithms. -/
theorem price_sum {L x t g k q K S M : ℝ} {e : ℕ} (hL : 1 / 2 ≤ L) (hx : 1 ≤ x) (hk : 0 ≤ k) (hK : 0 ≤ K) (t0 : 0 ≤ t) (g0 : 0 ≤ g) (q0 : 0 ≤ q) (S0 : 0 ≤ S) (M0 : 0 ≤ M)
    (hg : g ≤ 21 * L) (ht : t ≤ (14 + k) * g ^ (e + 1)) (hS : S ≤ 2 * x) (hM : M ≤ 4 * x ^ 2) (hq : q ≤ K * L) :
    let F := (14 + k) * 21 ^ (e + 1); let D := 160 * F + 46305 * K * (1572 * 2 ^ (e + 1) + 4 * F)
    t ≤ D * L ^ (e + 5) ∧ 5 * (t * S) ≤ D * x * L ^ (e + 5) ∧ (M + 1) * (q * (g ^ 3 * (1572 + 4 * t))) ≤ D * x ^ 2 * L ^ (e + 5) := by
  have Lp : 0 < L := by linarith
  have x0 : 0 < x := by linarith
  have one : ∀ j : ℕ, 1 ≤ 2 ^ j * L ^ j := fun j => by rw [← mul_pow]; exact one_le_pow₀ (by linarith)
  have t1 : t ≤ (14 + k) * 21 ^ (e + 1) * L ^ (e + 1) := by
    refine ht.trans ?_
    have h := pow_le_pow_left₀ g0 hg (e + 1)
    rw [mul_pow] at h
    have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 14 + k)
    rw [← mul_assoc] at this; exact this
  have F0 : 0 ≤ (14 + k) * 21 ^ (e + 1) := by positivity
  intro F D
  change t ≤ F * L ^ (e + 1) at t1
  change 0 ≤ F at F0
  have hD : D = 160 * F + 46305 * K * (1572 * 2 ^ (e + 1) + 4 * F) := rfl
  clear_value D F
  have G0 : 0 ≤ 46305 * K * (1572 * 2 ^ (e + 1) + 4 * F) := by positivity
  have lift : L ^ (e + 1) ≤ 16 * L ^ (e + 5) := by
    have := mul_le_mul_of_nonneg_left (one 4) (by positivity : 0 ≤ L ^ (e + 1))
    have e' : L ^ (e + 1) * (2 ^ 4 * L ^ 4) = 16 * L ^ (e + 5) := by ring
    rw [e', mul_one] at this; exact this
  have P0 : 0 ≤ L ^ (e + 5) := by positivity
  have t2 : t ≤ 16 * F * L ^ (e + 5) := t1.trans (by have := mul_le_mul_of_nonneg_left lift F0; linarith)
  have b4 : 1572 + 4 * t ≤ (1572 * 2 ^ (e + 1) + 4 * F) * L ^ (e + 1) := by have := one (e + 1); linarith
  have G1 : 46305 * K * (1572 * 2 ^ (e + 1) + 4 * F) * L ^ (e + 5) = 5 * (K * L * ((21 * L) ^ 3 * ((1572 * 2 ^ (e + 1) + 4 * F) * L ^ (e + 1)))) := by ring
  generalize 1572 * 2 ^ (e + 1) + 4 * F = H at *
  generalize L ^ (e + 5) = P at *
  refine ⟨?_, ?_, ?_⟩
  · have a : 0 ≤ (144 * F + 46305 * K * H) * P := mul_nonneg (by linarith) P0
    have b : D * P = 16 * F * P + (144 * F + 46305 * K * H) * P := by rw [hD]; ring
    rw [b]; linarith
  · have a : t * S ≤ 16 * F * P * (2 * x) := mul_le_mul t2 hS S0 (by positivity)
    have a' : 0 ≤ 46305 * K * H * x * P := mul_nonneg (mul_nonneg G0 x0.le) P0
    have b : D * x * P = 5 * (16 * F * P * (2 * x)) + 46305 * K * H * x * P := by rw [hD]; ring
    rw [b]; linarith
  · have b1 : M + 1 ≤ 5 * x ^ 2 := by have := one_le_pow₀ (n := 2) hx; linarith
    have b3 : g ^ 3 ≤ (21 * L) ^ 3 := pow_le_pow_left₀ g0 hg 3
    have b5 : (M + 1) * (q * (g ^ 3 * (1572 + 4 * t))) ≤ 5 * x ^ 2 * (K * L * ((21 * L) ^ 3 * (H * L ^ (e + 1)))) :=
      mul_le_mul b1 (mul_le_mul hq (mul_le_mul b3 b4 (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)
    have a' : 0 ≤ 160 * F * x ^ 2 * P := by positivity
    have b6 : D * x ^ 2 * P = 5 * x ^ 2 * (K * L * ((21 * L) ^ 3 * (H * L ^ (e + 1)))) + 160 * F * x ^ 2 * P := by
      have : 5 * x ^ 2 * (K * L * ((21 * L) ^ 3 * (H * L ^ (e + 1)))) = x ^ 2 * (46305 * K * H * P) := by rw [G1]; ring
      rw [this, hD]; ring
    rw [b6]; linarith

/-- The price `τ` against the logarithms. -/
theorem unitCost_le (c : Par) : unitCost c ≤ (14 + score_price.choose.c) * logs c ^ (score_price.choose.e + 1) := by
  obtain ⟨g1, -, -, g4⟩ := logs_ge c
  have gp : 1 ≤ logs c := by unfold logs; omega
  refine max_le (g4.trans ?_) ?_
  · exact Nat.mul_le_mul (by omega) (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  · exact Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left g1 _).trans (Nat.pow_le_pow_right gp (Nat.le_succ _)))

/-- **All prices of the text**: with one exponent `C`, which does not depend on the number `Q` of the random numbers, and with `D` after the constant for `Q`. -/
theorem cube_prices : ∃ C : ℕ, ∀ K0 : ℝ, ∃ D : ℝ, 0 ≤ D ∧ ∀ n U Q : ℕ, 2 ≤ n → (Q : ℝ) ≤ K0 * Real.log n →
    (unitCost (cubePar n U) : ℝ) ≤ D * Real.log (n + U) ^ C ∧
    ((5 * (unitCost (cubePar n U) * (cubePar n U).S) : ℕ) : ℝ) ≤ D * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C ∧
    ((planPrice Q (unitCost (cubePar n U)) (cubePar n U).M (cubePar n U).Y (unitCost (cubePar n U)) : ℕ) : ℝ) ≤ D * (n : ℝ) ^ (2/3 : ℝ) * Real.log (n + U) ^ C := by
  refine ⟨score_price.choose.e + 5, fun K0 => ?_⟩
  have k0 := abs_nonneg K0
  refine ⟨160 * ((14 + (score_price.choose.c : ℝ)) * 21 ^ (score_price.choose.e + 1)) +
    46305 * (|K0| + 2) * (1572 * 2 ^ (score_price.choose.e + 1) + 4 * ((14 + (score_price.choose.c : ℝ)) * 21 ^ (score_price.choose.e + 1))), by positivity, fun n U Q hn hQ => ?_⟩
  obtain ⟨hS, -, S2, x1⟩ := cubePar_S (U := U) hn
  obtain ⟨m1, -, -⟩ := cubePar_sum (U := U) hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have l2 : 1 / 2 ≤ Real.log n := by have := Real.log_two_gt_d9; have := Real.log_le_log (by norm_num) hn'; linarith
  have lN : Real.log n ≤ Real.log (n + U) := Real.log_le_log (by linarith) (by linarith)
  have lg1 := logs_le (U := U) hn
  have e2 : (n : ℝ) ^ (2/3 : ℝ) = ((n : ℝ) ^ (1/3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  rw [e2] at m1 ⊢
  have t0 := unitCost_le (cubePar n U)
  obtain ⟨-, g2, g3, -⟩ := logs_ge (cubePar n U)
  have eg : logs (cubePar n U) = lgY (cubePar n U).Y + (Nat.log 2 (cubePar n U).M + 1) + 3 := rfl
  have p := planPrice_le (Q := Q) (u := unitCost (cubePar n U)) (τ := unitCost (cubePar n U)) (by omega : 1 ≤ logs (cubePar n U)) g2 g3 (by omega) (by omega) le_rfl
  have gL : (logs (cubePar n U) : ℝ) ≤ 21 * Real.log (n + U) := by rw [eg]; push_cast; linarith
  have b2 : (Q : ℝ) + 1 ≤ (|K0| + 2) * Real.log (n + U) := by
    have : K0 * Real.log n ≤ |K0| * Real.log (n + U) := mul_le_mul (le_abs_self K0) lN (by linarith) k0
    linarith
  generalize unitCost (cubePar n U) = t at *
  generalize logs (cubePar n U) = g at *
  generalize score_price.choose.c = k at *
  generalize score_price.choose.e = e at *
  generalize planPrice Q t (cubePar n U).M (cubePar n U).Y t = pp at *
  obtain ⟨r1, r2, r3⟩ := price_sum (e := e) (by linarith : 1 / 2 ≤ Real.log (n + U)) x1 (Nat.cast_nonneg k) (by linarith : 0 ≤ |K0| + 2) (Nat.cast_nonneg t) (Nat.cast_nonneg g)
    (by positivity : 0 ≤ (Q : ℝ) + 1) (Nat.cast_nonneg _) (Nat.cast_nonneg _) gL (by exact_mod_cast t0) S2 m1 b2
  exact ⟨r1, by push_cast; exact r2, le_trans (by exact_mod_cast p) r3⟩

end RangeLIS.PaperText.Cube
