module

public import RangeLIS.Corridor.Rate

/-!
# `Phi c n` is `n^{o(1)}`: `PhiStmt` of `Corridor/Contracts.lean`

`lg (lg n) ≤ θ lg n + C` for every `θ > 0` (`lg_lg_small`), so `√(lg n · lg (lg n)) ≤ δ lg n + C` for every `δ > 0` (`rt_small`), and
`2 ^ (δ lg n) ≤ (4 (n + 1)) ^ δ`.
-/

@[expose] public section

namespace RangeLIS.Corridor

/-- `lg m` is below every line in `m`. -/
theorem lg_small {θ : ℝ} (hθ : 0 < θ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, (lg m : ℝ) ≤ θ * m + C := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 < θ * Real.log 2 := mul_pos hθ h2
  refine ⟨max 0 (2 * θ + 1 + (-1 - Real.log (θ * Real.log 2)) / Real.log 2), le_max_left _ _, fun m => ?_⟩
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have h3 : ((Nat.log 2 (m + 2) : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((m : ℝ) + 2) := by
    rw [← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast Nat.pow_log_le_self 2 (x := m + 2) (by omega)
  have h4 := Real.log_le_sub_one_of_pos (mul_pos ht hm)
  rw [Real.log_mul ht.ne' hm.ne'] at h4
  have h5 : ((Nat.log 2 (m + 2) : ℕ) : ℝ) ≤ θ * (m + 2) + (-1 - Real.log (θ * Real.log 2)) / Real.log 2 := by
    rw [← mul_le_mul_iff_left₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
    linarith
  have h6 := le_max_right 0 (2 * θ + 1 + (-1 - Real.log (θ * Real.log 2)) / Real.log 2)
  rw [lg, Nat.cast_add, Nat.cast_one]
  linarith

/-- `√(lg n · lg (lg n))` is below every line in `lg n`. -/
theorem rt_small {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (rt n : ℝ) ≤ δ * lg n + C := by
  obtain ⟨C, hC, h⟩ := lg_small (pow_pos hδ 2)
  refine ⟨C / (2 * δ), by positivity, fun n => ?_⟩
  have h1 : (rt n : ℝ) ^ 2 ≤ lg n * lg (lg n) := by exact_mod_cast Nat.sqrt_le' _
  have h2 : (lg n : ℝ) * lg (lg n) ≤ lg n * (δ ^ 2 * lg n + C) := mul_le_mul_of_nonneg_left (h (lg n)) (Nat.cast_nonneg _)
  refine le_of_sq_le_sq ?_ (by positivity)
  have h3 : (δ * lg n + C / (2 * δ)) ^ 2 = lg n * (δ ^ 2 * lg n + C) + (C / (2 * δ)) ^ 2 := by field_simp; ring
  rw [h3]
  have := sq_nonneg (C / (2 * δ))
  linarith

/-- **`Phi` is subpolynomial**, with a positive constant. -/
theorem phi_subpoly (c : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, (Phi c n : ℝ) ≤ K * ((n : ℝ) + 1) ^ ε := by
  have hc : (0 : ℝ) < c + 1 := by positivity
  obtain ⟨C, hC, h⟩ := rt_small (div_pos hε hc)
  refine ⟨(2 : ℝ) ^ (c * C) * 4 ^ ε, ?_, fun n => ?_⟩
  · have h1 : (1 : ℝ) ≤ 2 ^ (c * C) := Real.one_le_rpow (by norm_num) (by positivity)
    have h2 : (1 : ℝ) ≤ 4 ^ ε := Real.one_le_rpow (by norm_num) hε.le
    nlinarith
  · have h1 : (c : ℝ) * rt n ≤ ε * lg n + c * C := by
      have h2 := mul_le_mul_of_nonneg_left (h n) (Nat.cast_nonneg (α := ℝ) c)
      have h3 : (c : ℝ) * (ε / (c + 1) * lg n) ≤ ε * lg n := by
        have : (c : ℝ) * (ε / (c + 1) * lg n) = c / (c + 1) * (ε * lg n) := by ring
        rw [this]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one hc).2 (by linarith))
      linarith
    have h4 : (2 : ℝ) ^ (lg n : ℝ) ≤ 4 * ((n : ℝ) + 1) := by
      rw [Real.rpow_natCast]
      have : 2 ^ lg n ≤ 4 * (n + 1) := (two_pow_lg_le n).trans (by omega)
      exact_mod_cast this
    calc (Phi c n : ℝ) = (2 : ℝ) ^ ((c : ℝ) * rt n) := by
          rw [phi_eq, ← Nat.cast_mul, Real.rpow_natCast]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ (ε * lg n + c * C) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = ((2 : ℝ) ^ (lg n : ℝ)) ^ ε * 2 ^ (c * C) := by
          rw [Real.rpow_add (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm ε]
      _ ≤ (4 * ((n : ℝ) + 1)) ^ ε * 2 ^ (c * C) := by gcongr
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring

/-- The statement of `Corridor/Contracts.lean`. -/
theorem phiStmt : PhiStmt := fun c _ hε => let ⟨K, _, h⟩ := phi_subpoly c hε; ⟨K, h⟩

end RangeLIS.Corridor
