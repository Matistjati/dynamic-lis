module

public import RangeLIS.LowerWhole.ThresholdDimensions

/-!
# Scale of the fixed threshold

Use the exact polynomial for the generated arrays when `A = C` and `B = C²`.
The two upper constants are attained for the smallest tile.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Block

variable (b : Block)

theorem scale_powers (e : b.A = b.C) (h : b.B = b.C * b.C) :
    b.C.toNat ^ 5 ≤ b.totalN ∧ b.totalN ≤ 1231 * b.C.toNat ^ 5 ∧
      b.C.toNat ^ 3 ≤ b.level ∧ b.level ≤ 174 * b.C.toNat ^ 3 := by
  have hc := b.cp
  have h₀ : (b.C.toNat : ℤ) = b.C := Int.toNat_of_nonneg (by omega)
  suffices b.C ^ 5 ≤ (b.totalN : ℤ) ∧ (b.totalN : ℤ) ≤ 1231 * b.C ^ 5 ∧
      b.C ^ 3 ≤ (b.level : ℤ) ∧ (b.level : ℤ) ≤ 174 * b.C ^ 3 by
    rw [← h₀] at this
    exact_mod_cast this
  have hp := b.family_sizes e h
  unfold FamilySizes at hp
  dsimp only at hp
  obtain ⟨-, -, hk, ht, hlo, hhi⟩ := hp
  rw [b.initK_len] at ht
  unfold keySize at hk
  have h₁ : b.C ≤ b.C ^ 2 := by simpa using pow_le_pow_right₀ hc (by decide : 1 ≤ 2)
  have h₂ := pow_le_pow_right₀ hc (by decide : 2 ≤ 3)
  have h₃ := pow_le_pow_right₀ hc (by decide : 3 ≤ 4)
  have h₄ := pow_le_pow_right₀ hc (by decide : 4 ≤ 5)
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Explicit constants for `K = Θ(N^(3/5))`, valid even at the smallest tile. -/
theorem threshold_scale (e : b.A = b.C) (h : b.B = b.C * b.C) :
    (b.totalN : ℝ) ^ (3 / 5 : ℝ) ≤ (1231 : ℝ) ^ (3 / 5 : ℝ) * b.level ∧
      (b.level : ℝ) ≤ 174 * (b.totalN : ℝ) ^ (3 / 5 : ℝ) := by
  obtain ⟨lo, hi, kl, kh⟩ := b.scale_powers e h
  have he : ((b.C.toNat : ℝ) ^ 5) ^ (3 / 5 : ℝ) = (b.C.toNat : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast_mul (by positivity), show (5 : ℕ) * (3 / 5 : ℝ) = ↑(3 : ℕ)
      by norm_num, Real.rpow_natCast]
  constructor
  · refine (Real.rpow_le_rpow (by positivity)
      (show (b.totalN : ℝ) ≤ 1231 * (b.C.toNat : ℝ) ^ 5 by exact_mod_cast hi)
      (by norm_num : (0 : ℝ) ≤ 3 / 5)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), he]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast kl) (by positivity)
  · have hh := Real.rpow_le_rpow (by positivity)
      (show (b.C.toNat : ℝ) ^ 5 ≤ b.totalN by exact_mod_cast lo)
      (by norm_num : (0 : ℝ) ≤ 3 / 5)
    rw [he] at hh
    exact (show (b.level : ℝ) ≤ 174 * (b.C.toNat : ℝ) ^ 3 by exact_mod_cast kh).trans
      (mul_le_mul_of_nonneg_left hh (by norm_num))

end Block
end RangeLIS.Lower.Whole
