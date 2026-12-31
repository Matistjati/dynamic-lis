module

public import RangeLIS.BelowHalf.ScaleNat

/-!
# Range LIS with both operations below `√n`: the scales as powers of `n`

For `n ≥ 1` and `R = side n`:

* **`side_pow`**: `n ^ (j / 9) ≤ R ^ j ≤ 2 ^ j n ^ (j / 9)`. So `T` is `n ^ (4 / 9)` up to the factor 16 (`T_real`), and an epoch `E T` is `n` up to `2 ^ 9`.
* `lg_pow`: a power of `lg n = ⌊log₂ (n + 2)⌋ + 1` is at most a constant times `n ^ (1 / 36)`, with the constant.
* **`rate`**: `C (lg n) ^ k T ≤ C' n ^ (17 / 36)`, and `17 / 36 = 4 / 9 + 1 / 36 = 1 / 2 - 1 / 36`: from the bounds with logarithms to those.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Scale

open PivotAlg (lg)
open scoped Scale

variable {n : ℕ}

/-- **All powers of the side.** -/
theorem side_pow (hn : 1 ≤ n) (j : ℕ) : (n : ℝ) ^ ((j : ℝ) / 9) ≤ (side n : ℝ) ^ j ∧ (side n : ℝ) ^ j ≤ 2 ^ j * (n : ℝ) ^ ((j : ℝ) / 9) := by
  obtain ⟨-, h1, h2⟩ := side_spec hn
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have r0 : (0 : ℝ) ≤ side n := Nat.cast_nonneg _
  have h1' : (n : ℝ) ≤ N⟮(side n : ℝ)⟯ := by exact_mod_cast h1
  have h2' : N⟮(side n : ℝ)⟯ ≤ 2 ^ eN * (n : ℝ) := by exact_mod_cast h2
  have root : ∀ x : ℝ, 0 ≤ x → (N⟮x⟯) ^ ((j : ℝ) / 9) = x ^ j := fun x hx => by
    rw [← Real.rpow_natCast x eN, ← Real.rpow_mul hx, ← Real.rpow_natCast x j]
    congr 1; push_cast; ring
  have p : (0 : ℝ) ≤ (j : ℝ) / 9 := by positivity
  refine ⟨(Real.rpow_le_rpow n0 h1' p).trans_eq (root _ r0), ?_⟩
  rw [← root _ r0, ← root 2 (by norm_num), ← Real.mul_rpow (by positivity) n0]
  exact Real.rpow_le_rpow (by positivity) h2' p

/-- **The price of an operation.** -/
theorem T_real (hn : 1 ≤ n) : (n : ℝ) ^ (4 / 9 : ℝ) ≤ (T⟮side n⟯ : ℕ) ∧ ((T⟮side n⟯ : ℕ) : ℝ) ≤ 16 * (n : ℝ) ^ (4 / 9 : ℝ) := by
  have h := side_pow hn eT
  push_cast at h ⊢
  exact ⟨h.1, h.2.trans_eq (by norm_num)⟩

/-! ### Logarithms -/

theorem lg_real (hn : 1 ≤ n) : (lg n : ℝ) ≤ 4 + 2 * Real.log n := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have l2 := Real.log_two_gt_d9
  have h : ((2 : ℕ) : ℝ) ^ Nat.log 2 (n + 2) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  push_cast at h
  have h3 : (n : ℝ) + 2 ≤ 2 ^ 2 * n := by linarith
  have h4 := Real.log_le_log (by positivity) (h.trans h3)
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h4
  have ln0 : 0 ≤ Real.log n := Real.log_nonneg n1
  unfold lg
  push_cast at h4 ⊢
  nlinarith

/-- **A power of the logarithm is below any small power of `n`**, with a constant. -/
theorem lg_pow (hn : 1 ≤ n) (k q : ℕ) (hq : 0 < q) : (lg n : ℝ) ^ k ≤ (4 + 2 * (q * k) : ℝ) ^ k * (n : ℝ) ^ (1 / q : ℝ) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using Real.one_le_rpow n1 (by positivity : (0 : ℝ) ≤ 1 / q)
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq
  set ε : ℝ := 1 / (q * k) with hε
  have e0 : 0 < ε := by positivity
  have h1 := Real.log_le_rpow_div (Nat.cast_nonneg n) e0
  have h2 : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow n1 e0.le
  have h3 : (lg n : ℝ) ≤ (4 + 2 * (q * k)) * (n : ℝ) ^ ε := by
    have e : (n : ℝ) ^ ε / ε = q * k * (n : ℝ) ^ ε := by rw [hε]; field_simp
    rw [e] at h1
    have := lg_real hn
    nlinarith
  calc _ ≤ ((4 + 2 * (q * k)) * (n : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 k
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ε) k, ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 2
      rw [hε]; field_simp

/-- **From logarithms to one power**: `n ^ (17 / 36)` for every fixed power of the logarithm. -/
theorem rate (hn : 1 ≤ n) (C k : ℕ) : (C * lg n ^ k * T⟮side n⟯ : ℝ) ≤ 16 * C * (4 + 72 * k) ^ k * (n : ℝ) ^ (17 / 36 : ℝ) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := lg_pow hn k 36 (by norm_num)
  have h2 := (T_real hn).2
  push_cast at h2
  have e : (n : ℝ) ^ (17 / 36 : ℝ) = (n : ℝ) ^ (1 / 36 : ℝ) * (n : ℝ) ^ (4 / 9 : ℝ) := by rw [← Real.rpow_add n0]; norm_num
  have e' : (4 + 2 * ((36 : ℕ) * k) : ℝ) = 4 + 72 * k := by push_cast; ring
  rw [e'] at h1
  rw [e]
  calc (C * lg n ^ k * T⟮side n⟯ : ℝ) = C * (lg n ^ k * T⟮side n⟯) := by ring
    _ ≤ C * ((4 + 72 * k) ^ k * (n : ℝ) ^ (1 / ((36 : ℕ) : ℝ)) * (16 * (n : ℝ) ^ (4 / 9 : ℝ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring

end RangeLIS.BelowHalf.Scale
