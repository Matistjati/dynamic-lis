module

public import RangeLIS.LowerRand.Cut

/-!
# From the hypotheses on the structure to the error bound of the chain

A part of a larger file of the development: only what the theorems and tests of this project use, `pr_eq`, `nBlk_le`,
`copies_err`.
-/

@[expose] public section

namespace RangeLIS.Lower.Rand

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer Finset

theorem pr_eq {Ω : Type*} [Fintype Ω] (p : Ω → Prop) [DecidablePred p] :
    pr p = ((univ.filter p).card : ℝ) / Fintype.card Ω := by
  unfold pr; congr

theorem nBlk_le {n k : ℕ} (hk : 1 ≤ k) : nBlk n k ≤ n := by
  unfold nBlk
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp; omega
  · apply Nat.div_le_of_le_mul
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have e : (k' + 1) * (n' + 1) = k' * n' + k' + n' + 1 := by ring
    generalize k' * n' = t at e
    omega

/-- `(35/36)^(copiesHalf n) ≤ 1/(48 n⁴)`. -/
theorem copies_err (n : ℕ) : ((35 : ℝ) / 36) ^ copiesHalf n * (48 * (n : ℝ) ^ 4) ≤ 1 := by
  set L := Nat.log 2 (48 * n ^ 4)
  have hL : 48 * n ^ 4 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hL' : (48 : ℝ) * (n : ℝ) ^ 4 ≤ 2 ^ (L + 1) := by exact_mod_cast hL.le
  have hp : ((35 : ℝ) / 36) ^ copiesHalf n ≤ (1 / 2) ^ (L + 1) := by
    rw [copiesHalf, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) pow36_le _
  have h2 : ((1 : ℝ) / 2) ^ (L + 1) * 2 ^ (L + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have h0 : (0 : ℝ) ≤ 48 * (n : ℝ) ^ 4 := by positivity
  calc ((35 : ℝ) / 36) ^ copiesHalf n * (48 * (n : ℝ) ^ 4)
      ≤ (1 / 2) ^ (L + 1) * 2 ^ (L + 1) :=
        mul_le_mul hp hL' h0 (by positivity)
    _ = 1 := h2

end RangeLIS.Lower.Rand
