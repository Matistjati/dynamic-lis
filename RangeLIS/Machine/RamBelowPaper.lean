import RangeLIS.Machine.RamBelowJoin

/-!
# The third theorem on the word RAM, in the form of the paper

`Ram.BelowHalfLIS` has `bits = ⌊log₂ (n + B + 1)⌋ + 1` in all bounds, where `B` is a bound for the values. The paper has `log n` only. Here (`Ram.paper_form`): for values up to `n ^ β` this is the same, and the numbers of operations
`n ^ β` and the error `n ^ (-β)` of the paper follow too. So for each `β` there is one program with

* words of `O(log n)` bits, and `O(log² n)` random bits;
* `n · polylog n` cells and as many instructions for preprocessing, on every string of random bits;
* `n ^ (4 / 9) · polylog n` instructions for each query, and for an assignment on average in every prefix, on every string of random bits, for any number of operations;
* with probability at least `1 - n ^ (-β)` all answers to the first `n ^ β` operations are right.

A theorem about `Ram.BelowHalfLIS` alone, nothing here looks at the program.

What it does NOT say: anything about values larger than every power of `n`. For them `Ram.BelowHalfLIS` has `log (n + B)` where the paper has `log n`.
-/

set_option autoImplicit false

namespace RangeLIS.Ram

open RangeLIS.Final

/-- For values up to `n ^ β`, `bits` is at most `β + 2` times the number of bits of `n`. -/
theorem bits_poly {n β : ℕ} (hn : 2 ≤ n) : bits n (n ^ β) ≤ (β + 2) * (Nat.log2 n + 1) := by
  unfold bits
  have l2 : 2 ≤ Nat.log2 n + 1 := by have := (Nat.le_log2 (by omega : n ≠ 0)).2 (by simpa using hn : 2 ^ 1 ≤ n); omega
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log2 n + 1 := ⟨_, rfl⟩
  have h1 : n < 2 ^ L := hL ▸ Nat.lt_log2_self
  rw [← hL] at l2 ⊢
  have h2 : n ^ β ≤ 2 ^ (L * β) := by rw [pow_mul]; exact Nat.pow_le_pow_left h1.le _
  have h3 : n + n ^ β + 1 < 2 ^ (L * (β + 1) + 1) := by
    have a1 : 2 ^ L ≤ 2 ^ (L * (β + 1)) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))
    have a2 : 2 ^ (L * β) ≤ 2 ^ (L * (β + 1)) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
    rcases Nat.eq_zero_or_pos β with rfl | hβ
    · simp only [pow_zero, Nat.zero_add, Nat.mul_one] at *; rw [pow_succ]; omega
    · have a3 : 2 ^ (L * β) < 2 ^ (L * (β + 1)) := Nat.pow_lt_pow_right (by norm_num) (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
      rw [pow_succ]; omega
  have h4 := (Nat.log2_lt (by omega : n + n ^ β + 1 ≠ 0)).2 h3
  calc _ ≤ L * (β + 1) + 1 := by omega
    _ ≤ L * (β + 1) + L := by omega
    _ = _ := by ring

/-- **The third theorem in the form of the paper.** `β` is the `B` of the paper: `n ^ β` operations, error `n ^ (-β)`, values up to `n ^ β`; all bounds with `log n` only. `w`: the bits of a word; `r`: the random bits; `N`: the cells, and the
instructions of preprocessing; `t`: the instructions of an operation. -/
theorem paper_form (β : ℕ) : ∃ (P : Program) (W C k : ℕ), ∀ (n : ℕ) (A : List ℤ) (policy : List ℤ → Op), A.length = n → 2 ≤ n → (∀ y ∈ A, |y| ≤ (n ^ β : ℕ)) →
    (∀ seen, (policy seen).Ok n (n ^ β) ∧ ∀ x, policy seen ≠ .assign x none) →
    ∃ w r N t : ℕ, w ≤ W * (Nat.log2 n + 1) ∧ r ≤ W * (Nat.log2 n + 1) ^ 2 ∧ N ≤ n * (C * (Nat.log2 n + 1) ^ k) ∧ (t : ℝ) ≤ (n : ℝ) ^ (4 / 9 : ℝ) * (C * (Nat.log2 n + 1 : ℕ) ^ k : ℕ) ∧
      (∀ (ω : Fin r → Bool) (s : ℕ), ∃ es, Play ⟨w, N⟩ P w ((List.ofFn ω).map Bool.toNat) (A.map some) (n ^ β) 0 policy N s es ∧ Amortised t es) ∧
      (1 - 1 / (n : ℝ) ^ β) * 2 ^ r ≤ Nat.card {ω : Fin r → Bool // ∀ s ≤ n ^ β, ∃ es, Play ⟨w, N⟩ P w ((List.ofFn ω).map Bool.toNat) (A.map some) (n ^ β) 0 policy N s es ∧ Amortised t es ∧
        Correct answer (A.map some) es} := by
  obtain ⟨P, W, C, k, h⟩ := belowHalfLIS β β
  refine ⟨P, W * (β + 2) + 512 * (2 * β + β + 12) * (β + 2) ^ 2, C * (β + 2) ^ k, k, fun n A policy hA hn hB ok => ?_⟩
  obtain ⟨h1, h2⟩ := h n (n ^ β) A policy hA (by omega) (by exact_mod_cast hB) ok
  have hb := bits_poly (β := β) hn
  have hbk : C * bits n (n ^ β) ^ k ≤ C * (β + 2) ^ k * (Nat.log2 n + 1) ^ k := by
    rw [Nat.mul_assoc, ← mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
  refine ⟨_, _, _, _, ?_, ?_, Nat.mul_le_mul_left _ hbk, ?_, h1, le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h2⟩
  · calc W * bits n (n ^ β) ≤ W * ((β + 2) * (Nat.log2 n + 1)) := Nat.mul_le_mul_left _ hb
      _ = W * (β + 2) * (Nat.log2 n + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · calc 512 * (2 * β + β + 12) * bits n (n ^ β) ^ 2 ≤ 512 * (2 * β + β + 12) * ((β + 2) * (Nat.log2 n + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
      _ = 512 * (2 * β + β + 12) * (β + 2) ^ 2 * (Nat.log2 n + 1) ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · refine (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hbk) (by positivity))
  · have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have : (n : ℝ) ^ β ≤ (64 * ((n : ℝ) + 2)) ^ (β + 1) := (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
    have := one_div_le_one_div_of_le (by positivity) this
    linarith

end RangeLIS.Ram
