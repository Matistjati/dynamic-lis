import RangeLIS.Machine.FinalParts

/-!
# The numbers of the final theorem

`bits n B` is about `log₂ (n + B)`. The word size is `L = W · bits n B`, where `W = 1000 + 2 a`; the bounds of the theorem have the factor `b = C · bits`, where `C` is chosen after `ε`.

* `room_ok`: for `W ≥ 960 + 2 a` (`a`: the exponent of the number of operations), `2 ^ (L / 2)` is above the product in `Big`.
* `absorb`: a number that is at most `L D n^e` is at most `⌊n^e b⌋`, if `W D ≤ C`. All constants of the programs and of the counted bounds go into `D`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Top

open RangeLIS.Corridor
open Final (bits)

theorem two_le_bits {n B : ℕ} (hn : 1 ≤ n) : 2 ≤ bits n B := by
  have : 1 ≤ Nat.log2 (n + B + 1) := by rw [Nat.log2_eq_log_two]; exact Nat.log_pos (by norm_num) (by omega)
  unfold bits; omega

theorem lt_pow_bits (n B : ℕ) : n + B + 1 < 2 ^ bits n B := by
  unfold bits; rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) _

/-- `Φ` is at most a power of the word. -/
theorem phi_bits (c : ℕ) {n B : ℕ} : Phi c n ≤ 2 ^ (c * (bits n B + 1)) := by
  have h := lt_pow_bits n B
  refine (phi_le c n).trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (lg_le_of_lt ?_)))
  rw [pow_succ]; omega

/-- **Words are long enough.** -/
theorem room_ok (a : ℕ) {C n B s : ℕ} (hC : 960 + 2 * a ≤ C) (hn : 1 ≤ n) (hs : s ≤ n ^ a) :
    2 ^ 20 * ((n + 2) ^ 4 * Phi 153 n ^ 2 * (B + 2) * (s + 2)) ≤ 2 ^ (C * bits n B / 2) := by
  have h := lt_pow_bits n B
  have h2 := two_le_bits (B := B) hn
  have hΦ := phi_bits 153 (n := n) (B := B)
  generalize bits n B = β at *
  have h3 : s + 2 ≤ 2 ^ (a * β + 2) := by
    have : n ^ a ≤ 2 ^ (a * β) := by rw [Nat.mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by omega) a
    have : 1 ≤ 2 ^ (a * β) := Nat.one_le_two_pow
    rw [pow_add]; omega
  calc _ ≤ 2 ^ 20 * ((2 ^ β) ^ 4 * (2 ^ (153 * (β + 1))) ^ 2 * 2 ^ β * 2 ^ (a * β + 2)) := by
        gcongr <;> omega
    _ = 2 ^ (20 + (β * 4 + 153 * (β + 1) * 2 + β + (a * β + 2))) := by simp only [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) ((Nat.le_div_iff_mul_le (by norm_num)).2 (by nlinarith [Nat.mul_le_mul_right β hC]))

/-- **Constants go into `b`.** -/
theorem absorb {n W C β D m : ℕ} {e : ℝ} (hC : W * D ≤ C) (h : (m : ℝ) ≤ (W * β : ℕ) * (D * (n : ℝ) ^ e)) : m ≤ ⌊(n : ℝ) ^ e * (C * β : ℕ)⌋₊ := by
  refine Nat.le_floor (h.trans ?_)
  have h1 : (W : ℝ) * D ≤ C := by exact_mod_cast hC
  have h3 : 0 ≤ (n : ℝ) ^ e := Real.rpow_nonneg (Nat.cast_nonneg _) _
  push_cast
  calc (W : ℝ) * β * (D * (n : ℝ) ^ e) = (n : ℝ) ^ e * (W * D * β) := by ring
    _ ≤ (n : ℝ) ^ e * (C * β) := by gcongr

/-- From `n + 1` to `n`. -/
theorem succ_rpow {n : ℕ} (hn : 1 ≤ n) {e ε : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 + ε) : ((n : ℝ) + 1) ^ e ≤ 2 ^ (1 + ε) * (n : ℝ) ^ e := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc ((n : ℝ) + 1) ^ e ≤ (2 * n) ^ e := Real.rpow_le_rpow (by positivity) (by linarith) h0
    _ = 2 ^ e * (n : ℝ) ^ e := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := by gcongr; norm_num

theorem one_le_rpow {n : ℕ} (hn : 1 ≤ n) {e : ℝ} (h0 : 0 ≤ e) : 1 ≤ (n : ℝ) ^ e := Real.one_le_rpow (by exact_mod_cast hn) h0

end RangeLIS.Machine.Top
