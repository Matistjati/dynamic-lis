import RangeLIS.GapRun

/-!
# `E*.lean`, part 36: the numbers in the proof of `lem:file` (a section of an earlier version of the text)

"Let `s = 2Lg`, and let `h ≥ 1` be the least integer with `2^h Lg > n`." There are `2^h` leaves with `s` slots each, and a node of height `j` has the capacity `C_j = 2^j (s - j)`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

open RangeLIS.PivotAlg (lg)

/-- `h` is the least integer `≥ 1` with `2^h Lg > n` -/
def IsHeight (n h : ℕ) : Prop := IsLeast {h | 1 ≤ h ∧ n < 2 ^ h * lg n} h

example : IsHeight 1 1 ∧ lg 1 = 2 := by unfold IsHeight IsLeast lowerBounds; exact ⟨⟨by decide, fun _ h => h.1⟩, by decide⟩

variable {n h : ℕ}

/-- the height of the tree in the library is this `h` -/
theorem slotH_isHeight (n : ℕ) : IsHeight n (Gap.slotH n) := by
  have l2 := Gap.two_le_lg n
  refine ⟨⟨Nat.le_add_left _ _, ?_⟩, fun k ⟨k1, k2⟩ => ?_⟩
  · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n / lg n)
    have a : n < (n / lg n + 1) * lg n := by
      have := Nat.lt_mul_div_succ n (show 0 < lg n by omega)
      rwa [Nat.mul_comm] at this
    exact a.trans_le (Nat.mul_le_mul_right _ this)
  · have a : n / lg n < 2 ^ k := (Nat.div_lt_iff_lt_mul (by omega)).2 k2
    have := Nat.log_lt_of_lt_pow' (by omega : k ≠ 0) a
    unfold Gap.slotH; omega

/-- "If `h > 1`, then `2^h Lg ≤ 2n`. If `h = 1`, then `X = 4Lg`. As `Lg ≤ 2n`, in both cases `X = 2^{h+1} Lg ≤ 4(n+Lg) ≤ 12n`." -/
theorem file_slots (hn : 1 ≤ n) (H : IsHeight n h) : (1 < h → 2 ^ h * lg n ≤ 2 * n) ∧ (h = 1 → 2 ^ h * (2 * lg n) = 4 * lg n) ∧ lg n ≤ 2 * n ∧ 2 ^ h * (2 * lg n) = 2 ^ (h + 1) * lg n ∧
    2 ^ (h + 1) * lg n ≤ 4 * (n + lg n) ∧ 4 * (n + lg n) ≤ 12 * n := by
  have small : 1 < h → 2 ^ h * lg n ≤ 2 * n := fun h1 => by
    by_contra c
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    have e : 2 ^ (k + 1) * lg n = 2 * (2 ^ k * lg n) := by rw [pow_succ]; ring
    have := H.2 ⟨(by omega : 1 ≤ k), (by omega : n < 2 ^ k * lg n)⟩
    omega
  have lgn : lg n ≤ 2 * n := by
    have := Gap.lg_le n
    rcases Nat.lt_or_ge n 2 with c | c
    · obtain rfl : n = 1 := by omega
      decide
    · omega
  have e : 2 ^ (h + 1) * lg n = 2 * (2 ^ h * lg n) := by rw [pow_succ]; ring
  refine ⟨small, fun q => by rw [q]; ring, lgn, by rw [pow_succ]; ring, ?_, by omega⟩
  rcases Nat.lt_or_ge 1 h with c | c
  · have := small c; omega
  · obtain rfl : h = 1 := le_antisymm c H.1.1
    omega

/-- "So a leaf can hold `s` elements, and the root more than `n`, because `h ≤ Lg`." -/
theorem file_root (hn : 1 ≤ n) (H : IsHeight n h) : h ≤ lg n ∧ 2 ^ 0 * (2 * lg n - 0) = 2 * lg n ∧ n < 2 ^ h * (2 * lg n - h) := by
  have hl : h ≤ lg n := by
    refine H.2 ⟨Nat.le_add_left _ _, ?_⟩
    have a := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + 2)
    have b := Nat.le_mul_of_pos_right (2 ^ lg n) (show 0 < lg n from Nat.succ_pos _)
    have a : n + 2 < 2 ^ lg n := a
    omega
  exact ⟨hl, by simp, H.1.2.trans_le (Nat.mul_le_mul_left _ (by omega))⟩

/-- "A node of height `j+1` has at most `C_{j+1} = 2(C_j - 2^j)` elements, so afterwards its children have at most `C_j - 2^j`": also when the number is odd, because the two numbers differ by at most one -/
theorem file_node {s j k k' : ℕ} (hj : j < s) (h1 : k + k' ≤ 2 ^ (j + 1) * (s - (j + 1))) (h2 : k ≤ k' + 1) :
    2 ^ (j + 1) * (s - (j + 1)) = 2 * (2 ^ j * (s - j) - 2 ^ j) ∧ k ≤ 2 ^ j * (s - j) - 2 ^ j := by
  have e : 2 ^ (j + 1) * (s - (j + 1)) = 2 * (2 ^ j * (s - j) - 2 ^ j) := by
    obtain ⟨d, rfl⟩ : ∃ d, s = j + 1 + d := ⟨s - (j + 1), by omega⟩
    rw [show j + 1 + d - (j + 1) = d by omega, show j + 1 + d - j = d + 1 by omega, Nat.mul_succ, Nat.add_sub_cancel, pow_succ]; ring
  exact ⟨e, by omega⟩

end E
end RangeLIS.PaperText
