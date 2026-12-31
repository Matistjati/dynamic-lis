import RangeLIS.Machine.RcTable

/-!
# How long the RAM program is

At most `27` instructions for each pair of the table, and `3000` for the rest.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap)

theorem word_len (w : Word) : (wordC w).len ≤ 7 := by cases w <;> exact Nat.le_of_ble_eq_true rfl

theorem ref_len (w : Word) : (refC w).len ≤ 5 := by cases w <;> exact Nat.le_of_ble_eq_true rfl

theorem image_len : ∀ l : List (Word × Word), (imageC l).len ≤ 27 * l.length
  | [] => le_rfl
  | (u, v) :: l => by
    have h1 := image_len l
    have h2 := word_len u
    have h3 := word_len v
    have h4 := ref_len u
    have h5 := ref_len v
    simp only [imageC, pairC, Cmd.len, List.length_cons]
    omega

theorem root_len (d₀ d₁ : Reg) (w : Word) : (rootC d₀ d₁ w).len ≤ 9 := by cases w <;> exact Nat.le_of_ble_eq_true rfl

theorem whole_len (T : Heap) (c p : Word) (two : Bool) : (whole (coldC T c p) two).len ≤ 27 * T.size + 3000 := by
  have h1 := image_len T.toList
  have h2 := root_len 0 1 c
  have h3 := root_len 28 29 p
  have h4 : (whole (coldC T c p) two).len + (rootC 0 1 (.num 0)).len + (rootC 28 29 (.num 0)).len = (imageC T.toList).len + (rootC 0 1 c).len + (rootC 28 29 p).len + (whole (coldC #[] (.num 0) (.num 0)) two).len := by
    have e : (imageC (#[] : Heap).toList).len = 0 := rfl
    simp only [whole, main, boot, coldC, isC, Cmd.len, e]; omega
  have h5 : (whole (coldC #[] (.num 0) (.num 0)) two).len ≤ 2900 := by cases two <;> decide +kernel
  rw [Array.length_toList] at h1
  omega

end RangeLIS.Ram.Rc
