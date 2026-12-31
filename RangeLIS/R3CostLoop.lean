module

public import RangeLIS.Fold
public import RangeLIS.StaticSort
public import RangeLIS.StaticCost

/-!
# The counted structure: the DP loop computes `dpAnswer`

A part of a larger file of the development: only what the theorems and tests of this project use, `msort_pairwise`.
-/

@[expose] public section

namespace RangeLIS.R3C

open RangeLIS

/-! ### Sorting -/

theorem msort_pairwise {α : Type} (le : α → α → Bool)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (total : ∀ a b, (le a b || le b a) = true) (fuel : ℕ) (L : List α) (hf : L.length ≤ fuel) :
    (msort le fuel L).1.Pairwise (fun a b => le a b = true) := by
  induction fuel generalizing L with
  | zero =>
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [msort]
  | succ f ih =>
    unfold msort
    dsimp only
    split_ifs with h1
    · match L, h1 with
      | [], _ => simp
      | [_], _ => simp
    · exact List.pairwise_merge trans total _ _ (ih _ (by simp; omega)) (ih _ (by simp; omega))

end RangeLIS.R3C
