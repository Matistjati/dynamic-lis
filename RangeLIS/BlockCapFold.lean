module

public import RangeLIS.BlockCapDefs
public import RangeLIS.KTreeRun
public import RangeLIS.Steps
public import RangeLIS.StaticSort

/-!
# The counted fold of one piece computes the fold of `KTreeFoldDefs.lean`

A part of a larger file of the development: only what the theorems and tests of this project use, `msort_le_pairwise`.
-/

@[expose] public section

namespace RangeLIS

open Steps

/-! ### Midpoints -/

theorem msort_le_pairwise (fuel : ℕ) (L : List ℕ) (hf : L.length ≤ fuel) :
    (msort (fun x y => decide (x ≤ y)) fuel L).1.Pairwise (· ≤ ·) := by
  suffices h : (msort (fun x y => decide (x ≤ y)) fuel L).1.Pairwise
      (fun x y => decide (x ≤ y) = true) from h.imp (fun h' => by simpa using h')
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
    · apply List.pairwise_merge
      · intro a b c hab hbc
        simp only [decide_eq_true_eq] at hab hbc ⊢; omega
      · intro a b
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      · exact ih _ (by rw [List.length_take]; omega)
      · exact ih _ (by rw [List.length_drop]; omega)

end RangeLIS
