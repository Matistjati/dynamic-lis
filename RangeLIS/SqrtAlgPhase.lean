module

public import RangeLIS.SqrtAlgWave

/-!
# The √N structure, counted: phases

A part of a larger file of the development: only what the theorems and tests of this project use, `getD_set_ne'`,
`getD_set_eq'`.
-/

@[expose] public section

namespace RangeLIS.SqrtAlg

open Steps DynLIS

theorem getD_set_ne' {α : Type} (A : Array α) {i j : ℕ} (h : i ≠ j) (a d : α) :
    (A.setIfInBounds i a).getD j d = A.getD j d := by
  rw [getD_toList, getD_toList, Array.toList_setIfInBounds, List.getD_eq_getElem?_getD, List.getElem?_set_ne h,
    ← List.getD_eq_getElem?_getD]

theorem getD_set_eq' {α : Type} (A : Array α) {i : ℕ} (h : i < A.size) (a d : α) :
    (A.setIfInBounds i a).getD i d = a := by
  rw [getD_toList, Array.toList_setIfInBounds, List.getD_eq_getElem?_getD,
    List.getElem?_set_self (by simpa using h)]
  rfl

end RangeLIS.SqrtAlg
