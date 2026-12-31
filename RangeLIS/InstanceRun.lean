module

public import RangeLIS.PrefixFacts

/-!
# The pivot instances at the level of runs

A part of a larger file of the development: only what the theorems and tests of this project use, `opsApply`,
`length_opsApply`.
-/

@[expose] public section

namespace RangeLIS

open RangeLIS.Basket

/-- The plain array semantics of a sequence of assignments `A[p] := o`. -/
def opsApply (a : Arr) (ops : List (ℕ × Option ℤ)) : Arr :=
  ops.foldl (fun a po => a.set po.1 po.2) a

theorem length_opsApply (a : Arr) (ops : List (ℕ × Option ℤ)) :
    (opsApply a ops).length = a.length := by
  induction ops generalizing a with
  | nil => rfl
  | cons op ops ih => simp only [opsApply, List.foldl_cons] at ih ⊢; rw [ih, List.length_set]

end RangeLIS
