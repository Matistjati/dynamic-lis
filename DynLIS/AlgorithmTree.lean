module

public import DynLIS.Algorithm
public import DynLIS.PTree

/-!
# The algorithm model with probe trees

A part of a larger file of the development: only what the theorems and tests of this project use, `rOf`.
-/

@[expose] public section

namespace DynLIS

/-- The right end of `[α, β)` for a probe at `v`: `β − 1`, or `v` when `β = ⊤`. -/
def rOf (β : WithTop ℤ) (v : ℤ) : ℤ :=
  match β with
  | ⊤ => v
  | (t : ℤ) => t - 1

end DynLIS
