module

public import RangeLIS.TreeAlgStoreBuild
public import RangeLIS.ProductIndexCost

/-!
# One node of a phase: LOCATE and the index of one side

A part of a larger file of the development: only what the theorems and tests of this project use, `searchS_val`.
-/

@[expose] public section

namespace RangeLIS.TreeAlg.Node

open Steps SqrtAlg DynLIS

variable {n K : ℕ} {Cc Cu : ℕ → ℕ → ℕ}

/-! ### Numbers -/

theorem searchS_val (P : ℕ → Steps Bool) (lo hi : ℕ) :
    (searchS P lo hi).val = (bsearch (fun i => (P i).val) lo hi).1 :=
  (searchS_spec P lo hi ((Finset.range hi).sup fun i => (P i).cost) (hi - lo)
    (fun _ _ h => Finset.le_sup (f := fun i => (P i).cost) (Finset.mem_range.2 h)) le_rfl).1

end RangeLIS.TreeAlg.Node
