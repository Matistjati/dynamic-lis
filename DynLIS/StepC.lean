module

public import DynLIS.AlgorithmC
public import DynLIS.OrdSearch
public import DynLIS.CorrectnessPC

/-!
# Counted step 3 and rebuild compute the path-copying model's

A part of a larger file of the development: only what the theorems and tests of this project use, `changeTreeC_fst`.
-/

@[expose] public section

namespace DynLIS

open _root_.Ordnode

theorem changeTreeC_fst (del : Bool) (α : ℤ) (β : WithTop ℤ) (t : Ordnode ℤ) :
    (changeTreeC del α β t).1 = changeTree del α β t := by
  unfold changeTreeC changeTree
  cases del <;> cases β <;> simp [insertC_fst, eraseC_fst]

end DynLIS
