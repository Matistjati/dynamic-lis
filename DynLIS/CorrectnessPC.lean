module

public import DynLIS.AlgorithmPC
public import DynLIS.ReplayTree

/-!
# Correctness and cost of the path-copying model

A part of a larger file of the development: only what the theorems and tests of this project use, `changeTree_spec`.
-/

@[expose] public section

namespace DynLIS

open _root_.Ordnode

/-! ### One phase -/

theorem changeTree_spec (del : Bool) (α : ℤ) (β : WithTop ℤ) {t : Ordnode ℤ} (h : Valid t) :
    Valid (changeTree del α β t) ∧ tset (changeTree del α β t) = changeSet del α β (tset t) := by
  induction β using WithTop.recTopCoe with
  | top =>
    cases del
    · exact ⟨insert.valid α h, tset_insert h α⟩
    · exact ⟨erase.valid α h, tset_erase h α⟩
  | coe u =>
    cases del
    · refine ⟨insert.valid α (erase.valid u h), ?_⟩
      show tset (Ordnode.insert α (Ordnode.erase u t)) = insert α ((tset t).erase u)
      rw [tset_insert (erase.valid u h), tset_erase h]
    · refine ⟨insert.valid u (erase.valid α h), ?_⟩
      show tset (Ordnode.insert u (Ordnode.erase α t)) = insert u ((tset t).erase α)
      rw [tset_insert (erase.valid α h), tset_erase h]

end DynLIS
