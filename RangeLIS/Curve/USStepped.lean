import RangeLIS.Curve.USLifeEnd
import RangeLIS.Curve.QHCallAll

/-!
# The invariant of the searches from the facts about the group: `searched_of`

**Paper:** `lem:joint`, `lem:layer-solvers`.

`searched_of`: the invariant after every command, by `searched_all` and `stepped_of` (`QHCallAll.lean`), from the terms (`Body`), the parent (`Script.Right`) and the text of the composition (`Calls`).  `P`: any price above those of the clipped birth and of the selector of a flat term.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (compose sense composeMake deskAt meaning)
open RangeLIS.BelowHalf.Store (tableGood)
open DynLIS.CubeOuter (Price)

variable {T₀ : Tools} {B : ℕ} {N : Ind.Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Ind.Truth} {r : Script (composeMake (withNames T₀ B) B N A A')} {κ₀ K k D : ℕ} {P : Price}

/-- `P` pays for the two programs at a birth. -/
def Pays (P : Price) : Prop := ∀ n κ, clipBirthGood.1.unit n κ + flatPickPrf.1.unit n κ ≤ P.unit n κ

variable (h : Body (sense (withNames T₀ B) B) N K Z Z' W r) (hr : r.Right ((sense (withNames T₀ B) B).of N Z Z') W N.S κ₀) (hW : W.Ok B) (hc : Calls W r) (hP : Pays P) (h₀ : r.Upto k D)
include h hr hW hc hP h₀

/-- **THE INVARIANT of the searches**, after every command until the late state `(k, D)`. -/
theorem searched_of : ∀ k' ≤ k, ∀ D' ≤ D, r.Upto k' D' → Searched Z Z' W r κ₀ K P k D k' D' :=
  searched_all hr h.frame.good (fun _ hs _ hg => lab_ok h hr hW h₀ hs hg) hc (stepped_of h hr hW hc h₀ clipBirthGood.2 birthGood.2 flatPickPrf.2 refitGood.2 reweighGood.2 jointGood.2 tableGood.2 hP) h₀

end RangeLIS.Curve.Quest
