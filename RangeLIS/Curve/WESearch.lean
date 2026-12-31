import RangeLIS.Curve.USStepped
import RangeLIS.Curve.CInvQE
import RangeLIS.Curve.HonestFrom

/-!
# The searches of a true life of the composition are right

**Paper:** `thm:levels`.

`searched_life`: in every right life the searches change as `Calls` says, and the invariant `Searched` of `USLab.lean` holds after every command, told by the state of this moment.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (compose sense composeMake LogOk CutOk SmallOk calls_from log_part)
open DynLIS.CubeOuter (Price)

theorem searched_life {T₀ : Tools} {B : ℕ} (hl : LogOk B T₀.log) (hc : CutOk B T₀.cut) (hs : SmallOk B T₀.small) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K' : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Ind.Truth) (r : Script (composeMake (withNames T₀ B) B st.N A A')),
    Big B b p st κ₀ K K' → Setting B p st κ₀ ((sense (withNames T₀ B) B).of st.N Z Z') W r → Body (sense (withNames T₀ B) B) st.N K Z Z' W r →
    Calls W r ∧ ∀ P : Price, Pays P → ∀ k D, r.Upto k D → Searched Z Z' W r κ₀ K P k D k D := by
  obtain ⟨b, hb⟩ := calls_from (T := withNames T₀ B) (log_part hl hc hs)
  refine ⟨b, fun p st κ₀ K K' A A' Z Z' W r hB hS h => ?_⟩
  have calls := hb p st κ₀ K K' A A' Z Z' W r hB hS h.frame
  have hr := hS.right
  rw [← hB.place.num.same.1] at hr
  exact ⟨calls, fun P hP k D hk => searched_of h hr hS.truth.1 calls hP hk k le_rfl D le_rfl hk⟩

end RangeLIS.Curve.Quest
