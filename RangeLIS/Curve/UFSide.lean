import RangeLIS.Curve.UFPick

/-!
# What a flat term offers: `flatSideGood`

**Paper:** `lem:regions`.

P1: a restricted solver "where `v` is its own direct matrix reference".  A right version is an `OwnIs` for the matrix with its steep extension; on `x ≤ j` this is the raw score, so `ownSide_of` applies to the part `Slab.half X`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps WaveLIS
open DynLIS.CubeOuter (Price)
open DynLIS.CubeBlock.K3 (Cheap)

/-- **A right version gives the searches of the term.** -/
def flatSidePrf : {P // FlatSideGood P} := by
  obtain ⟨P₁, h₁⟩ := jointGood
  obtain ⟨P₂, h₂⟩ := lineGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => P₁.unit n κ + P₂.unit n κ := by cheap
  refine ⟨P, fun n κ κ' w m x X ext f M R M' rf Q Name h hf hR hName hk hQ hp => ?_⟩
  obtain ⟨f₀, hX, g1, g2, g3, g4, g5⟩ := h.own
  have o : OwnIs x.pick X x.J f₀ (beyond ext M) f (beyond ext M) n κ := ⟨hX, g1, g2, g3, g5, (rooted_same X f X.x₀).rising g4, g3⟩
  rw [h.axes]
  refine ownSide_of h₁ h₂ hP n κ κ' w m x.pick X x.J f₀ (beyond ext M) f (beyond ext M) R M' rf x.a Q (Slab.half X) Name o hf h.read (fun p j k => ?_) hName hk hQ hp
  obtain ⟨k1, k2⟩ := slab_half_feas.1 k
  exact ⟨feas_full.2 k1, by unfold beyond; rw [if_pos k2]; exact (hR p j k).symm⟩

end RangeLIS.Curve.Quest
