module

public import RangeLIS.CubeBlock.CutsToggle
public import RangeLIS.CubeBlock.StoreDom
public import RangeLIS.CubeBlock.Snap
public import RangeLIS.CubeBlock.Wave
public import RangeLIS.CubeBlock.Legs
public import RangeLIS.CubeBlock.StripMain
public import RangeLIS.CubeBlock.SelMain

/-!
# The inside of a block, put together

-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

/-- One side of a layer, from the selector (K5) alone. -/
def sideGood {σ : Type} {S : SelOps σ} {iS : σ → Shelf → Prop} {PS : CubeOuter.Price} (hS : SelGood S iS PS) :
    {R // ∃ inv, SideGood (legsOps domOps snapOps S (stripOps domOps) waveOps) inv R} := by
  obtain ⟨PD, hD⟩ := domGood
  obtain ⟨PN, hN⟩ := snapGood
  obtain ⟨PW, hW⟩ := waveGood stripStmt unitStmt
  obtain ⟨PT, hT⟩ := stripGood hD (toggleStmt unitStmt)
  exact legsGood hD hN hS hT hW stripStmt splitStmt unitStmt readStmt (toggleStmt unitStmt) rankCutStmt heightStmt

/-- One side of a layer, without hypotheses. -/
def sideGood' : {R // ∃ inv, SideGood (legsOps domOps snapOps (K5.selOps mapOps) (stripOps domOps) waveOps) inv R} := by
  obtain ⟨PM, hM⟩ := mapGood
  obtain ⟨PS, hS⟩ := K5.selGood hM cornerStmt laterStmt eventStmt (toggleStmt unitStmt) unitStmt labelStmt
  exact sideGood hS

end DynLIS.CubeBlock
