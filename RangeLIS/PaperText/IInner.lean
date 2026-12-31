import RangeLIS.BelowHalf.PieceAEdit
import RangeLIS.BelowHalf.PieceCGeo

/-!
# The structures for all inputs inside a small piece, for any side of a layer and any strip

`innerOf L O`: the short transfers and the legs of `lem:general` (`shortOps`, `legOps` of the library), on top of one side `L` of a layer (section "The legs of a layer") and the matrix `O` of a strip.
The library's `innerK` is `innerOf sideOps (stripOps domOps)`.  Every `L` with `SideGood` and every `O` with `StripGood` gives `Imported` and `GeoGood`, so another program for one of them goes in by a change of name.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open DynLIS.CubeOuter DynLIS.CubeBlock RangeLIS.BelowHalf.Piece
open DynLIS.CubeBlock.K9 (legInv shortInv SideInv StripInv)

variable {σ τ : Type}

/-- **The structures for all inputs**: a short transfer for the span of a leaf or a low rectangle, and the legs of the pivots of a layer. -/
def innerOf (L : SideOps σ) (O : StripOps τ) : BelowHalf.Piece.Inner (K9.Whole τ) (K9.Face σ) :=
  ⟨fun q => shortOps O q.n q.x₀ q.x₁, fun q => legOps L q.T q.n q.x₀ q.x₁⟩

/-- With the library's parts it is the library's program. -/
theorem innerK_eq : innerK = innerOf sideOps (stripOps domOps) := rfl

/-- **They keep the contracts that a small piece needs.** -/
def innerOf_is {L : SideOps σ} {O : StripOps τ} {inv' : StripInv τ} {R R' : Price} (hL : ∃ inv : SideInv σ, SideGood L inv R) (hO : StripGood O inv' R') :
    Σ' PL : Price, {PS : Price // ∃ V, Imported (innerOf L O) V PL PS} := by
  obtain ⟨PL, h₁⟩ := faceLegs L R
  obtain ⟨PS, h₂⟩ := faceShort hO unitStmt (toggleStmt unitStmt)
  refine ⟨PL, PS, ?_⟩
  obtain ⟨inv, hL⟩ := hL
  exact ⟨⟨fun q => legInv inv q.T q.n q.x₀ q.x₁, fun q => shortInv inv' q.T q.n q.x₀ q.x₁⟩, fun q => h₁ inv hL q.T q.n q.x₀ q.x₁, fun q => h₂ q.T q.n q.x₀ q.x₁⟩

/-- **The geometry of a small piece with these structures.** -/
def geoGoodOf {L : SideOps σ} {O : StripOps τ} {inv' : StripInv τ} {R R' : Price} (hL : ∃ inv : SideInv σ, SideGood L inv R) (hO : StripGood O inv' R') :
    {P : Price // ∃ V, GeoGood (innerOf L O) (Inv V) P} := by
  obtain ⟨PL, PS, hV⟩ := innerOf_is hL hO
  obtain ⟨PE, hE⟩ := oneEdit PL PS
  obtain ⟨P, hP⟩ := geo_of_one PL PS PE
  exact ⟨P, let ⟨V, H⟩ := hV; ⟨V, hP _ V H (hE _ V H)⟩⟩

/-- The structures with the side `L` and the library's matrix of a strip. -/
def innerWith (L : SideOps σ) := innerOf L (stripOps domOps)

/-- **`Imported` for any side with the contract `SideGood`.** -/
def innerWith_is {L : SideOps σ} {R : Price} (hL : ∃ inv : SideInv σ, SideGood L inv R) : Σ' PL : Price, {PS : Price // ∃ V, Imported (innerWith L) V PL PS} := by
  obtain ⟨_, hD⟩ := domGood
  obtain ⟨_, hT⟩ := stripGood hD (toggleStmt unitStmt)
  exact innerOf_is hL hT

/-- **`GeoGood` for any side with the contract `SideGood`.** -/
def geoGoodWith {L : SideOps σ} {R : Price} (hL : ∃ inv : SideInv σ, SideGood L inv R) : {P : Price // ∃ V, GeoGood (innerWith L) (Inv V) P} := by
  obtain ⟨_, hD⟩ := domGood
  obtain ⟨_, hT⟩ := stripGood hD (toggleStmt unitStmt)
  exact geoGoodOf hL hT

end RangeLIS.PaperText.Below
