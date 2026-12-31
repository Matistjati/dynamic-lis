import RangeLIS.Machine.BelowStartOwn

/-!
# Short names for the conditions of one event in a piece of the lower level

With the commands of `BelowStartOwn.lean`, from the condition of `tEdit` (one phase at one term of the outer partition):

* `Own.pieceEdit σ q s g z up`: one event in a small piece (`Piece.edit innerK`), for any spot.
* `Own.leafEdit σ env x z up`: one own phase of a leaf, with its log and its clock.
* `Own.leafNew σ q Z`: the new installation of a leaf, inside of it. (`Own.pieceBuild` has other domains for the two readers of a name; a leaf has none.)

Nothing is proved here.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

own_app RangeLIS.BelowHalf.Piece.edit in RangeLIS.BelowHalf.Frame.Layers.tEdit as pieceEdit
own_app RangeLIS.BelowHalf.Frame.leafEdit in RangeLIS.BelowHalf.Frame.Layers.tEdit as leafEdit

/-- The new installation of a leaf at the spot `q`, from the points `Z`. -/
abbrev Own.leafNew (σ : Setting) (q : RangeLIS.BelowHalf.Piece.Spot) (Z : List WaveLIS.Point) : Prop :=
  C.RangeLIS.BelowHalf.Frame.install.Safe σ _ _ RangeLIS.BelowHalf.Piece.innerK q Z (Own.geo0 σ) (Own.geo1 σ) (Own.geo2 σ) (Own.geo3 σ) (Own.geo4 σ) (Own.geo5 σ) (Own.geo6 σ) (Own.geo7 σ) (Own.geo8 σ)

end RangeLIS.Machine
