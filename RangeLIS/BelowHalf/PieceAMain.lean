module

public import RangeLIS.BelowHalf.PieceAEdit
public import RangeLIS.BelowHalf.PieceCGeo

/-!
# Part 7, the geometry of a small piece: the theorem

**`geoGood`**: the programs `build`, `raw`, `edit` of `PieceDefs.lean`, with the imported indices `innerK`, satisfy `GeoGood` (`PieceGeoSpec.lean`). No hypothesis is left.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open DynLIS.CubeOuter (Price)

/-- **The geometry of a small piece.** `V`: the invariants of the imported indices. -/
def geoGood : {P : Price // ∃ V, GeoGood innerK (Inv V) P} := by
  obtain ⟨PL, PS, hV⟩ := inner_is
  obtain ⟨PE, hE⟩ := oneEdit PL PS
  obtain ⟨P, hP⟩ := geo_of_one PL PS PE
  exact ⟨P, let ⟨V, H⟩ := hV; ⟨V, hP _ V H (hE _ V H)⟩⟩

end RangeLIS.BelowHalf.Piece
