module

public import RangeLIS.BelowHalf.PieceMain
public import RangeLIS.BelowHalf.PieceCGeo
public import RangeLIS.BelowHalf.PieceAEdit
public import RangeLIS.BelowHalf.PieceBMain
public import RangeLIS.BelowHalf.SelColdMain

/-!
# Part 7: a small piece keeps its contract

**`pieceGood`**: the programs `pieceOps innerK` keep `PieceGood` (`PieceSpec.lean`), without a hypothesis. It puts together

* the selectors of part 4 (`coldGood`), the live weighted maximum of part 5 (`liveGood`) and the masks of part 3 (`clipGood`): a cell (`cellGood`), then a term (`termGood`);
* the names from the terms (`namesGood`), the geometry from the imported indices (`inner_is`, `geo_of_one`, `oneEdit`), and both (`pieceOf`).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open DynLIS.CubeOuter (Price)

/-- **A small piece keeps its contract.** -/
def pieceGood : {P : Price // ∃ V, PieceGood (pieceOps innerK) V P} := by
  obtain ⟨PL, PS, hin⟩ := inner_is
  obtain ⟨PE, hE⟩ := oneEdit PL PS
  obtain ⟨PG, hG⟩ := geo_of_one PL PS PE
  obtain ⟨Q, PC, hC⟩ := cellGood Sel.coldGood.2 Dual.liveGood.2 Store.clipGood.2
  obtain ⟨PT, hT⟩ := termGood hC
  obtain ⟨PN, hN⟩ := namesGood hT
  obtain ⟨P, hP⟩ := pieceOf PG PN
  refine ⟨P, ?_⟩
  obtain ⟨V, hin⟩ := hin
  exact ⟨_, hP (hG innerK V hin (hE innerK V hin)) (hN _ _ innerK)⟩

end RangeLIS.BelowHalf.Piece
