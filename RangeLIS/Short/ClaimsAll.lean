import RangeLIS.Short.PlanInduct
import RangeLIS.Short.PlanRoot
import RangeLIS.Short.CrossMain
import RangeLIS.Short.LegDone
import RangeLIS.Short.LowDone

/-!
# Short proof, composition 11: the whole program, and what is still to be supplied

**`short_curve`**: from the pieces in `Pieces` with their contracts follows the theorem of the paper for the program `Pieces.outer`.  The proof has no `sorry` of its own; it uses `leg_ok` (LegDone), `low_ok` (LowDone), `cross_ok'` (CrossMain).
The value of `Pieces` is `thePieces` in `ThePieces.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps

/-- **The low rectangle: prices, sweeps, build**, from the contract of the kit alone (`LowOk'` is the same statement, word for word). -/
theorem low_ok (kit : LowKit) (h : kit.Ok) : LowOk (lowOf kit) := LowT.low_ok' kit h

/-- The programs of the parts. -/
structure Pieces where
  /-- lem:small -/
  leaf : GMaker
  /-- "after each event all its legs are computed anew" -/
  bottom : SMaker
  /-- lem:fixed -/
  fixLeg : SMaker
  fixTrans : SMaker
  /-- the desk of a leg calculation; the desk of a low calculation -/
  legKit : LegKit
  lowKit : LowKit
  /-- lem:cells, with the layers of the sample -/
  cells : Given → Steps (List Cell)
  /-- the height tree, *Event* and *Save* (`ClockDefs.lean`) -/
  group : (leaf cross : GMaker) → (leg bottom fixLeg fixTrans : SMaker) → GMaker
  /-- lem:query -/
  query : (A : GMaker) → Asker A

structure Pieces.Ok (P : Pieces) : Prop where
  leaf : LeafOk P.leaf
  bottom : BottomOk P.bottom
  fixed : FixedOk P.fixLeg P.fixTrans
  legKit : P.legKit.Ok
  lowKit : P.lowKit.Ok
  cells : CellsOk P.cells
  group : GroupOk P.group
  query : QueryOk P.query

/-- All programs of the contract from the pieces. -/
def Pieces.all (P : Pieces) : Programs :=
  ⟨P.leaf, P.bottom, P.fixLeg, P.fixTrans, legOf P.legKit, lowOf P.lowKit, crossOf P.cells, P.group, fun A N => rootOf A (P.query A) N⟩

theorem Pieces.ok {P : Pieces} (h : P.Ok) : P.all.Ok :=
  ⟨h.leaf, h.bottom, h.fixed, leg_ok _ h.legKit, low_ok _ h.lowKit, cross_ok' _ h.cells, h.group, root_ok h.query⟩

/-- **thm:below** for the whole program. -/
theorem short_below {P : Pieces} (h : P.Ok) : BelowText P.all.outer := plan_below (Pieces.ok h)
/-- **thm:main**: the whole curve. -/
theorem short_curve {P : Pieces} (h : P.Ok) : CurveShort P.all.outer := plan_curve (Pieces.ok h)

end RangeLIS.Short
