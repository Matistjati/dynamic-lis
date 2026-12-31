import RangeLIS.Short.ClaimsAll
import RangeLIS.Short.LeafMain
import RangeLIS.Short.BottomMain
import RangeLIS.Short.FixedText
import RangeLIS.Short.SweepKit
import RangeLIS.Short.AdvanceMain
import RangeLIS.Short.UnitMain
import RangeLIS.Short.QueryMain

/-!
# Short proof, assembly: one closed program

**`thePieces`**: all programs of the short proof, each one written down, since the theorem is worth as much as the definitions of the programs.  `theOuter` is the program that they make.

| part | program | proof |
|---|---|---|
| lem:small | `Leaf.leaf` | `Leaf.leaf_ok` |
| bottom units | `Bottom.bottom` | `Bottom.bottom_ok` |
| lem:fixed | `Fixed.fixLeg`, `Fixed.fixTrans` | `Fixed.fixed_ok` |
| the desk of a leg calculation, lem:advance | `legKit` | `legKitOf_ok`, with lem:group-intervals: `legKit_ok` |
| the desk of a low calculation, lem:sweep | `lowKit` | `lowKit_ok` |
| lem:cells | `cells` | `cells_ok` |
| the height tree, *Event* and *Save* | `Clock.groupOf` | `Clock.group_ok` |
| lem:query | `Query.theAsker` | `Query.query_ok` |

**`the_curve`**: thm:main for this program; nothing is assumed.
-/

set_option autoImplicit false

namespace RangeLIS.Short

/-- **All programs.**  It has no parameters. -/
def thePieces : Pieces where
  leaf := Leaf.leaf
  bottom := Bottom.bottom
  fixLeg := Fixed.fixLeg
  fixTrans := Fixed.fixTrans
  legKit := Short.legKit
  lowKit := Short.lowKit
  cells := Short.cells
  group := Clock.groupOf
  query := Query.theAsker

/-- The whole program, for each choice of the numbers. -/
def theOuter : Nums → Outer := thePieces.all.outer

/-- The kit of leg calculations, with the program of lem:group-intervals. -/
theorem legKit_ok : Short.legKit.Ok := legKitOf_ok fun b a => (lem_group_intervalsT b a).imp fun _ h => h AVer

/-- **Every part keeps its contract.** -/
theorem thePieces_ok : thePieces.Ok where
  leaf := Leaf.leaf_ok
  bottom := Bottom.bottom_ok
  fixed := Fixed.fixed_ok
  legKit := legKit_ok
  lowKit := lowKit_ok
  cells := cells_ok
  group := Clock.group_ok
  query := Query.query_ok

/-- **thm:below**, for this program. -/
theorem the_below : BelowText theOuter := short_below thePieces_ok

/-- **thm:main**, for this program: the whole curve.  The time is the number of steps that `theOuter` counts; that it counts all its work is seen by reading `thePieces`, not by this theorem (see `CurveShort`). -/
theorem the_curve : CurveShort theOuter := short_curve thePieces_ok

end RangeLIS.Short
