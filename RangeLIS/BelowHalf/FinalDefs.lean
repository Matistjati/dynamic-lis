module

public import RangeLIS.BelowHalf.LeafTermDefs
public import RangeLIS.BelowHalf.PieceCGeo
public import RangeLIS.BelowHalf.PieceKitDefs
public import RangeLIS.BelowHalf.ReplayTerm
public import RangeLIS.BelowHalf.SnapStart

/-!
# Range LIS with both operations below `√n`: the program, with every part by name (definitions only)

**`rangeLisS K e a c`** is the service of the final theorem (`Final.lean`). It is one explicit program for all `n`; nothing in it is a hypothesis or comes out of a proof.

| Name | Part |
|---|---|
| `Piece.innerK` | short and leg indices of `CubeBlock`, imported |
| `pieceOps innerK` | the small piece: geometry and names |
| `kitS` | the small piece for the routes, on the grid below `gridN n`, lifetime `T`, with the vectors `rootVecs` |
| `startS` | the first vectors, from one static oracle for each family |
| `leafTerms`, `lowTerms`, `highTerms` | the three kinds of terms of the outer partition |
| `epochS` | an epoch: the partition and its terms |
| `rangeLisS` | the sampled index for the grid with its guard, and the sorted file in front of it |

`K` and `e` are the constant and the power of the logarithm in the limits of the guard; `a` and `c` give the number of random words. All four are fixed before `n`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open Steps WaveLIS
open DynLIS.CubeBlock (CellSum SegMap)
open DynLIS.CubeBlock.K4 (Snap)
open DynLIS.CubeBlock.K5 (Sel)
open DynLIS.CubeBlock.K6 (Strip)
open DynLIS.CubeBlock.K8 (Leg)
open DynLIS.CubeBlock.K9 (Whole Face)
open Odds (gridN)
open Piece (innerK pieceOps Inst Geo Ticket Name)
open Route (Kit Start Low High Root rootVecs snapFrom four)
open Route.OfPiece (Ver Tkt Nm)

/-! ### What is stored -/

/-- A short index of `CubeBlock`. -/
abbrev ShortI := Whole (Strip CellSum)

/-- A leg index of `CubeBlock`. -/
abbrev LegI := Face (Leg Snap (Strip CellSum) (Sel SegMap) CellSum)

/-- A version of a small piece, with the vectors at its left side. -/
abbrev PieceI := Ver (Inst ShortI LegI) (Geo ShortI LegI) Root

abbrev TicketI := Tkt (Inst ShortI LegI) (Geo ShortI LegI) Root (Ticket ShortI LegI)

abbrev NameI := Nm Name

/-! ### Small pieces and first vectors -/

/-- The small piece with the vectors at its cuts. -/
def kitS (env : Env) : Kit Root PieceI TicketI NameI := Route.OfPiece.kit (pieceOps innerK) rootVecs (gridN env.n) (four env.R) env.ws

/-- The first vectors. -/
def startS (env : Env) : Start Snap Root := snapFrom (gridN env.n)

/-- Both. -/
def gearS : Gear := ⟨kitS, startS⟩

/-! ### The three kinds of terms

The low and high ones are `lowOps gearS` and `highOps gearS` (by `rfl`), written out, so that one sees the types of the states. -/

def leafTerms : TermOps := ⟨LeafSt ShortI LegI, leafBuild innerK, leafEdit innerK, leafAsk innerK⟩

def lowTerms : TermOps := ⟨Low Root PieceI TicketI NameI, lowBuild kitS startS, lowEdit kitS, lowAsk kitS⟩

def highTerms : TermOps where
  State := High Root PieceI NameI
  build env e := do
    let Ls ← layersS env.B env.ws e.pts
    High.build (kitS env) (startS env) env.R env.P env.X (2 * env.n) e.term.l e.term.w e.pts Ls.2
  edit env H z up := H.push (kitS env) (four env.R) z up
  ask env H i j := H.ask (kitS env) i j

/-! ### The program -/

/-- **An epoch.** -/
def epochS : EpochOps := epochOps (joinT leafTerms lowTerms highTerms)

/-- **The program.** -/
def rangeLisS (K e a c : ℕ) : Service (List Bool) := service (index epochS K e a c)

end RangeLIS.BelowHalf.Frame
