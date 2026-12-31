import RangeLIS.Curve.CTools
import RangeLIS.Curve.BHighDefs
import RangeLIS.Curve.EDivide
import RangeLIS.Curve.OMove
import RangeLIS.Curve.QNetDefs
import RangeLIS.Curve.PRoleDefs
import RangeLIS.BelowHalf.RouteShelf

/-!
# D4: the module of one high cell of a large crossing — its state and its readers (definitions only)

**Paper:** `lem:high-step`.

Programs: `PCellBirth.lean` (birth), `PCellMove.lean` (event, adoption, retirement), `PCellKit.lean` (what the cell offers).  Statements: `PCellStatements.lean`.

| text | here |
|---|---|
| "Use both orientations, each with P5 roles in the D3 division by `A = J_i`" | a layer has two **flanks**: `two` for the second leg `C(p, j)` in the orientation of the cell, `one` for the first leg `A(x, p)` in the turned grid.  A flank does not know which one it is |
| "All child groups are at level `i+1`" | `Kid`: a role with the state of a group `A` in it; **"Use the same groups for both types of calculation below"**: there is one group for each role |
| "Use one paper 2, static scores, construction on the actual span at birth in each orientation. It supplies initial direct profiles at **all** the route cuts" | `Flank.base`; a cut is an argument of the reading |
| "Install the resulting signed interval changes on the previous direct cut profiles by persistent range additions. They have one fixed initial oracle, the static reads at birth" | `Ver.prof`: for each source and each cut of its route the change **since the birth**, a `Stripe`; `Flank.scoreT` |
| "Every `H = H(y)` events of the cell, move the actual profiles" | `Cell.H`, `Cell.age`; the versions are numbered by adoptions, `0` is the birth |
| "At the final cut retain both direct leg profiles and the per-pivot changes. Use R1 on each leg" | `Ver.V`, `Ver.index` |
| "and T2's extra edge trees" | `Trees` |
| "T3 at retirement uses static scores with the old vertices" | `Little.Lay.fix` at the birth, `Cell.fin` at the end |

**Coordinates.**  A flank lives in the place `J` (slab, labels `r₁ … c₂` of the span, date of the birth of the cell).  Its names `n₀ … n₁` have increasing heights and decreasing slots; the vertex of the name `i` is number `i - n₀` of `src`.  For `two`: the pivot `p` has the name `p`, the exit `j` is `j`.  For `one`: the pivot `p` has the name `-p`, the start `x` is the exit `n - x`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (Ev turnPt turnV)
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.BelowHalf.Route (Shelf)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Little (Log Lay)
open DynLIS.CubeBlock (snapOps)
open DynLIS.CubeBlock.K3 (first last)

/-! ### The state -/

/-- The group in one role. -/
structure Kid (A : Maker) where
  role : Role
  st : A.State

/-- **One leg after an adoption.**  `prof`: for a name the changes since the birth at every cut of its route; `V`: the changes at the last cut since the adoption before, on the exits in use, as `(pivot, first, last, change)` in the coordinates of the cell; `index`: their R1 index.  At the birth `V` is empty and there is no index. -/
structure Ver where
  prof : Table (Array Stripe)
  V : List Shift
  index : Option RectIndex

/-- The way of one name: its roles from left to right, and the cuts: its own slot, then the ends of the roles. -/
structure Trail where
  roles : List Role
  cuts : Array ℤ

/-- **One leg of one layer through its life.**  `c₀ … c₁`: the exits in use; `m`: a bound for the depth of the starting trees; `log`: the versions with the dates of the adoptions; `evs`: the slots of the events on the span, in the coordinates of `J`, with their dates (number `0` is the birth). -/
structure Flank (A : Maker) where
  J : Place
  n₀ : ℤ
  n₁ : ℤ
  c₀ : ℤ
  c₁ : ℤ
  src : Array Point
  base : DynLIS.CubeBlock.K4.Snap
  m : ℕ
  net : Pass.Nest m
  ways : Array Trail
  kids : Table (Kid A)
  log : Log Ver
  evs : Log ℤ

/-- The trees of T2 for the four ends, as in `Little.LayVer`. -/
structure Trees where
  t₀₀ : BelowHalf.Sel.Tree
  t₀₁ : BelowHalf.Sel.Tree
  t₁₀ : BelowHalf.Sel.Tree
  t₁₁ : BelowHalf.Sel.Tree

def Trees.at_ (v : Trees) (a s : Bool) : BelowHalf.Sel.Tree := if a then (if s then v.t₁₁ else v.t₁₀) else if s then v.t₀₁ else v.t₀₀

/-- One layer: the pivots with the solver of T3 for the birth (`Little.Lay`), the two legs, and the edge trees of each adoption. -/
structure Layer (A : Maker) where
  lay : Lay
  one : Flank A
  two : Flank A
  trees : Log Trees

/-- **A high cell of a large crossing.**  `H`: the period; `age`: the events since the last adoption; `pts`: the points of the span through the life; `fin`: the solvers of T3 for the last date; `turned`: the changes `(V_A, V_C)` of all layers, if the last event has completed an adoption. -/
structure Cell (A : Maker) where
  fx : Fix
  dom : Box
  H : ℕ
  age : ℕ
  lays : List (Layer A)
  pts : Log Shelf
  fin : List Fixed
  turned : Option (List (List Shift × List Shift))

/-- The slope of the extended legs (R5): `4 n + 4`. -/
def slope (fx : Fix) : ℤ := 4 * fx.sd.n + 4

variable {A : Maker}

/-! ### Reading a flank -/

namespace Flank

variable (F : Flank A)

/-- The vertex of a name. -/
def at_ (i : ℤ) : Point := F.src.getD (i - F.n₀).toNat (0, 0)

/-- `l_i`: the height of a name. -/
def lowT (i : ℤ) : Steps ℤ := do tick; return (F.at_ i).2

def slotT (i : ℤ) : Steps ℤ := do tick; return (F.at_ i).1

def way (i : ℤ) : Trail := F.ways.getD (i - F.n₀).toNat ⟨[], #[]⟩

/-- The change since the birth in the version `v`, for the name `i` at the slot `c` of a cut of its way and the height `x`. -/
def gainT (v : Ver) (c i x : ℤ) : Steps ℤ := do
  let L ← v.prof.get i
  let C := (F.way i).cuts
  let k ← first 0 ((C.size : ℤ) - 1) fun k => return decide (c ≤ C.getD k.toNat 0)
  match L.bind fun L : Array Stripe => L[k.toNat]? with
  | none => return 0
  | some W => W.getT x

/-- The static score at the birth. -/
def bornT (c i x : ℤ) : Steps ℤ := snapOps.read F.base (i - F.n₀).toNat (2 * (c - F.J.a) + 1, 2 * (x - F.J.d) + 1)

/-- **The score from the vertex of `i` to `(c, x)` at the last adoption until the date `s`**; `c`: a cut of the way of `i`.  "No evaluation follows a chain back." -/
def scoreT (s : ℕ) (c i x : ℤ) : Steps ℤ := do
  let u ← F.bornT c i x
  let v ← F.log.at_ s
  match v with
  | none => return u
  | some v => do
    let w ← F.gainT v c i x
    return u + w

/-- **What the group of the role `r` gets**: the frozen profiles at its entrance and at its exit, for each adoption date. -/
def lend (r : Role) : Lent := ⟨r.p, r.q, F.lowT, fun π i x => F.scoreT π r.x i x, fun π i j => F.scoreT π r.y i j⟩

/-- The services of the role `r` between the adoption date `π` and the date `t`. -/
def desk (π t : ℕ) (r : Role) : Pass.Desk (Notes ℕ) where
  points L := do
    let k ← F.kids.get r.id
    match k with
    | none => return []
    | some k => (A.desk (F.lend r) k.st π t).points L
  frozen L := do
    let k ← F.kids.get r.id
    match k with
    | none => return []
    | some k => (A.desk (F.lend r) k.st π t).frozen L
  before i j := F.scoreT π r.y i j
  screen := {
    points := fun L => do
      let k ← F.kids.get r.id
      match k with
      | none => return []
      | some k => (A.desk (F.lend r) k.st π t).screen.points L
    test := fun L => do
      let k ← F.kids.get r.id
      match k with
      | none => return []
      | some k => (A.desk (F.lend r) k.st π t).screen.test L }

/-- What P5 reads in the period that starts at `π`, at the date `t`. -/
def tools (π t : ℕ) : Pass.Tools (Notes ℕ) := ⟨F.J.d, F.J.e, F.lowT, F.desk π t⟩

/-- What P6 reads between the dates `u ≤ t` of the period that starts at `π`.  `2 ^ b` is more than all lengths. -/
def net₆ (b : ℕ) (π u t : ℕ) : Net.Tools (Notes ℕ) where
  path s L := F.net.tracesT (F.tools π (if s then t else u)) (F.scoreT π F.J.b) b b L
  low := F.lowT
  log := F.evs.between u t
  at_ := F.net.atT b
  raw r L := do
    let k ← F.kids.get r.id
    match k with
    | none => return []
    | some k => A.test k.st u t L

/-- **(17): the screen between two dates of one period**, on names × exits (`nestScreenGood`). -/
def screen (b : ℕ) (π u t : ℕ) : Screen := Net.netScreenT (F.net₆ b π u t) b (b + 1)

/-! ### One source along its route -/

/-- **D4, "For each source follow its route, starting at its own vertex. Use P3 on the full feasible line at each group"**: the changes between the adoption date `π` and the date `t` at every cut of the way of `i`; at its own slot there is none. -/
def passT (b : ℕ) (π t : ℕ) (i : ℤ) : Steps (List (List Piece)) := do
  let l ← F.lowT i
  let Q ← mapL (F.desk π t) (F.way i).roles
  Pass.legT b i l F.J.e Q [(l, F.J.e, 0)]

/-- All names, from the lowest one on. -/
def namesT : Steps (List ℤ) := countT (F.n₁ + 1 - F.n₀).toNat F.n₀

end Flank

end RangeLIS.Curve.Ind.Tall
