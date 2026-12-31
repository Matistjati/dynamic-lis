import RangeLIS.Curve.BTrie
import RangeLIS.Curve.CTools
import RangeLIS.Curve.ERightDefs
import RangeLIS.Curve.BSpec

/-!
# B4 with E2: a small triangle as the tool of the composition (definitions only)

**Paper:** `lem:small`, `lem:small-lists`, `lem:pick`.

`smallTool K : SmallTool` for the programs `K` of paper 2.  Contract: `Comp.SmallOk`.

| text | here |
|---|---|
| B4: the triangle, its terms, its events | `Few.Quad`: `triBuildT`, `triEventT`, and the selectors of E2 for its high cells |
| "Direct reads of ordinary scores and every high leg remain available at all dates." | `highKit`, `flatKit`: each reads the version of the asked date |
| "At every such event it gives the signed interval changes for each pivot on both legs." | `SmallHigh.turned` |
| "At retirement an additional T3 selector … cost `≲ 1+m+Q_s`" | `closeT'`: `highRetireT` for each high cell with its present points |

**What is added to B4.**  Each term keeps the tree of its present points (`Trie`), one version for each event on its span, so that `pts` lists the points of any date.
The terms have the numbers `0, 1, …` in the order of the partition (`Entry.id`); an event returns only the terms that see it.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open RangeLIS.BelowHalf (incidentS)
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.PaperText.Below (Ev)
open DynLIS.CubeOuter (lg)
open Ind (Fix Plot HighKit FlatKit SmallTool)

variable {σs σl : Type}

/-! ### The states -/

/-- A high cell alone: its numbers, the cell of B4, the selectors of E2, the trees of its points, the changes of the last event, and the solvers of T3 at the closing date. -/
structure SmallHigh (σs σl : Type) where
  q : Site
  c : High σl
  E : Few.Fast
  P : Log Trie
  turned : Option (List (List Shift × List Shift))
  fin : Array Fixed

/-- The solvers of the closing date in the order of the layers. -/
def SmallHigh.last (x : SmallHigh σs σl) : List Fixed := x.fin.toList

/-- An ordinary term alone. -/
structure SmallFlat (σs : Type) where
  q : Site
  o : Ordi σs
  P : Log Trie

abbrev Small (σs σl : Type) := SmallHigh σs σl ⊕ SmallFlat σs

/-- A small triangle: `N` terms, and each of them once more alone. -/
structure SmallSt (σs σl : Type) where
  q : Site
  D : Few.Quad σs σl
  W : Table (Small σs σl)

/-- The numbers of the triangle over the labels `r₁ … c₂` of `b`; the slots go up to `12 n`.  Its two logarithms are computed once for a triangle, at the birth; the start of one log walks as far. -/
def siteOf (fx : Fix) (b : Box) (ws : List ℕ) : Site where
  n := 12 * fx.sd.n
  S := fx.N.S
  M := 256 * fx.b ^ 6
  ws := ws
  a := fx.I.a
  b := fx.I.b
  d := b.r₁
  e := b.c₂
  L := 4 * fx.sd.n + 4
  η := fx.b ^ 3
  deep := lg (fx.I.b - fx.I.a).toNat
  span := lg (b.c₂ - b.r₁).toNat

/-! ### The birth -/

/-- The term `e` alone. -/
def wrapT (q : Site) (s₀ : ℕ) (D : Few.Quad σs σl) (e : Item) : Steps (Option (Small σs σl)) := do
  let t ← Trie.fill q.deep q.a q.b e.pts
  let P ← Log.start q.n s₀ t
  let c ← D.tri.cells.get e.id
  let E ← D.fast.get e.id
  match c, E with
  | some (.high c), some E => return some (.inl ⟨q, c, E, P, none, #[]⟩)
  | some (.ord o), _ => return some (.inr ⟨q, o, P⟩)
  | _, _ => return none

/-- All terms: their table, and their list with the boxes. -/
def wrapsT (q : Site) (s₀ : ℕ) (D : Few.Quad σs σl) : List Item → Table (Small σs σl) → Steps (Table (Small σs σl) × List (Box × Small σs σl))
  | [], T => do tick; return (T, [])
  | e :: es, T => do
    tick
    let x ← wrapT q s₀ D e
    match x with
    | none => wrapsT q s₀ D es T
    | some x => do
      let T' ← T.put e.id x
      let r ← wrapsT q s₀ D es T'
      return (r.1, (boxOf e.term, x) :: r.2)

def smallBuildT (K : Kit σs σl) (p : Plot) : Steps (SmallSt σs σl × List (Box × Small σs σl)) := do
  let ws ← mapL id p.fx.sd.χ.toList
  let q := siteOf p.fx p.dom ws
  let D ← Few.quadBuildT K q p.D p.pts
  let es ← itemsT D.tri.part []
  let T ← Table.start D.tri.cells.lo D.tri.cells.hi
  let r ← wrapsT q p.D D es T
  return (⟨q, D, r.1⟩, r.2)

/-! ### One event -/

/-- The tree of points after the event. -/
def treeT (q : Site) (up : Bool) (z : Point) (t : Trie) : Steps Trie := if up then t.put z q.deep q.a q.b else t.del z.1 q.deep q.a q.b

/-- The changes of the last version of a cell. -/
def turnedT (c : High σl) : Steps (Option (List (List Shift × List Shift))) := do
  let v ← c.log.top
  match v with
  | none => return none
  | some v => do
    let l ← mapL (fun v : LayVer σl => (v.VA, v.VC)) v
    return some l

/-- The new state of the term `x` with the number `i` after the event; `D`: the triangle after it. -/
def rewrapT (q : Site) (s : ℕ) (up : Bool) (z : Point) (D : Few.Quad σs σl) (i : ℕ) (x : Small σs σl) : Steps (Small σs σl) := do
  let P := Sum.elim SmallHigh.P SmallFlat.P x
  let t ← P.top
  let t' ← treeT q up z (t.getD .nil)
  let P' ← P.push s t'
  let c ← D.tri.cells.get i
  let E ← D.fast.get i
  match c, E with
  | some (.high c), some E => do
    let u ← turnedT c
    return .inl ⟨q, c, E, P', u, #[]⟩
  | some (.ord o), _ => return .inr ⟨q, o, P'⟩
  | _, _ => return x

def rewrapsT (q : Site) (s : ℕ) (up : Bool) (z : Point) (D : Few.Quad σs σl) : List Item → Table (Small σs σl) → Steps (Table (Small σs σl) × List (ℕ × Small σs σl))
  | [], T => do tick; return (T, [])
  | e :: es, T => do
    tick
    let x ← T.get e.id
    match x with
    | none => rewrapsT q s up z D es T
    | some x => do
      let x' ← rewrapT q s up z D e.id x
      let T' ← T.put e.id x'
      let r ← rewrapsT q s up z D es T'
      return (r.1, (e.id, x') :: r.2)

def smallEventT (K : Kit σs σl) (s : ℕ) (v : Ev) (Y : SmallSt σs σl) : Steps (SmallSt σs σl × List (ℕ × Small σs σl)) := do
  let D ← Few.quadEventT K Y.q s v.ins v.c Y.D
  let es ← incidentS v.c.2 D.tri.part
  let r ← rewrapsT Y.q s v.ins v.c D es Y.W
  return (⟨Y.q, D, r.1⟩, r.2)

/-! ### The retirement -/

/-- The solvers of T3 for the present points of each high cell. -/
def shutT : List Item → Table (Small σs σl) → Steps (List (ℕ × Small σs σl))
  | [], _ => do tick; return []
  | e :: es, T => do
    tick
    let x ← T.get e.id
    match x with
    | some (.inl h) => do
      let t ← h.P.top
      let Y ← (t.getD .nil).listT []
      let F ← highRetireT h.q h.c Y
      let A ← toArrayL F
      let r ← shutT es T
      return (e.id, .inl ⟨h.q, h.c, h.E, h.P, h.turned, A⟩) :: r
    | _ => shutT es T

def smallCloseT (Y : SmallSt σs σl) : Steps (SmallSt σs σl × List (ℕ × Small σs σl)) := do
  let es ← itemsT Y.D.tri.part []
  let r ← shutT es Y.W
  return (Y, r)

/-! ### What the terms offer -/

/-- The points at the date `t`. -/
def ptsT (P : Log Trie) (t : ℕ) : Steps (List Point) := do
  let v ← P.at_ t
  (v.getD .nil).listT []

/-- One layer after the other with its version. -/
def pairsT {α β : Type} : List α → List β → Steps (List (α × β))
  | x :: A, y :: B => do
    tick
    let r ← pairsT A B
    return (x, y) :: r
  | _, _ => do tick; return []

/-- The answer for a layer that does not exist. -/
def noFix : Fixed := ⟨0, 0, 0, fun _ => return 0, fun _ => return 0, fun _ _ _ _ => return (0, 0)⟩

/-- `Grab`: the numbers and, for each layer, its version at the asked date.  Layers, solvers and versions are read from arrays. -/
def highKit (K : Kit σs σl) : HighKit (SmallHigh σs σl) where
  Grab := Site × Array (Lay × LayVer σl)
  stand x := x.c.stands K x.q
  stay x γ s := if s then x.fin.getD γ noFix else ((x.c.arr[γ]?).map Lay.fix).getD noFix
  mark x γ p := do tick; return ((x.c.arr[γ]?).map fun l => l.pt p).getD (0, 0)
  pts x t := ptsT x.P t
  grab x t := do
    let v ← x.c.log.at_ t
    let l ← pairsT x.c.lays (v.getD [])
    let A ← toArrayL l
    return (x.q, A)
  leg g γ := match g.2[γ]? with
    | some (l, v) => (readA K g.1 l v.st, readC K g.1 l v.st)
    | none => (fun _ _ => return 0, fun _ _ => return 0)
  turned x := x.turned

/-- `last`: the date of the last event on the span until `t`, or the birth. -/
def flatKit (K : Kit σs σl) : FlatKit (SmallFlat σs) where
  Grab := Site × Option (OrdVer σs)
  across x s t := x.o.screen s t
  values x t L := traverseL (fun p : ℤ × ℤ => x.o.readT K x.q t p.1 p.2) L
  grab x t := do
    let v ← x.o.log.at_ t
    return (x.q, v)
  mat g x j := match g.2 with
    | some v => (K.shorts g.1.spot).read v.st x j
    | none => return 0
  pts x t := ptsT x.P t
  last x t := do
    let i ← x.o.log.find t
    let v ← x.o.log.get i
    return (v.map Prod.fst).getD 0
  kept x t x' j := x.o.readT K x.q t x' j

/-- **A small triangle as a tool.** -/
def smallTool (K : Kit σs σl) : SmallTool where
  St := SmallSt σs σl
  High := SmallHigh σs σl
  Flat := SmallFlat σs
  build := smallBuildT K
  event _ s v Y := smallEventT K s v Y
  close _ _ Y := smallCloseT Y
  high := highKit K
  flat := flatKit K
  near _ x t γ y j := x.E.nearT K x.q x.c t γ y j

/-- The numbers of the plot `p`. -/
def siteAt (p : Plot) : Site := siteOf p.fx p.dom p.fx.sd.χ.toList

end RangeLIS.Curve.Little
