import RangeLIS.Curve.BDefs
import RangeLIS.Curve.RBirthDefs

/-!
# B4, one high cell of a small triangle: the programs (definitions only)

**Paper:** `lem:small`, `lem:small-lists`.

Source: B4, second half.  Statements: `BStatements.lean`.

| text | here |
|---|---|
| "For high layers use part (b) with `k` the least nonnegative integer for which `Λ ≤ 800·2^k S`" | `highBuildT`: `layersS` of paper 2 gives `Λ` and the drawn layers, `climb` finds `k`, `K.legs` is part (b) |
| "The lemma takes the pivots at their **birth** and permits all later vacancies" | `Lay.ps`, fixed |
| "At every such event it gives the signed interval changes for each pivot on both legs" | `LayVer.VA`, `LayVer.VC`, in the form that R5 (`refitT`) takes |
| "Form the R1 indices of R5 for that one event" | `LayVer.A`, `LayVer.C` |
| "and install the edge solvers of T2 at that date" | `LayVer.t₀₀ … t₁₁`, by `edgeTreeT` of T2, for the four ends |
| "the T3 raw endpoint selectors at birth"; "At retirement an additional T3 selector" | `Lay.fix`, `highRetireT`, both by `fixedT` of T3 |
| "Here the leg adoption is immediate. T2 with `H = P_C = 1` uses the direct entries on either side of one event and its signed indices. Ages of zero are free." | `High.stand`: the layer as T2 wants it (`StandLayer`); every event is an adoption, `near` looks at one index or at none |

**All draws stand.**  An empty layer is replaced by a copy of the first layer that is not empty (`fullT`); so there is exactly one layer for each draw, and no more of them miss a pair.
**The legs** are those with the steep extension of H (`extA`, `extC`, slope `Site.L`), as in R5 and T2.
**What is paid.**  The readers `rA`, `rC` find the version and the layer in it at every call.  The field `tree` of `StandLayer` has no steps: `High.ver` is its value.  T2 asks `find s` before it uses the tree of `s` (`Edge.lineT`), so `High.leg` makes `find` walk to the layer as well: it does all that `tree` does.  The layers are an array; `lays` is its list, for the statements and for the programs that pass through all of it.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open RangeLIS.BelowHalf (Term layersS)
open RangeLIS.BelowHalf.Piece (winOf rects rectOne rectTwo climb)
open RangeLIS.BelowHalf.Sel (Tree)
open DynLIS.CubeBlock.K3 (first last)

variable {σs σl : Type}

/-- **What does not change in a layer**: its pivots by increasing height, the first pivots not below `min X`, `max X`, the last ones not above `min Z`, `max Z`, and the solver of T3 for the birth. -/
structure Lay where
  ps : Array Point
  x₀ : ℤ
  x₁ : ℤ
  z₀ : ℤ
  z₁ : ℤ
  fix : Fixed

/-- The number of the last pivot. -/
def Lay.last (l : Lay) : ℤ := (l.ps.size : ℤ) - 1

/-- The height of a pivot. -/
def Lay.ht (l : Lay) (p : ℤ) : ℤ := (l.ps.getD p.toNat (0, 0)).2

def Lay.htT (l : Lay) (p : ℤ) : Steps ℤ := do tick; return l.ht p

def Lay.end_ (l : Lay) (a s : Bool) : ℤ := if a then (if s then l.z₁ else l.z₀) else if s then l.x₁ else l.x₀

/-- **One layer after one event**: the state of the legs, the changes of both legs as intervals for each pivot with their R1 indices (none at the birth), and the trees of T2. -/
structure LayVer (σl : Type) where
  st : σl
  VA : List Shift
  VC : List Shift
  A : Option RectIndex
  C : Option RectIndex
  t₀₀ : Tree
  t₀₁ : Tree
  t₁₀ : Tree
  t₁₁ : Tree

def LayVer.tree (v : LayVer σl) (a s : Bool) : Tree := if a then (if s then v.t₁₁ else v.t₁₀) else if s then v.t₀₁ else v.t₀₀

/-- A high cell through its life. -/
structure High (σl : Type) where
  t : Term
  arr : Array Lay
  log : Log (List (LayVer σl))

/-- The layers in their order, for a pass over all of them. -/
def High.lays (c : High σl) : List Lay := c.arr.toList

/-- One layer: one read of the array. -/
def High.layT (c : High σl) (γ : ℕ) : Steps (Option Lay) := do tick; return c.arr[γ]?

theorem High.arr_at (c : High σl) (γ : ℕ) : c.arr[γ]? = c.lays[γ]? := Array.getElem?_toList.symm

/-- The starts and the terminals of a term. -/
def boxOf (t : Term) : Box := ⟨t.l, t.h, t.v, t.w⟩

/-- The readers of both legs of a state, extended. -/
def readA (K : Kit σs σl) (q : Site) (l : Lay) (st : σl) : Entry := extA (fun x p => (K.legs q.spot).readF st p.toNat x) l.htT q.L

def readC (K : Kit σs σl) (q : Site) (l : Lay) (st : σl) : Entry := extC (fun p j => (K.legs q.spot).readB st p.toNat j) l.htT q.L

/-- The tree of T2 for one end: as `StandLayer.fromStart` (`a = false`) and `StandLayer.fromEnd` ask for it. -/
def edgeOf (K : Kit σs σl) (q : Site) (t : Term) (l : Lay) (st : σl) (a s : Bool) : Steps Tree :=
  if a then edgeTreeT (-l.end_ true s) (-0) (-t.h) (-t.l) (fun p => readC K q l st (-p) (ends (boxOf t) true s)) fun p x => readA K q l st (-x) (-p)
  else edgeTreeT (l.end_ false s) l.last t.v t.w (fun p => readA K q l st (ends (boxOf t) false s) p) (readC K q l st)

/-- A version from its state and the changes. -/
def layVerT (K : Kit σs σl) (q : Site) (t : Term) (l : Lay) (st : σl) (VA VC : List Shift) (A C : Option RectIndex) : Steps (LayVer σl) := do
  let a ← edgeOf K q t l st false false
  let b ← edgeOf K q t l st false true
  let c ← edgeOf K q t l st true false
  let d ← edgeOf K q t l st true true
  return ⟨st, VA, VC, A, C, a, b, c, d⟩

/-- One layer `P` at the birth. -/
def layBuildT (K : Kit σs σl) (q : Site) (e : Item) (k : ℕ) (P : List Point) : Steps (Lay × LayVer σl) := do
  let ps ← toArrayL P
  let t := e.term
  let h : ℤ → ℤ := fun p => (ps.getD p.toNat (0, 0)).2
  let x₀ ← first 0 ((ps.size : ℤ) - 1) fun p => return decide (t.l ≤ h p)
  let x₁ ← first 0 ((ps.size : ℤ) - 1) fun p => return decide (t.h ≤ h p)
  let z₀ ← last 0 ((ps.size : ℤ) - 1) fun p => return decide (h p ≤ t.v)
  let z₁ ← last 0 ((ps.size : ℤ) - 1) fun p => return decide (h p ≤ t.w)
  let F ← fixedT q.a q.b t.l t.w t.l t.h t.v t.w e.pts P
  let st ← (K.legs q.spot).build (winOf t k) e.pts P
  let l : Lay := ⟨ps, x₀, x₁, z₀, z₁, F⟩
  let v ← layVerT K q t l st [] [] none none
  return (l, v)

/-- An empty layer is replaced by the first one that is not empty. -/
def fullT (Ps : List (List Point)) : Steps (List (List Point)) := do
  let r ← filterL (fun P => !P.isEmpty) Ps
  mapL (fun P => if P.isEmpty then r.headD [] else P) Ps

/-- **The birth of a high cell** at the date `s₀`. -/
def highBuildT (K : Kit σs σl) (q : Site) (s₀ : ℕ) (e : Item) : Steps (High σl) := do
  let r ← layersS q.M q.ws e.pts
  let k ← climb r.1 r.1 (800 * q.S) 0
  let Ps ← fullT r.2
  let l ← traverseL (layBuildT K q e k) Ps
  let a ← mapL Prod.fst l
  let b ← mapL Prod.snd l
  let L ← Log.start q.n s₀ b
  let A ← toArrayL a
  return ⟨e.term, A, L⟩

/-- The rectangles of R1 for the changes of the first leg, `(pivot, first start, last start, ±1)`. -/
def rectsA (V : List Shift) : Steps (List Rect) := mapL (fun v : Shift => ((⟨v.2.1, v.2.2.1, v.1, v.1⟩, v.2.2.2) : Rect)) V

/-- Those of the second leg, `(pivot, first terminal, last terminal, ±1)`. -/
def rectsC (V : List Shift) : Steps (List Rect) := mapL (fun v : Shift => ((⟨v.1, v.1, v.2.1, v.2.2.1⟩, v.2.2.2) : Rect)) V

/-- One layer at an event on the span. -/
def layEventT (K : Kit σs σl) (q : Site) (t : Term) (up : Bool) (z : Point) (l : Lay) (v : LayVer σl) : Steps (LayVer σl) := do
  let r ← (K.legs q.spot).event v.st z up
  let A ← rects (fun p o => return rectOne t l.ps p o) 0 r.2.2
  let C ← rects (fun p o => return rectTwo t l.ps p o) 0 r.2.2
  let VA ← mapL (fun R : BelowHalf.Store.Rect => ((R.u, R.a, R.b - 1, BelowHalf.Dual.sign up) : Shift)) A
  let VC ← mapL (fun R : BelowHalf.Store.Rect => ((R.a, R.u, R.v - 1, BelowHalf.Dual.sign up) : Shift)) C
  let RA ← rectsA VA
  let RC ← rectsC VC
  let IA ← rectsT t.l t.h 0 l.last RA
  let IC ← rectsT 0 l.last t.v t.w RC
  layVerT K q t l r.2.1 VA VC (some IA) (some IC)

def laysEventT (K : Kit σs σl) (q : Site) (t : Term) (up : Bool) (z : Point) : List Lay → List (LayVer σl) → Steps (List (LayVer σl))
  | l :: B, v :: V => do
    tick
    let v' ← layEventT K q t up z l v
    let r ← laysEventT K q t up z B V
    return v' :: r
  | _, _ => do tick; return []

/-- **One event on the span of a high cell**; `s`: the date after it. -/
def highEventT (K : Kit σs σl) (q : Site) (s : ℕ) (up : Bool) (z : Point) (c : High σl) : Steps (High σl) := do
  let v ← c.log.top
  match v with
  | none => return c
  | some v => do
    let v' ← laysEventT K q c.t up z c.lays v
    let L ← c.log.push s v'
    return ⟨c.t, c.arr, L⟩

/-- **The retirement**: the solvers of T3 for the points `Y` of the span at the last date. -/
def highRetireT (q : Site) (c : High σl) (Y : List Point) : Steps (List Fixed) :=
  traverseL (fun l : Lay => fixedT q.a q.b c.t.l c.t.w c.t.l c.t.h c.t.v c.t.w Y l.ps.toList) c.lays

/-! ### The cell as T2 wants it -/

/-- Layer number `γ` of a version. -/
def nthT {α : Type} : List α → ℕ → Steps (Option α)
  | [], _ => do tick; return none
  | x :: _, 0 => do tick; return some x
  | _ :: L, γ + 1 => do tick; nthT L γ

/-- Layer number `γ` in the version number `i`. -/
def High.verT (c : High σl) (i γ : ℕ) : Steps (Option (LayVer σl)) := do
  let v ← c.log.get i
  match v with
  | none => do tick; return none
  | some v => nthT v.2 γ

/-- The layer as of the date `s`: every reader walks to it. -/
def High.seekT (c : High σl) (s γ : ℕ) : Steps (Option (LayVer σl)) := do
  let i ← c.log.find s
  c.verT i γ

/-- Its value, for the statements; no program uses it. -/
def High.ver (c : High σl) (s γ : ℕ) : Option (LayVer σl) := (c.log.peek s).bind fun v => v[γ]?

/-- One leg (`two`: the second one) of layer `γ`: every event is an adoption.  `find` walks to the layer too, for `High.stand`. -/
def High.leg (K : Kit σs σl) (q : Site) (c : High σl) (γ : ℕ) (l : Lay) (two : Bool) : Adopted :=
  let index : ℕ → BoxTest := fun i b => do
    let v ← c.verT (i + 1) γ
    match v.bind fun v => if two then v.C else v.A with
    | none => return none
    | some I => I.testT b
  { find := fun s => do
      let i ← c.log.find s
      let _ ← c.verT i γ
      return i
    date := fun i => do
      let v ← c.log.get i
      return (v.map Prod.fst).getD 0
    index := index
    now := fun s L => do
      let i ← c.log.find s
      let v ← c.verT i γ
      match v with
      | none => return []
      | some v => traverseL (fun x : ℤ × ℤ => (if two then readC K q l v.st else readA K q l v.st) x.1 x.2) L
    near := fun u t L => do
      let i ← c.log.find u
      let j ← c.log.find t
      if j ≤ i then mapL (fun _ => some 0) L else (sumScreen [index i]).test L }

/-- **Layer `γ` through its life, for T2.** -/
def High.stand (K : Kit σs σl) (q : Site) (c : High σl) (γ : ℕ) (l : Lay) : StandLayer where
  p₀ := 0
  p₁ := l.last
  d := q.span
  A := c.leg K q γ l false
  C := c.leg K q γ l true
  rA s x p := do
    let v ← c.seekT s γ
    match v with
    | some v => readA K q l v.st x p
    | none => return 0
  rC s p j := do
    let v ← c.seekT s γ
    match v with
    | some v => readC K q l v.st p j
    | none => return 0
  end_ := l.end_
  tree a s v := do
    let o ← c.seekT v γ
    return match o with | some u => u.tree a s | none => .one 0 0
  id := γ

/-- All layers, for a pass over the whole list: who asks for one of them takes it with a pass that pays for all (`standAtT`). -/
def High.stands (K : Kit σs σl) (q : Site) (c : High σl) : List StandLayer := c.lays.mapIdx fun γ l => c.stand K q γ l

end RangeLIS.Curve.Little
