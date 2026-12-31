import RangeLIS.Short.LeafAcc

/-!
# Leaf units, part 2: the program

**Paper (short proof):** `lem:small`, `lem:prices`, `sec:sizes`; long proof: `lem:small-lists`.

| words of the text | here |
|---|---|
| "a leaf unit has at most `S²` points … the terms of paper 2 (`lem:small`), leaves, low rectangles and high terms; scores are direct at all dates" | `St.tri`: `triBuildT`, `triEventT` of `Curve/B*.lean` |
| "an event changes only the terms that see its height" | `gapsT`: the changes of these terms are pushed to `St.gaps` |
| "the terms that an event has concerned since the last save" | `St.marks` |
| `finish`, `renew` | `closesT`; `renew` takes the empty table of the birth again (`gaps₀`), so it costs nothing |
| view: terms by ends and by sites | `nearS` of paper 2, one path of the height tree |
| "for the cold start …" | `Info.rows`, `Info.size`, `Info.points`, made at the birth; the terms never change |

The program has the numbers of a small part as a parameter (`leafOf`), so that the test can use small numbers; `leaf` is the program of the contract.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve (Entry sortT)
open RangeLIS.Curve.Little (Kit Site Ordi High Cell Tri Item Lay triBuildT triEventT itemsT)
open RangeLIS.BelowHalf (nearS incidentS)
open RangeLIS.BelowHalf.Store (Table)

variable {σs σl : Type}

/-! ### The state -/

/-- The changes of a term since the last save. -/
inductive Gap
  | ord (a : Acc)
  | high (l : List (Acc × Acc))

/-- What never changes of a term. -/
structure Info where
  box : Pass.Term
  leaf : Bool
  rows : List ℤ
  size : ℕ
  points : ℕ

structure St (σs σl : Type) where
  q : Site
  u : ℕ
  now : ℕ
  tri : Tri σs σl
  ids : List ℕ
  info : Array Info
  gaps₀ : Table Gap
  gaps : Table Gap
  marks : List ℕ

/-! ### The birth -/

/-- All pivots of all layers. -/
def pivotsT : List Lay → Steps ℕ
  | [] => do tick; return 0
  | l :: B => do
    tick
    let r ← pivotsT B
    return l.ps.size + r

/-- The sites `x` such that `x + 1` is the height of a point, and the last site. -/
def rowsT (l h : ℤ) (Z : List WaveLIS.Point) : Steps (List ℤ) := do
  let xs ← mapL (fun c : WaveLIS.Point => c.2 - 1) Z
  let ys ← filterL (fun x : ℤ => decide (l ≤ x ∧ x < h)) xs
  let s ← sortT (fun x y : ℤ => decide (x ≤ y)) ys
  appendL s [h]

def cellPivotsT : Option (Cell σs σl) → Steps ℕ
  | some (.high c) => pivotsT c.lays
  | _ => return 0

def infoT (D : Tri σs σl) (e : Item) : Steps Info := do
  let rows ← rowsT e.term.l e.term.h e.pts
  let m ← lenL e.pts
  let c ← D.cells.get e.id
  let w ← cellPivotsT c
  return ⟨⟨e.term.l, e.term.h, e.term.v, e.term.w⟩, decide (e.term.kind = .leaf), rows, 1 + w, m⟩

def birthT (K : Kit σs σl) (site : Given → Site) (G : Given) : Steps (St σs σl) := do
  let ws ← mapL id G.sd.χ.toList
  let q := { site G with ws := ws }
  let D ← triBuildT K q G.I.D₀ G.Z
  let es ← itemsT D.part []
  let is ← traverseL (infoT D) es
  let A ← toArrayL is
  let ids ← mapL (fun e : Item => e.id) es
  let N ← lenL es
  let T ← Table.start 0 (N : ℤ)
  return ⟨q, G.I.D₀, G.I.D₀, D, ids, A, T, T, []⟩

/-! ### Events and saves -/

/-- The accumulators of the layers; there are none before the first event. -/
def highGapT (c : High σl) : Option Gap → Steps (List (Acc × Acc))
  | some (.high l) => return l
  | _ => mapL (fun _ : Lay => (Acc.none, Acc.none)) c.lays

def ordGap : Option Gap → Acc
  | some (.ord a) => a
  | _ => Acc.none

def highGap : Option Gap → List (Acc × Acc)
  | some (.high l) => l
  | _ => []

/-- The change of one term that sees the event; `old`: the terms before it, `new`: after it. -/
def gapT (K : Kit σs σl) (q : Site) (up : Bool) (z : WaveLIS.Point) (old new : Table (Cell σs σl)) (j : ℕ) (g : Option Gap) : Steps Gap := do
  let c ← new.get j
  match c with
  | some (.high c) => do
    let v ← c.log.top
    let l₀ ← highGapT c g
    let l ← laysPushT c.t c.lays (v.getD []) l₀
    return .high l
  | _ => do
    let c ← old.get j
    match c with
    | some (.ord o) => do
      let rs ← cutsT K q o up z
      let a ← (ordGap g).push o.t.l o.t.h o.t.v o.t.w rs
      return .ord a
    | _ => return .ord Acc.none

/-- All terms that see the event. -/
def gapsT (K : Kit σs σl) (q : Site) (up : Bool) (z : WaveLIS.Point) (old new : Table (Cell σs σl)) : List Item → Table Gap × List ℕ → Steps (Table Gap × List ℕ)
  | [], T => do tick; return T
  | e :: es, T => do
    tick
    let g ← T.1.get e.id
    let g' ← gapT K q up z old new e.id g
    let T' ← T.1.put e.id g'
    gapsT K q up z old new es (T', if g.isNone then e.id :: T.2 else T.2)

def closeT (cells : Table (Cell σs σl)) (j : ℕ) : Gap → Steps Gap
  | .ord a => do
    let c ← cells.get j
    match c with
    | some (.ord o) => do
      let a' ← a.close o.t.l o.t.h o.t.v o.t.w
      return .ord a'
    | _ => return .ord a
  | .high l => do
    let c ← cells.get j
    match c with
    | some (.high c) => do
      let l' ← laysCloseT c.t c.lays l
      return .high l'
    | _ => return .high l

/-- `finish`: the marked terms. -/
def closesT (cells : Table (Cell σs σl)) : List ℕ → Table Gap → Steps (Table Gap)
  | [], T => do tick; return T
  | j :: js, T => do
    tick
    let g ← T.get j
    match g with
    | none => closesT cells js T
    | some g => do
      let g' ← closeT cells j g
      let T' ← T.put j g'
      closesT cells js T'

def St.act (K : Kit σs σl) (s : St σs σl) (D : ℕ) : Cmd → Steps (St σs σl)
  | .event v => do
    let t ← triEventT K s.q D v.ins v.c s.tri
    let es ← incidentS v.c.2 s.tri.part
    let g ← gapsT K s.q v.ins v.c s.tri.cells t.cells es (s.gaps, s.marks)
    return { s with now := D, tri := t, gaps := g.1, marks := g.2 }
  | .finish => do
    let g ← closesT s.tri.cells s.marks s.gaps
    return { s with now := D, gaps := g }
  | .renew => return { s with u := D, now := D, gaps := s.gaps₀, marks := [] }

/-! ### The view -/

/-- A score of an ordinary term at the date `s`, extended (eq:steep). -/
def ordRead (K : Kit σs σl) (q : Site) (o : Ordi σs) (s : ℕ) : Entry := fun x z => if x ≤ z then o.readT K q s x z else return -q.L * (x - z)

/-- The layer number `γ`; its pivots get the numbers `1 … W`. -/
def layerOf (K : Kit σs σl) (q : Site) (c : High σl) (u now γ : ℕ) (l : Lay) (a : Acc × Acc) : LayerView :=
  let L := c.stand K q γ l
  ⟨l.ps, sideOf (fun x p => L.rA u x (p - 1)) (fun x p => L.rA now x (p - 1)) a.1, sideOf (fun p z => L.rC u (p - 1) z) (fun p z => L.rC now (p - 1) z) a.2⟩

def layersT (K : Kit σs σl) (q : Site) (c : High σl) (u now : ℕ) : ℕ → List Lay → List (Acc × Acc) → Steps (List LayerView)
  | _, [], _ => do tick; return []
  | γ, l :: B, G => do
    tick
    let r ← layersT K q c u now (γ + 1) B G.tail
    return layerOf K q c u now γ l (G.headD (Acc.none, Acc.none)) :: r

def St.term (K : Kit σs σl) (s : St σs σl) (j : ℕ) : Steps (Option TermView) := do
  tick
  match s.info[j]? with
  | none => return none
  | some i => do
    let c ← s.tri.cells.get j
    let g ← s.gaps.get j
    match c with
    | none => return none
    | some (.ord o) => return some ⟨i.box, i.leaf, .ord (sideOf (ordRead K s.q o s.u) (ordRead K s.q o s.now) (ordGap g)), i.rows, i.size, i.points⟩
    | some (.high c) => do
      let ls ← layersT K s.q c s.u s.now 0 c.lays (highGap g)
      return some ⟨i.box, i.leaf, .high ls, i.rows, i.size, i.points⟩

/-- The terms on the path to the height `y` that pass a test. -/
def St.pick (s : St σs σl) (y : ℤ) (f : Item → Bool) : Steps (List ℕ) := do
  let es ← nearS y s.tri.part
  let r ← filterL f es
  mapL (fun e : Item => e.id) r

def St.view (K : Kit σs σl) (s : St σs σl) : GView where
  all := return s.ids
  term := s.term K
  ends z := s.pick z fun e => decide (e.term.v ≤ z ∧ z ≤ e.term.w)
  sites x := s.pick x fun e => decide (e.term.l ≤ x ∧ x ≤ e.term.h)
  marked := return s.marks
  legs := idleSide

/-- **A leaf unit** with the numbers `site`. -/
def leafOf (K : Kit σs σl) (site : Given → Site) : GMaker where
  State := St σs σl
  birth := birthT K site
  act s D c := do
    let s' ← s.act K D c
    return (s', [])
  view := St.view K

/-- The numbers: `n` is larger than the grid, so that the words are at most `n`; the slope is `Ω`. -/
def siteOf (G : Given) : Site where
  n := 12 * G.sd.n + G.sd.χ.size
  S := G.N.S
  M := Curve.Sample.bins G.sd.n
  ws := G.sd.χ.toList
  a := G.I.a
  b := G.I.b
  d := G.I.d
  e := G.I.e
  L := Om G.sd.n
  η := PaperText.Below.bits G.sd.n ^ 3
  deep := DynLIS.CubeOuter.lg (G.I.b - G.I.a).toNat
  span := DynLIS.CubeOuter.lg (G.I.e - G.I.d).toNat

/-- **The leaf unit of the contract.** -/
def leaf : GMaker := leafOf PaperText.Below.innerT siteOf

end RangeLIS.Short.Leaf
