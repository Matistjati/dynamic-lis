module

public import RangeLIS.BelowHalf.PieceSpec
public import RangeLIS.BelowHalf.SelGridDefs

/-!
# Part 7, a small piece: the geometry (programs, definitions only)

Contract: `PieceSpec.lean`. An edit is in `PieceEditDefs.lean`, the names are in `PieceTermOps.lean` and `PieceNameDefs.lean`.

**At the installation** (`build`) the pairs of heights are divided into *terms* by the partition of part 6, with cutoff and scale `T`. A leaf or a low rectangle gets a short index on
its span; a high rectangle gets, for each random word, a layer of marks with a leg index (`none` for an empty layer). Each index gets its shared selector for
all names, which reads the scores of the installation. All this is `Inst`.

**A version of the geometry** (`Geo`) is a table: the present index of each term that an edit has touched. A term that is not in the table has the index of the installation. So the first
version is the empty table.

**A ticket** (`Ticket`) has both versions, the direction, and for each touched term the directories of the changed pairs: one mask for a short index; for a layer the mask of the
*one* leg that has changed (`LegEdit`). Rows of a mask are sites (or marks), columns are marks (or terminals).

`Inner`: the imported programs, in a structure, so that tests can use others.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open DynLIS.CubeOuter (Win ShortOps LegOps Band Jump)

/-! ### Small programs -/

/-- `f k, …, f (k + d - 1)`. -/
def eachFrom {β : Type} (f : ℕ → Steps β) : ℕ → ℕ → Steps (List β)
  | _, 0 => do tick; return []
  | k, d + 1 => do
    tick
    let y ← f k
    let r ← eachFrom f (k + 1) d
    return y :: r

/-- An array of the values for `0, …, d - 1`. -/
def each {β : Type} (d : ℕ) (f : ℕ → Steps β) : Steps (Array β) := do
  let l ← eachFrom f 0 d
  toArrayL l

/-- The least `k` with `H ≤ s 2 ^ k`, if there is one below the fuel. -/
def climb (H : ℕ) : ℕ → ℕ → ℕ → Steps ℕ
  | 0, _, k => do tick; return k
  | f + 1, s, k => do
    tick
    if H ≤ s then return k else climb H f (2 * s) (k + 1)

/-- The rectangles of a list of reports that are not empty; `t` is the number of the first report. The steps of `f` are counted too. -/
def rects {α : Type} (f : ℕ → α → Steps (Option Rect)) : ℕ → List α → Steps (List Rect)
  | _, [] => do tick; return []
  | t, x :: xs => do
    tick
    let r ← rects f (t + 1) xs
    let y ← f t x
    match y with
    | none => return r
    | some R => return if R.a < R.b ∧ R.u < R.v then R :: r else r

/-! ### What is stored -/

/-- The imported programs. -/
structure Inner (σs σl : Type) where
  shorts : Spot → ShortOps σs
  legs : Spot → LegOps σl

variable {σs σl : Type}

/-- The indices of one term, in one version. -/
inductive TermGeo (σs σl : Type) where
  | short (s : σs)
  | high (Ls : Array (Option σl))

/-- One layer at the installation: its marks, by increasing height, and the selectors of both stages. -/
structure LayerSt where
  ps : Array Point
  two : Two

/-- What a term has for all names. -/
inductive TermSt where
  | short (T : Tree)
  | high (Ls : Array (Option LayerSt))

/-- What is fixed at the installation: the partition; for each term the selectors and the first indices. -/
structure Inst (σs σl : Type) where
  p : Part
  birth : Table (TermSt × TermGeo σs σl)

abbrev Geo (σs σl : Type) := Table (TermGeo σs σl)

/-- The leg of a layer that an edit changes, with its mask. -/
inductive LegEdit where
  | one (D : Mask)
  | two (D : Mask)

inductive TermEdit where
  | short (D : Mask)
  | high (Ls : Array (Option LegEdit))

structure Ticket (σs σl : Type) where
  up : Bool
  g : Geo σs σl
  g' : Geo σs σl
  ts : List (Entry × TermEdit)

/-! ### Readers -/

/-- The window of a term, at the scale `k`. -/
def winOf (t : Term) (k : ℕ) : Win := ⟨some t.l, some t.w, k⟩

/-- The short index of a term; there is one in every case that occurs. -/
def TermGeo.eyeS (K : Inner σs σl) (q : Spot) (G : TermGeo σs σl) (z x : ℤ) : Steps ℤ :=
  match G with
  | .short s => (K.shorts q).read s z x
  | .high _ => return 0

/-- The first leg of layer `k`: from the site `z` to the mark `p`. -/
def TermGeo.eyeA (K : Inner σs σl) (q : Spot) (G : TermGeo σs σl) (k : ℕ) (z p : ℤ) : Steps ℤ :=
  match G with
  | .short _ => return 0
  | .high Ls => match Ls[k]? with
    | some (some s) => (K.legs q).readF s p.toNat z
    | _ => return 0

/-- The second leg: from the mark `p` to the terminal `x`. -/
def TermGeo.eyeB (K : Inner σs σl) (q : Spot) (G : TermGeo σs σl) (k : ℕ) (p x : ℤ) : Steps ℤ :=
  match G with
  | .short _ => return 0
  | .high Ls => match Ls[k]? with
    | some (some s) => (K.legs q).readB s p.toNat x
    | _ => return 0

/-- The present indices of the term with number `id`. -/
def geoAt (s : Inst σs σl) (g : Geo σs σl) (id : ℕ) : Steps (Option (TermGeo σs σl)) := do
  let o ← g.get id
  match o with
  | some G => return some G
  | none => do
    let o ← s.birth.get id
    return o.map Prod.snd

/-! ### The orders of a term, and its selectors -/

/-- Names, sites and terminals of a term. -/
def Spot.frame (q : Spot) (t : Term) : Frame := ⟨q.n0, q.n1, t.l, t.h, t.w⟩

/-- Names, sites, the `r` marks of a layer, and terminals. -/
def Spot.frame2 (q : Spot) (t : Term) (r : ℕ) : Frame2 := ⟨q.n0, q.n1, t.l, t.h, 0, (r : ℤ) - 1, t.w⟩

/-- The readers of a short term, from the inputs and the index `G` of the installation. -/
def srcS (K : Inner σs σl) (q : Spot) (I : Ink) (t : Term) (G : TermGeo σs σl) : Src := shortSrc I.wt I.low (G.eyeS K q) t.v

/-- The readers of layer `k`. -/
def srcL (K : Inner σs σl) (q : Spot) (I : Ink) (t : Term) (G : TermGeo σs σl) (k : ℕ) (ps : Array Point) : Layer :=
  legSrc I.wt I.low (G.eyeA K q k) (G.eyeB K q k) (fun p => return (ps.getD p.toNat (0, 0)).2) 0 ((ps.size : ℤ) - 1) t.v

/-! ### The installation -/

/-- The index of one layer; nothing for a layer without marks. -/
def buildLeg (K : Inner σs σl) (q : Spot) (e : Entry) (k : ℕ) (ps : List Point) : Steps (Option σl) :=
  match ps with
  | [] => do tick; return none
  | _ :: _ => do
    let s ← (K.legs q).build (winOf e.term k) e.pts ps
    return some s

/-- The selectors of layer `k`. -/
def buildSel (K : Inner σs σl) (q : Spot) (I : Ink) (e : Entry) (G : TermGeo σs σl) (Ps : Array (List Point)) (k : ℕ) : Steps (Option LayerSt) :=
  match Ps.getD k [] with
  | [] => do tick; return none
  | p :: l => do
    let ps ← toArrayL (p :: l)
    let two ← buildLegs (srcL K q I e.term G k ps) (q.frame2 e.term ps.size) e.pts
    return some ⟨ps, two⟩

/-- Indices and selectors of one term. -/
def make (K : Inner σs σl) (q : Spot) (I : Ink) (d : ℕ) (e : Entry) : Steps (TermSt × TermGeo σs σl) := do
  if e.term.kind.isHigh then
    let r ← layersS q.B q.ws e.pts
    let k ← climb r.1 r.1 (800 * q.T) 0
    let l ← traverseL (buildLeg K q e k) r.2
    let G ← toArrayL l
    let Ps ← toArrayL r.2
    let S ← each d (buildSel K q I e (.high G) Ps)
    return (.high S, .high G)
  else
    let s ← (K.shorts q).build (winOf e.term 0) e.pts
    let T ← buildShort (srcS K q I e.term (.short s)) (q.frame e.term) e.pts
    return (.short T, .short s)

/-- Enter all terms of a list. -/
def fill {α : Type} (f : Entry → Steps α) : List Entry → Table α → Steps (Table α)
  | [], A => do tick; return A
  | e :: es, A => do
    tick
    let x ← f e
    let A' ← A.put e.id x
    fill f es A'

def fillAll {α : Type} (f : Entry → Steps α) : Part → Table α → Steps (Table α)
  | .leaf e, A => do tick; fill f [e] A
  | .node _ es L R, A => do
    tick
    let A₁ ← fill f es A
    let A₂ ← fillAll f L A₁
    fillAll f R A₂

/-- **The installation.** -/
def build (K : Inner σs σl) (q : Spot) (I : Ink) (Z : List Point) : Steps (Inst σs σl × Geo σs σl) := do
  let r ← partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z
  let d ← lenL q.ws
  let A ← Table.start 0 (r.2 : ℤ)
  let B ← fillAll (make K q I d) r.1 A
  let g ← Table.start 0 (r.2 : ℤ)
  return (⟨r.1, B⟩, g)

/-! ### A pair without a name -/

/-- The best of a list. -/
def top : List (Option ℤ) → Steps (Option ℤ)
  | [] => do tick; return none
  | x :: xs => do
    tick
    let r ← top xs
    return match x, r with
      | none, r => r
      | x, none => x
      | some x, some y => some (max x y)

/-- The best way from `i` to `j` through a mark of layer `k`. -/
def scan (K : Inner σs σl) (q : Spot) (G : TermGeo σs σl) (i j : ℤ) (k : ℕ) (L : Option LayerSt) : Steps (Option ℤ) :=
  match L with
  | none => do tick; return none
  | some L => do
    let l ← eachFrom (fun p => do
      let y := (L.ps.getD p (0, 0)).2
      if i ≤ y ∧ y ≤ j then
        let u ← G.eyeA K q k i p
        let v ← G.eyeB K q k p j
        return some (u + v)
      else return none) 0 L.ps.size
    top l

/-- **`H(i, j)`.** -/
def raw (K : Inner σs σl) (q : Spot) (s : Inst σs σl) (g : Geo σs σl) (i j : ℤ) : Steps ℤ := do
  let o ← findS i j s.p
  match o with
  | none => return 0
  | some e => do
    let G ← geoAt s g e.id
    let B ← s.birth.get e.id
    match G, B with
    | some G, some (.short _, _) => G.eyeS K q i j
    | some G, some (.high Ls, _) => do
      let l ← eachFrom (fun k => scan K q G i j k (Ls.getD k none)) 0 Ls.size
      let r ← top l
      return r.getD 0
    | _, _ => return 0

end RangeLIS.BelowHalf.Piece
