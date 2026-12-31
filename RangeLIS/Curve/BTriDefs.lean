import RangeLIS.Curve.BHighDefs
import RangeLIS.BelowHalf.RouteShelf

/-!
# B4, a small triangle: the programs (definitions only)

**Paper:** `lem:small`, `lem:small-lists`.

Source: B4 "Immediate small triangles".  Statements: `BStatements.lean`.

| text | here |
|---|---|
| "Use the dyadic tree of paper 2, terms, stopping with at most `S` birth points, and use B2 with `V=S` at each crossing." | `partS M ⌊S/M⌋ S`: `M` bins of width `⌊S/M⌋`, so the threshold is `V = M ⌊S/M⌋`, `S - M < V ≤ S`; the cutoff is `S` |
| "All these structures and the T3 raw endpoint selectors at birth fit the stated setup charge." | `triBuildT`; `Lay.fix` in each high layer; `Tri.birth`, the transfer with its description of T1 |
| "≲ S per event" | `triEventT`: only the terms that see the height |
| "At retirement an additional T3 selector and T1 index cost `≲ 1+m+Q_s`, by (11)." | `triEndT` |
| "Direct reads of ordinary scores and every high leg remain available at all dates." | `Tri.readT`, `High.leg … .now` |

**Difference.**  The threshold is `M ⌊S/M⌋` and not `S`, so that all bins have the same integer width.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open RangeLIS.BelowHalf (Term Part partS incidentS findS)
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.BelowHalf.Route (Shelf)

variable {σs σl : Type}

/-- A term through its life. -/
inductive Cell (σs σl : Type) where
  | ord (o : Ordi σs)
  | high (c : High σl)

/-- **A small triangle through its life.**  `s₀`: the date of its birth; `part`: its terms with their birth points; `cells`: their versions; `pts`: the present points; `birth`: the transfer at the birth with its description. -/
structure Tri (σs σl : Type) where
  s₀ : ℕ
  part : BelowHalf.Part
  cells : Table (Cell σs σl)
  pts : Shelf
  birth : Transfer × List Rect

/-- All terms of the tree. -/
def itemsT : BelowHalf.Part → List Item → Steps (List Item)
  | .leaf e, L => do tick; return e :: L
  | .node _ es A B, L => do
    tick
    let l ← itemsT B L
    let r ← itemsT A l
    appendL es r

def cellBuildT (K : Kit σs σl) (q : Site) (s₀ : ℕ) (e : Item) : Steps (Cell σs σl) := do
  if e.term.kind.isHigh then
    let c ← highBuildT K q s₀ e
    return .high c
  else
    let o ← ordBuildT K q s₀ e
    return .ord o

def cellsBuildT (K : Kit σs σl) (q : Site) (s₀ : ℕ) : List Item → Table (Cell σs σl) → Steps (Table (Cell σs σl))
  | [], T => do tick; return T
  | e :: es, T => do
    tick
    let c ← cellBuildT K q s₀ e
    let T' ← T.put e.id c
    cellsBuildT K q s₀ es T'

/-- **The birth** at the date `s₀` with the points `Z`. -/
def triBuildT (K : Kit σs σl) (q : Site) (s₀ : ℕ) (Z : List Point) : Steps (Tri σs σl) := do
  let p ← partS q.M q.quota q.S ((q.e - q.d).toNat + 1) q.d q.e 0 Z
  let es ← itemsT p.1 []
  let T ← Table.start 0 (p.2 : ℤ)
  let C ← cellsBuildT K q s₀ es T
  let P ← Shelf.fill q.a q.b Z
  let B ← triangleT Z q.b q.d q.e
  return ⟨s₀, p.1, C, P, B⟩

def cellEventT (K : Kit σs σl) (q : Site) (s : ℕ) (up : Bool) (z : Point) : Cell σs σl → Steps (Cell σs σl)
  | .ord o => do
    let o' ← ordEventT K q s up z o
    return .ord o'
  | .high c => do
    let c' ← highEventT K q s up z c
    return .high c'

def cellsEventT (K : Kit σs σl) (q : Site) (s : ℕ) (up : Bool) (z : Point) : List Item → Table (Cell σs σl) → Steps (Table (Cell σs σl))
  | [], T => do tick; return T
  | e :: es, T => do
    tick
    let c ← T.get e.id
    match c with
    | none => cellsEventT K q s up z es T
    | some c => do
      let c' ← cellEventT K q s up z c
      let T' ← T.put e.id c'
      cellsEventT K q s up z es T'

/-- **One event** in the slab with a height of the triangle; `s`: the date after it. -/
def triEventT (K : Kit σs σl) (q : Site) (s : ℕ) (up : Bool) (z : Point) (D : Tri σs σl) : Steps (Tri σs σl) := do
  let es ← incidentS z.2 D.part
  let C ← cellsEventT K q s up z es D.cells
  let P ← D.pts.put z up
  return ⟨D.s₀, D.part, C, P, D.birth⟩

/-- The points `Z` of a list at the terms of the tree that see them. -/
def spreadT : BelowHalf.Part → List Point → List (Item × List Point) → Steps (List (Item × List Point))
  | .leaf e, Z, L => do tick; return (e, Z) :: L
  | .node c es A B, Z, L => do
    tick
    let below ← filterL (fun z : Point => decide (z.2 ≤ c - 1)) Z
    let above ← filterL (fun z : Point => decide (c < z.2)) Z
    let l ← spreadT B above L
    let r ← spreadT A below l
    let t ← traverseL (fun e : Item => do
      let Y ← filterL (fun z : Point => decide (e.term.l < z.2 ∧ z.2 ≤ e.term.w)) Z
      return (e, Y)) es
    appendL t r

/-- What is added at the retirement: the transfer with its description, the index of the whole life, and for each high term the solvers of T3 of its layers. -/
structure Closed where
  last : Transfer × List Rect
  index : RectIndex
  fix : Table (List Fixed)

def closeT (q : Site) (C : Table (Cell σs σl)) : List (Item × List Point) → Table (List Fixed) → Steps (Table (List Fixed))
  | [], T => do tick; return T
  | e :: L, T => do
    tick
    let c ← C.get e.1.id
    match c with
    | some (.high c) => do
      let F ← highRetireT q c e.2
      let T' ← T.put e.1.id F
      closeT q C L T'
    | _ => closeT q C L T

/-- **The retirement.** -/
def triEndT (q : Site) (D : Tri σs σl) : Steps Closed := do
  let Y ← Shelf.list D.pts
  let B ← triangleT Y q.b q.d q.e
  let I ← changeT q.d q.e B.2 D.birth.2
  let L ← spreadT D.part Y []
  let T ← Table.start D.cells.lo D.cells.hi
  let F ← closeT q D.cells L T
  return ⟨B, I, F⟩

/-- **The direct read of an ordinary score** at any date of the life; `none` for a pair of a high term. -/
def Tri.readT (K : Kit σs σl) (q : Site) (D : Tri σs σl) (s : ℕ) (x j : ℤ) : Steps (Option ℤ) := do
  let e ← findS x j D.part
  match e with
  | none => return none
  | some e => do
    let c ← D.cells.get e.id
    match c with
    | some (.ord o) => do
      let v ← o.readT K q s x j
      return some v
    | _ => return none

/-- The number of terms and of the pivots of all layers, repeats included. -/
def Cell.weight : Cell σs σl → ℕ
  | .ord _ => 1
  | .high c => 1 + (c.lays.map fun l => 1 + l.ps.size).sum

/-- The cell of a term. -/
def Tri.cell (D : Tri σs σl) (e : Item) : Option (Cell σs σl) := (D.cells.get e.id).val

/-- "The number of terms and the total pivot occurrences". -/
def Tri.weight (D : Tri σs σl) : ℕ := (D.part.entries.map fun e => ((D.cell e).map Cell.weight).getD 1).sum

end RangeLIS.Curve.Little
