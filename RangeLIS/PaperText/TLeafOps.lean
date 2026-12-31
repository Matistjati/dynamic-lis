import RangeLIS.BelowHalf.PieceDefs
import RangeLIS.BelowHalf.RouteShelf
import RangeLIS.PaperText.QOps
import RangeLIS.PaperText.PSpec

/-!
# A leaf of the outer partition when `S` is a free number (programs only)

Text: `lem:one-level` and its proof, for a leaf of the outer partition. The quotations are from an earlier draft of paper 2; there `lem:pick` is Lemma 2, and `lem:one-level` is in §3.
"Use §3 on this slab and height range, rebuilding after every `S` local events. The proof of §3 with `P=V=S` needs only `O(S²)` points at each local birth and at most `S` events thereafter. … They use the actual point list maintained by slot, with no scan of empty slots."

| text | here |
|---|---|
| "At its birth use paper 2, Terms, with `P=V=S`" | `partS q.B S S` in `nestNew` |
| "In a leaf or low rectangle use paper 2, Short transfers and legs, part (a), for the span with parameter `S`." | `NodeQ.short`, `K.shorts q` |
| "A layer consists of all points of one such rank, replaced by the empty layer if there are more than `256m/Λ`." | `layersS q.B q.ws` in `nodeNew` |
| "For each nonempty one keep both legs by paper 2, Short transfers and legs, part (b), with the least integer `j≥0` such that `Λ≤800·2^j S`." | `RowQ.leg`, `K.legs q`, `climb` |
| "Install Lemma 2 with `H=2Λ` and `D=⌈Λ/S⌉`." | `RowQ.pick`, any `PickOps`; the program does not need the number `H=2Λ` |
| "Only incident events can affect a term." | `nestEdit` changes only the terms of `incidentS` |
| "Return the maximum over the `Q` lists and zero" | `rowsAsk` |
| "The term of a query is found in `Õ(1)` time." | `findS` in `nestAsk` |

An empty layer is left out: it gives no value.  `K` are the structures of `lem:general` (`innerT` in the end), `O` is the selector of one layer (`PSpec.lean`); both are free here.  The number `S` is `env.R` (`QSizes.lean`), and `q.T` in a `Spot`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Store
open WaveLIS (Point)
open RangeLIS.BelowHalf.Route (Shelf)
open RangeLIS.BelowHalf.Piece (Spot winOf climb fillAll)
open RangeLIS.BelowHalf.Frame (Env TermOps)

variable {σs σl τ : Type}

/-! ### One rectangle or leaf of the inner partition -/

/-- One sampled layer: the legs of its pivots, and its selector. -/
structure RowQ (σl τ : Type) where
  leg : σl
  pick : τ

/-- The structure of one term: a short transfer, or the period `D` and the layers that are not empty. -/
inductive NodeQ (σs σl τ : Type) where
  | short (s : σs)
  | high (D : ℕ) (Ls : List (RowQ σl τ))

/-- The rectangle of a term, with its period, for the selector. -/
def boxQ (q : Spot) (t : BelowHalf.Term) (D : ℕ) : PickBox := ⟨t.l, t.h, t.v, t.w, D, q.n⟩

/-- The readers of the two legs. -/
def rowLegs (K : BelowHalf.Piece.Inner σs σl) (q : Spot) : PickLegs σl := ⟨(K.legs q).readF, (K.legs q).readB⟩

variable (K : BelowHalf.Piece.Inner σs σl) (O : PickOps σl τ)

/-- "For each nonempty one keep both legs …", then "Install Lemma 2". -/
def rowNew (q : Spot) (e : Entry) (k D : ℕ) (ps : List Point) : Steps (RowQ σl τ) := do
  let s ← (K.legs q).build (winOf e.term k) e.pts ps
  let x ← O.build (boxQ q e.term D) (rowLegs K q) ps s
  return ⟨s, x⟩

/-- All sampled layers. -/
def rowsNew (q : Spot) (e : Entry) (k D : ℕ) : List (List Point) → Steps (List (RowQ σl τ))
  | [] => do tick; return []
  | ps :: Ps => do
    tick
    let r ← rowsNew q e k D Ps
    match ps with
    | [] => return r
    | _ :: _ => do
      let x ← rowNew K O q e k D ps
      return x :: r

/-- `D = ⌈Λ/S⌉`. -/
def periodQ (L S : ℕ) : ℕ := (L + (S - 1)) / S

/-- The structure of one term, from the points of its span. -/
def nodeNew (q : Spot) (e : Entry) : Steps (NodeQ σs σl τ) := do
  if e.term.kind.isHigh then
    let r ← layersS q.B q.ws e.pts
    let k ← climb r.1 r.1 (800 * q.T) 0
    let D := periodQ r.1 q.T
    let Ls ← rowsNew K O q e k D r.2
    return .high D Ls
  else
    let s ← (K.shorts q).build (winOf e.term 0) e.pts
    return .short s

/-- An event in the span, for one layer: the legs, then the selector, which gets the report of the legs ("It supplies exactly the current reads and intervals of Lemma 2."). -/
def rowEdit (q : Spot) (b : PickBox) (z : Point) (up : Bool) (x : RowQ σl τ) : Steps (RowQ σl τ) := do
  let r ← (K.legs q).event x.leg z up
  let y ← O.event b (rowLegs K q) x.pick r.2.1 r.2.2
  return ⟨r.2.1, y⟩

def rowsEdit (q : Spot) (b : PickBox) (z : Point) (up : Bool) : List (RowQ σl τ) → Steps (List (RowQ σl τ))
  | [] => do tick; return []
  | x :: xs => do
    tick
    let y ← rowEdit K O q b z up x
    let r ← rowsEdit q b z up xs
    return y :: r

/-- An event in the span of the term. -/
def nodeEdit (q : Spot) (t : BelowHalf.Term) (z : Point) (up : Bool) : NodeQ σs σl τ → Steps (NodeQ σs σl τ)
  | .short s => do
    let r ← (K.shorts q).event s z up
    return .short r.2.1
  | .high D Ls => do
    let r ← rowsEdit K O q (boxQ q t D) z up Ls
    return .high D r

/-- "Return the maximum over the `Q` lists and zero." -/
def rowsAsk (q : Spot) (b : PickBox) (i j : ℤ) : List (RowQ σl τ) → Steps ℤ
  | [] => do tick; return 0
  | x :: xs => do
    tick
    let r ← rowsAsk q b i j xs
    let v ← O.read b (rowLegs K q) x.pick i j
    return match v with
      | none => r
      | some w => max w r

/-- A pair of the term. -/
def nodeAsk (q : Spot) (t : BelowHalf.Term) (i j : ℤ) : NodeQ σs σl τ → Steps ℤ
  | .short s => (K.shorts q).read s i j
  | .high D Ls => rowsAsk K O q (boxQ q t D) i j Ls

/-! ### The inner partition -/

/-- The inner partition, and the structure of each of its terms, by the number of the term. -/
structure NestQ (σs σl τ : Type) where
  p : Part
  nodes : Table (NodeQ σs σl τ)

/-- "At its birth use paper 2, Terms, with `P=V=S`", for the points in the slab at the build. -/
def nestNew (q : Spot) (Z : List Point) : Steps (NestQ σs σl τ) := do
  let r ← partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z
  let A ← Table.start 0 (r.2 : ℤ)
  let B ← fillAll (nodeNew K O q) r.1 A
  return ⟨r.1, B⟩

/-- The terms of a list have an event. -/
def nodesEdit (q : Spot) (z : Point) (up : Bool) : List Entry → Table (NodeQ σs σl τ) → Steps (Table (NodeQ σs σl τ))
  | [], A => do tick; return A
  | e :: es, A => do
    tick
    let o ← A.get e.id
    match o with
    | none => nodesEdit q z up es A
    | some N => do
      let N' ← nodeEdit K O q e.term z up N
      let A' ← A.put e.id N'
      nodesEdit q z up es A'

/-- An event: "each event is incident to only `Õ(1)` terms"; the other terms have no change. -/
def nestEdit (q : Spot) (x : NestQ σs σl τ) (z : Point) (up : Bool) : Steps (NestQ σs σl τ) := do
  let es ← incidentS z.2 x.p
  let A ← nodesEdit K O q z up es x.nodes
  return ⟨x.p, A⟩

/-- A query: the term of the pair, then its structure. -/
def nestAsk (q : Spot) (x : NestQ σs σl τ) (i j : ℤ) : Steps ℤ := do
  let o ← findS i j x.p
  match o with
  | none => return 0
  | some e => do
    let o ← x.nodes.get e.id
    match o with
    | none => return 0
    | some N => nodeAsk K O q e.term i j N

/-! ### The leaf -/

/-- The slab of all slots and the heights of the leaf, with `S = env.R`.  There are no names (`0 … -1`). -/
def spotQ (env : Env) (t : BelowHalf.Term) : Spot := ⟨env.X + 2 * env.n + env.R, env.R, env.B, env.ws, 0, env.X, t.l, t.w, 0, -1⟩

/-- A leaf: its slab, the inner partition, "the actual point list maintained by slot", and the number of its events since the last build. -/
structure LeafQ (σs σl τ : Type) where
  q : Spot
  x : NestQ σs σl τ
  pts : Shelf
  age : ℕ

def leafStartQ (q : Spot) (Z : List Point) : Steps (LeafQ σs σl τ) := do
  tick
  let x ← nestNew K O q Z
  let P ← Shelf.fill q.x₀ q.x₁ Z
  return ⟨q, x, P, 0⟩

/-- An event in the leaf.  After `S` events everything is built again from the points by slot. -/
def leafEventQ (y : LeafQ σs σl τ) (z : Point) (up : Bool) : Steps (LeafQ σs σl τ) := do
  tick
  let P ← y.pts.put z up
  if y.age + 1 < y.q.T then
    let x ← nestEdit K O y.q y.x z up
    return ⟨y.q, x, P, y.age + 1⟩
  else
    let Z ← P.list
    let x ← nestNew K O y.q Z
    return ⟨y.q, x, P, 0⟩

def leafAskQ (y : LeafQ σs σl τ) (i j : ℤ) : Steps ℤ := do
  tick
  nestAsk K O y.q y.x i j

/-- **The leaves**, with any structures for `lem:general` and any selector for a layer. -/
def leafQ : TermOps where
  State := LeafQ σs σl τ
  build env e := leafStartQ K O (spotQ env e.term) e.pts
  edit _ y z up := leafEventQ K O y z up
  ask _ y i j := leafAskQ K O y i j

end RangeLIS.PaperText.Below.Trade
