import RangeLIS.PaperText.KTermOps

/-!
# The small piece of the text, 2: a version of an input (programs, definitions only)

a section of an earlier version of the text, from "For one input" to the end.  **Text and program**, for the operations of `lem:piece`:

| Sentence of a section of an earlier version of the text | Program |
|---|---|
| (a) "The *version* of an input is a search tree over those terms that have been changed since the birth, by an event or by a change of this input, with the versions of its live maxima there, together with a store for `ω_i` itself" | `NameT`, `nameT` |
| "If a term is not in the tree, its live maxima are started when we need them" | `termOfT` |
| "Let `s∘` be the first start of the term that it uses; if there is none, the term is ignored." | `termOfT` |
| (e) "A height `z` is an end of `Õ(1)` terms … So `g_i(z)` is the largest maximum of these terms." "we add `ω_i(s∘)` when a value is read" | `askT`, `askOneT` |
| (d) "All other terms have `y₁` or `y₂+1` among their starts … the weights change by `τ` on a part of the rows, if `s∘ ∉ [y₁,y₂]`. If `s∘ ∈ [y₁,y₂]`, they change by `-τ` on the rows outside `[y₁,y₂]`, which are the rows above `y₂`." | `shiftOneT`, `shiftAllT` |
| "the interval on which `g_i` changes is found by binary search with (e), in the higher one of the two versions" | `shiftT` (`gains`) |
| (c) "In each changed term we carry out the change of the live maxima" | `repairAllT` |
| `Ties(η)` with `[z₁,z₂] := J_η` | `seekS`, `tieT`, `around` |
| "the union of the results is `J`, and it is an interval, from the least to the greatest column that was found" | `uniteT` |
| (c) "A ticket is *applied* to one input" | `ticketT` |
| (a), (b), (f) | `build`, `edit`, `raw` of the library |

`pieceT K`: all operations.  `K`: the short transfers and the legs of `lem:general` (`innerK` for the text).
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece
open RangeLIS.Steps WaveLIS RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel

variable {σs σl : Type}

/-- **A version of the input `i`**: `lo = l_i`, the store `b` for `ω_i`, and the search tree `t` over the terms that have been changed since the birth. -/
structure NameT where
  i : ℤ
  lo : ℤ
  b : Vec
  t : Table TermVerT

/-- The values of the store at birth: `ω_i` itself. -/
def NameT.cold (I : Ink) (v : NameT) : Cold := .points (I.wt v.i)

/-- **The first version.**  "At birth the tree is empty." -/
def nameT (q : Spot) (I : Ink) (s : Inst σs σl) (i : ℤ) : Steps NameT := do
  let lo ← I.low i
  let b ← Vec.start lo q.b
  let t ← Table.start s.birth.lo s.birth.hi
  return ⟨i, lo, b, t⟩

/-- An input in a term: the structures of the term at birth and now, and the live maxima of the input. -/
structure ViewT (σs σl : Type) where
  B : Birth σs σl
  G : TermGeo σs σl
  N : TermVerT

/-- "If a term is not in the tree, its live maxima are started when we need them."  `none`: "Let `s∘` be the first start of the term that it uses; if there is none, the term is ignored." -/
def termOfT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : NameT) (e : Entry) : Steps (Option (ViewT σs σl)) := do
  tick
  if e.term.h < max v.lo e.term.l then return none
  else
    let B ← s.birth.get e.id
    let G ← geoAt s g e.id
    let o ← v.t.get e.id
    match B, G, o with
    | some B, some G, some N => return some ⟨B, G, N⟩
    | some B, some G, none => do
      let c ← I.wt v.i (max v.lo e.term.l)
      let o ← makeTermT K q I e.term B v.i c
      return o.map fun N => ⟨B, G, N⟩
    | _, _, _ => return none

/-- `V_η(j)` with its least and greatest best row, if `j` is an end of the term `e` with a feasible row.  "we add `ω_i(s∘)` when a value is read." -/
def askOneT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : NameT) (j : ℤ) (e : Entry) : Steps (Option (ℤ × ℤ × ℤ)) := do
  tick
  if max v.lo e.term.l ≤ min e.term.h j ∧ e.term.v ≤ j ∧ j ≤ e.term.w then
    let o ← termOfT K q I s g v e
    match o with
    | none => return none
    | some V => do
      let r ← askTermT K q I e.term V.B V.G V.N j
      let c ← v.b.get (v.cold I) (max v.lo e.term.l)
      return r.map fun r => (r.1 + c, r.2)
  else return none

/-- **Reading**, (e).  "A height `z` is an end of `Õ(1)` terms …  So `g_i(z)` is the largest maximum of these terms", with the least and the greatest best row. -/
def askT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : NameT) (j : ℤ) : Steps (ℤ × ℤ × ℤ) := do
  let es ← nearS j s.p
  let l ← traverseL (askOneT K q I s g v j) es
  let r ← bestOf l
  return r.getD (0, 0, 0)

/-- One term in a change of the input on `[c,d]`; `y = c` or `y = d+1` is among its starts and is not the first one that is used.  "the weights change by `τ` on a part of the rows, if `s∘ ∉ [y₁,y₂]`. If `s∘ ∈ [y₁,y₂]`, they change by `-τ` on the rows
outside `[y₁,y₂]`, which are the rows above `y₂`." -/
def shiftOneT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : NameT) (up : Bool) (c d : ℤ) (y : ℤ) (e : Entry) (T : Table TermVerT) :
    Steps (Table TermVerT) := do
  let f := max v.lo e.term.l
  if e.term.l ≤ y ∧ y ≤ e.term.h ∧ f < y ∧ (y = c ∨ c ≤ f) then
    let o ← termOfT K q I s g v e
    match o with
    | none => return T
    | some V => do
      let N ← if y = c then weightTermT K q I e.term V.B V.G V.N up c d else weightTermT K q I e.term V.B V.G V.N (!up) y e.term.h
      T.put e.id N
  else return T

/-- The terms of a list, one after the other. -/
def shiftAllT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : NameT) (up : Bool) (c d y : ℤ) : List Entry → Table TermVerT → Steps (Table TermVerT)
  | [], T => do tick; return T
  | e :: es, T => do
    tick
    let T' ← shiftOneT K q I s g v up c d y e T
    shiftAllT K q I s g v up c d y es T'

/-- **A change of the input**, (d): `±1` on `[c,d]`.  "By `lem:change` the interval on which `g_i` changes is found by binary search with (e), in the higher one of the two versions." -/
def shiftT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : NameT) (up : Bool) (c d : ℤ) : Steps (NameT × (ℤ × ℤ)) := do
  if c ≤ d then
    let es ← nearS c s.p
    let T ← shiftAllT K q I s g v up c d c es v.t
    let es ← nearS (d + 1) s.p
    let T ← shiftAllT K q I s g v up c d (d + 1) es T
    let b ← v.b.add (v.cold I) c d (sign up)
    let v' : NameT := ⟨v.i, v.lo, b, T⟩
    let J ← gains v.lo q.b (fun j => do let r ← askT K q I s g (if up then v' else v) j; return r.2) fun _ => return (c, d + 1)
    return (v', J)
  else return (v, (1, 0))

/-- "In each changed term we carry out the change of the live maxima."  Returned: the new tree, and each changed term `η` with `J_η`. -/
def repairAllT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (t : Ticket σs σl) (v : NameT) :
    List (Entry × TermEdit) → Table TermVerT → Steps (Table TermVerT × List (Entry × (ℤ × ℤ)))
  | [], T => do tick; return (T, [])
  | x :: xs, T => do
    tick
    let o ← termOfT K q I s t.g v x.1
    let G' ← geoAt s t.g' x.1.id
    match o, G' with
    | some V, some G' => do
      let r ← repairT K q I x.1.term V.B V.G G' V.N t.up x.2
      let T' ← T.put x.1.id r.1
      let l ← repairAllT K q I s t v xs T'
      return (l.1, (x.1, r.2) :: l.2)
    | _, _ => repairAllT K q I s t v xs T

/-- "compare `V_η(z)` with `g_i(z)`; let `s` be the least best row of `g_i` at `z`": is there a tie at `j`, and `s`. -/
def tieT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : NameT) (e : Entry) (j : ℤ) : Steps (Bool × ℤ) := do
  let r ← askOneT K q I s g v j e
  let w ← askT K q I s g v j
  return (match r with | none => false | some r => decide (r.1 = w.1), w.2.1)

/-- **The union of the results of `Ties(η)`** over the changed terms.  For one term `x = (η, J_η)`: "`[z₁,z₂] := J_η`; while `z₁ ≤ z₂`: …" is `seekS`, which returns a tie or `none`; "return the interval of ties around `z` in `J_η`, with both ends found by binary
search" is `around`.  `v`, `g`: "all values and best rows in the lower state".  "it is an interval, from the least to the greatest column that was found". -/
def uniteT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : NameT) : List (Entry × (ℤ × ℤ)) → Steps (ℤ × ℤ)
  | [] => do tick; return (1, 0)
  | x :: xs => do
    tick
    let r ← uniteT K q I s g v xs
    let o ← seekS (tieT K q I s g v x.1) (max v.lo x.1.term.l) x.2.1 (x.2.2 + 1)
    match o with
    | none => return r
    | some m => do
      let J ← around x.2.1 x.2.2 m fun j => do let y ← tieT K q I s g v x.1 j; return y.1
      return if r.1 ≤ r.2 then (min r.1 J.1, max r.2 J.2) else J

/-- **A ticket is applied to one input**, (c).  "All values and best rows in the lower state, that is, before the event if `c*` appears and after it if `c*` disappears." -/
def ticketT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (t : Ticket σs σl) (v : NameT) : Steps (NameT × (ℤ × ℤ)) := do
  let r ← repairAllT K q I s t v t.ts v.t
  let v' : NameT := ⟨v.i, v.lo, v.b, r.1⟩
  let J ← if t.up then uniteT K q I s t.g v r.2 else uniteT K q I s t.g' v' r.2
  return (v', J)

/-- **The small piece of the text**, `lem:piece`: its operations in the form that the routes use. -/
def pieceT (K : Piece.Inner σs σl) : PieceOps (Inst σs σl) (Geo σs σl) (Ticket σs σl) NameT where
  build := build K
  name := nameT
  raw := raw K
  edit := edit K
  apply := ticketT K
  shift := shiftT K
  ask := askT K

end RangeLIS.PaperText.Below
