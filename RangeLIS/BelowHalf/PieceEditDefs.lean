module

public import RangeLIS.BelowHalf.PieceDefs

/-!
# Part 7, a small piece: an edit of the geometry (programs, definitions only)

The data types are in `PieceDefs.lean`.

`edit` changes the index of each term that sees the point, and makes the masks of the ticket. `rectOf`, `rectOne`, `rectTwo` cut the reports of the imported indices to the orders of
the term; only rectangles that are not empty are kept.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open DynLIS.CubeOuter (Win ShortOps LegOps Band Jump)

variable {σs σl : Type}

/-! ### An edit -/

/-- The part of a report that belongs to the term, for a point at the height `y`. -/
def rectOf (t : Term) (y : ℤ) (_ : ℕ) (b : Band) : Option Rect :=
  some ⟨max t.l (b.r0.getD t.l), min (min t.h (y - 1)) b.r1 + 1, max (max t.v y) b.c0, min t.w (b.c1.getD t.w) + 1⟩

/-- The sites whose first leg to mark number `p` changes. -/
def rectOne (t : Term) (ps : Array Point) (p : ℕ) (o : Option Band × Option Jump) : Option Rect :=
  o.1.map fun b => ⟨max t.l (b.r0.getD t.l), min (min t.h (ps.getD p (0, 0)).2) b.r1 + 1, p, p + 1⟩

/-- The terminals whose second leg from mark number `p` changes. -/
def rectTwo (t : Term) (ps : Array Point) (p : ℕ) (o : Option Band × Option Jump) : Option Rect :=
  o.2.map fun J => ⟨p, p + 1, max (max t.v (ps.getD p (0, 0)).2) J.first, min (t.w + 1) (J.stop.getD (t.w + 1))⟩

/-- Which leg has changed, and where. If the first has not, it is the second, or none, with an empty mask. -/
def legEdit (n : ℕ) (t : Term) (ps : Array Point) (os : List (Option Band × Option Jump)) : Steps LegEdit := do
  let r ← rects (fun k o => return rectOne t ps k o) 0 os
  match r with
  | [] => do
    let r' ← rects (fun k o => return rectTwo t ps k o) 0 os
    let D ← Mask.build n 0 ((ps.size : ℤ) - 1) t.v t.w r'
    return .two D
  | R :: Rs => do
    let D ← Mask.build n t.l t.h 0 ((ps.size : ℤ) - 1) (R :: Rs)
    return .one D

/-- One layer: its new index and the changed leg. -/
def editLeg (K : Inner σs σl) (q : Spot) (t : Term) (z : Point) (up : Bool) (L : Option LayerSt) (s : Option σl) : Steps (Option (σl × LegEdit)) :=
  match L, s with
  | some L, some s => do
    let r ← (K.legs q).event s z up
    let D ← legEdit q.n t L.ps r.2.2
    return some (r.2.1, D)
  | _, _ => do tick; return none

/-- One term that sees the point. -/
def editTerm (K : Inner σs σl) (q : Spot) (t : Term) (z : Point) (up : Bool) (B : TermSt) (G : TermGeo σs σl) : Steps (TermGeo σs σl × TermEdit) :=
  match B, G with
  | .short _, .short s => do
    let r ← (K.shorts q).event s z up
    let rs ← rects (fun k b => return rectOf t z.2 k b) 0 r.2.2
    let D ← Mask.build q.n t.l t.h t.v t.w rs
    return (.short r.2.1, .short D)
  | .high Ls, .high Gs => do
    let l ← eachFrom (fun k => editLeg K q t z up (Ls.getD k none) (Gs.getD k none)) 0 Ls.size
    let G' ← mapL (Option.map Prod.fst) l
    let D ← mapL (Option.map Prod.snd) l
    let G' ← toArrayL G'
    let D ← toArrayL D
    return (.high G', .high D)
  | _, _ => do
    let D ← toArrayL []
    return (G, .high D)

/-- All terms of the list. `g`: the version before the edit; `g'`: the new one, as far as it is made. -/
def editAll (K : Inner σs σl) (q : Spot) (s : Inst σs σl) (g : Geo σs σl) (z : Point) (up : Bool) :
    List Entry → Geo σs σl → Steps (Geo σs σl × List (Entry × TermEdit))
  | [], g' => do tick; return (g', [])
  | e :: es, g' => do
    tick
    let G ← geoAt s g e.id
    let B ← s.birth.get e.id
    match G, B with
    | some G, some B => do
      let r ← editTerm K q e.term z up B.1 G
      let g'' ← g'.put e.id r.1
      let l ← editAll K q s g z up es g''
      return (l.1, (e, r.2) :: l.2)
    | _, _ => editAll K q s g z up es g'

/-- **The common work of an edit.** -/
def edit (K : Inner σs σl) (q : Spot) (s : Inst σs σl) (g : Geo σs σl) (z : Point) (up : Bool) : Steps (Geo σs σl × Ticket σs σl) := do
  let es ← incidentS z.2 s.p
  let r ← editAll K q s g z up es g
  return (r.1, ⟨up, g, r.1, r.2⟩)

end RangeLIS.BelowHalf.Piece
