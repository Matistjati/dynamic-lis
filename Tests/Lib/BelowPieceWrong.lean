module

public import Tests.Lib.BelowPieceCases
public meta import Tests.Lib.BelowPieceCases

/-!
# Part 7: a piece with one defect (used by `Tests/BelowPiece.lean`; do not import elsewhere)

The programs of `PieceNameDefs.lean` with a number `bug`; with 0 they are the same. `names` says what is wrong. 7 is in the geometry: `naive` reports without the cut at the height
of the point are used as they are.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece.Wrong

open Steps WaveLIS Store Sel

variable {σs σl : Type}

def names : List String := ["none", "ties in the state with the point", "a tie counts only for the first best site of the whole", "the search goes to the other side", "one vote is enough",
  "no opposite change of the other sites", "outputs of a shift from the lower state", "short masks not cut at the height of the point", "second stage not told about the first",
  "first weight of the installation", "new matrix also as the old one", "last site from the first mark", "last term only, no union", "marks before the first one of the name",
  "only the tie that was found", "ties not asked"]

def askLayer (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (t : Term) (B G : TermGeo σs σl) (x : ℤ) (k : ℕ) (L : Option LayerSt) (C : Option (Cell × Cell)) :
    Steps (Option (ℤ × ℤ × ℤ)) :=
  match L, C with
  | some L, some C => do
    tick
    if bug = 13 ∨ C.2.x0 ≤ x then
      let r ← C.2.ask (ctxB K q I t B k L) (G.eyeB K q k) x
      let y ← C.1.ask (ctxA K q I t B k L) (G.eyeA K q k) r.2.1
      let z ← C.1.ask (ctxA K q I t B k L) (G.eyeA K q k) r.2.2
      return some (r.1, y.2.1, if bug = 11 then y.2.2 else z.2.2)
    else return none
  | _, _ => do tick; return none

def askTerm (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (t : Term) (B : Birth σs σl) (G : TermGeo σs σl) (N : TermName) (x : ℤ) : Steps (Option (ℤ × ℤ × ℤ)) :=
  match B.1, N with
  | .short T, .short C => do
    let r ← C.ask (ctxS K q I t B.2 T) (G.eyeS K q) x
    return some r
  | .high Ls, .high Cs => do
    let l ← eachFrom (fun k => askLayer bug K q I t B.2 G x k (Ls.getD k none) (Cs.getD k none)) 0 Ls.size
    bestOf l
  | _, _ => return none

def editLayer (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (t : Term) (B G G' : TermGeo σs σl) (up : Bool) (k : ℕ) (L : Option LayerSt) (C : Option (Cell × Cell))
    (D : Option LegEdit) : Steps (Option (Cell × Cell) × (ℤ × ℤ)) :=
  match L, C, D with
  | some L, some C, some (.one D) => do
    let r ← C.1.matrix (ctxA K q I t B k L) (G.eyeA K q k) (G'.eyeA K q k) up D
    let r' ← C.2.weight (ctxB K q I t B k L) (G.eyeB K q k) up r.2.1 r.2.2
    return (some (r.1, if bug = 8 then C.2 else r'.1), r'.2)
  | some L, some C, some (.two D) => do
    let r ← C.2.matrix (ctxB K q I t B k L) (G.eyeB K q k) (G'.eyeB K q k) up D
    return (some (C.1, r.1), r.2)
  | _, C, _ => do tick; return (C, (1, 0))

def mostOf (bug : ℕ) (d : ℕ) (Vs : List (ℤ × ℤ)) : List (ℤ × ℤ) → Steps (Option (ℤ × ℤ))
  | [] => do tick; return none
  | J :: Js => do
    tick
    let r ← mostOf bug d Vs Js
    if J.1 ≤ J.2 then
      let u ← count J.1 Vs
      let w ← count J.2 Vs
      let r₁ := if (if bug = 4 then 0 < u else d < 2 * u) then some (match r with | none => (J.1, J.1) | some x => (min x.1 J.1, max x.2 J.1)) else r
      return if (if bug = 4 then 0 < w else d < 2 * w) then some (match r₁ with | none => (J.2, J.2) | some x => (min x.1 J.2, max x.2 J.2)) else r₁
    else return r

def most (bug : ℕ) (Vs : List (ℤ × ℤ)) : Steps (ℤ × ℤ) := do
  let d ← lenL Vs
  let r ← mostOf bug d Vs Vs
  return r.getD (1, 0)

def repair (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (t : Term) (B : Birth σs σl) (G G' : TermGeo σs σl) (N : TermName) (up : Bool) (D : TermEdit) :
    Steps (TermName × (ℤ × ℤ)) :=
  match B.1, N, D with
  | .short T, .short C, .short D => do
    let r ← C.matrix (ctxS K q I t B.2 T) ((if bug = 10 then G' else G).eyeS K q) (G'.eyeS K q) up D
    return (.short r.1, r.2)
  | .high Ls, .high Cs, .high Ds => do
    let l ← eachFrom (fun k => editLayer bug K q I t B.2 G G' up k (Ls.getD k none) (Cs.getD k none) (Ds.getD k none)) 0 Ls.size
    let A ← mapL Prod.fst l
    let A ← toArrayL A
    let V ← mapL Prod.snd l
    let J ← most bug V
    return (.high A, J)
  | _, _, _ => return (N, (1, 0))

def askOne (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (j : ℤ) (e : Entry) : Steps (Option (ℤ × ℤ × ℤ)) := do
  tick
  if max v.lo e.term.l ≤ min e.term.h j ∧ e.term.v ≤ j ∧ j ≤ e.term.w then
    let o ← termOf K q I s g v e
    match o with
    | none => return none
    | some V => do
      let r ← askTerm bug K q I e.term V.B V.G V.N j
      let c ← if bug = 9 then I.wt v.i (max v.lo e.term.l) else v.b.get (v.cold I) (max v.lo e.term.l)
      return r.map fun r => (r.1 + c, r.2)
  else return none

def ask (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (j : ℤ) : Steps (ℤ × ℤ × ℤ) := do
  let es ← nearS j s.p
  let l ← traverseL (askOne bug K q I s g v j) es
  let r ← bestOf l
  return r.getD (0, 0, 0)

def shiftOne (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (up : Bool) (c d : ℤ) (y : ℤ) (e : Entry) (T : Table TermName) :
    Steps (Table TermName) := do
  let f := max v.lo e.term.l
  if (bug = 5 → y = c) ∧ e.term.l ≤ y ∧ y ≤ e.term.h ∧ f < y ∧ (if y = c then True else c ≤ f) then
    let o ← termOf K q I s g v e
    match o with
    | none => return T
    | some V => do
      let N ← if y = c then weightTerm K q I e.term V.B V.G V.N up c d else weightTerm K q I e.term V.B V.G V.N (!up) y e.term.h
      T.put e.id N
  else return T

def shiftAll (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (up : Bool) (c d y : ℤ) : List Entry → Table TermName → Steps (Table TermName)
  | [], T => do tick; return T
  | e :: es, T => do
    tick
    let T' ← shiftOne bug K q I s g v up c d y e T
    shiftAll bug K q I s g v up c d y es T'

def shift (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (up : Bool) (c d : ℤ) : Steps (Name × (ℤ × ℤ)) := do
  if c ≤ d then
    let es ← nearS c s.p
    let T ← shiftAll bug K q I s g v up c d c es v.t
    let es ← nearS (d + 1) s.p
    let T ← shiftAll bug K q I s g v up c d (d + 1) es T
    let b ← v.b.add (v.cold I) c d (sign up)
    let v' : Name := ⟨v.i, v.lo, b, T⟩
    let J ← gains v.lo q.b (fun j => do let r ← ask bug K q I s g (if up != decide (bug = 6) then v' else v) j; return r.2) fun _ => return (c, d + 1)
    return (v', J)
  else return (v, (1, 0))

def repairAll (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (t : Ticket σs σl) (v : Name) :
    List (Entry × TermEdit) → Table TermName → Steps (Table TermName × List (Entry × (ℤ × ℤ)))
  | [], T => do tick; return (T, [])
  | x :: xs, T => do
    tick
    let o ← termOf K q I s t.g v x.1
    let G' ← geoAt s t.g' x.1.id
    match o, G' with
    | some V, some G' => do
      let r ← repair bug K q I x.1.term V.B V.G G' V.N t.up x.2
      let T' ← T.put x.1.id r.1
      let l ← repairAll bug K q I s t v xs T'
      return (l.1, (x.1, r.2) :: l.2)
    | _, _ => repairAll bug K q I s t v xs T

def tie (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (e : Entry) (j : ℤ) : Steps (Bool × ℤ) := do
  let r ← askOne bug K q I s g v j e
  let w ← ask bug K q I s g v j
  return (match r with | none => false | some r => decide (r.1 = w.1 ∧ (bug = 2 → r.2.1 = w.2.1)), if bug = 3 then (if w.2.1 < max v.lo e.term.l then 1000 else -1000) else w.2.1)

def unite (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) : List (Entry × (ℤ × ℤ)) → Steps (ℤ × ℤ)
  | [] => do tick; return (1, 0)
  | x :: xs => do
    tick
    let r ← unite bug K q I s g v xs
    let o ← seekS (tie bug K q I s g v x.1) (max v.lo x.1.term.l) x.2.1 (x.2.2 + 1)
    match o with
    | none => return r
    | some m => do
      let J ← around x.2.1 x.2.2 m fun j => do let y ← tie bug K q I s g v x.1 j; return y.1
      let J := if bug = 14 then (m, m) else if bug = 15 then x.2 else J
      return if r.1 ≤ r.2 ∧ bug ≠ 12 then (min r.1 J.1, max r.2 J.2) else J

def apply (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (t : Ticket σs σl) (v : Name) : Steps (Name × (ℤ × ℤ)) := do
  let r ← repairAll bug K q I s t v t.ts v.t
  let v' : Name := ⟨v.i, v.lo, v.b, r.1⟩
  let J ← if t.up != decide (bug = 1) then unite bug K q I s t.g v r.2 else unite bug K q I s t.g' v' r.2
  return (v', J)

def rectOf (t : Term) (_ : ℤ) (_ : ℕ) (b : DynLIS.CubeOuter.Band) : Option Rect :=
  some ⟨max t.l (b.r0.getD t.l), min t.h b.r1 + 1, max t.v b.c0, min t.w (b.c1.getD t.w) + 1⟩

/-- The mask of each short index made again, without the cut. -/
def edit (bug : ℕ) (K : Inner σs σl) (q : Spot) (s : Inst σs σl) (g : Geo σs σl) (z : Point) (up : Bool) : Steps (Geo σs σl × Ticket σs σl) := do
  let r ← Piece.edit K q s g z up
  if bug = 7 then
    let ts ← traverseL (fun x : Entry × TermEdit => do
      let G ← geoAt s g x.1.id
      match G with
      | some (.short a) => do
        let e ← (K.shorts q).event a z up
        let rs ← rects (fun k b => return rectOf x.1.term z.2 k b) 0 e.2.2
        let D ← Mask.build q.n x.1.term.l x.1.term.h x.1.term.v x.1.term.w rs
        return (x.1, TermEdit.short D)
      | _ => return x) r.2.ts
    return (r.1, { r.2 with ts := ts })
  else return r

def ops (bug : ℕ) (K : Inner σs σl) : PieceOps (Inst σs σl) (Geo σs σl) (Ticket σs σl) Name where
  build := build K
  name := name
  raw := raw K
  edit := edit bug K
  apply := apply bug K
  shift := shift bug K
  ask := ask bug K

end RangeLIS.BelowHalf.Piece.Wrong
