module

public import RangeLIS.BelowHalf.PieceTermOps

/-!
# Part 7, a small piece: the names (programs, definitions only)

Contract: `PieceSpec.lean`. One name in one term is in `PieceTermOps.lean`.

**A name** (`Name`): its input, and a table with those terms that have changed since the installation. A term that is not there is made when it is needed (`termOf`); this
costs one direct step, so the installation of a name is direct.

* `ask`: the best of all terms that have the terminal, with the extreme sites.
* `shift`: only terms with a site on each side of an end of the interval change. If the first site gets the change, the *other* sites get the opposite one. The changed outputs
  come from the extreme sites of the higher state (`Store.gains`).
* `apply`: the touched terms are repaired one by one (`repair`). Then, for the state **without** the point, the ties between the term and the whole are searched inside its changed
  outputs (`seekS`, `Store.around`); the union over the terms is the answer.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel

variable {σs σl : Type}

/-! ### Names -/

/-- `lo` is the first site of the name in the piece. -/
structure Name where
  i : ℤ
  lo : ℤ
  b : Vec
  t : Table TermName

def Name.cold (I : Ink) (v : Name) : Cold := .points (I.wt v.i)

/-- **The first version of a name.** -/
def name (q : Spot) (I : Ink) (s : Inst σs σl) (i : ℤ) : Steps Name := do
  let lo ← I.low i
  let b ← Vec.start lo q.b
  let t ← Table.start s.birth.lo s.birth.hi
  return ⟨i, lo, b, t⟩

/-- What a name needs to use a term: the first site, the data of the installation, the present indices, and its own state. -/
structure View (σs σl : Type) where
  B : Birth σs σl
  G : TermGeo σs σl
  N : TermName

/-- The state of a term of the name; `none` if the name has no site there. -/
def termOf (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (e : Entry) : Steps (Option (View σs σl)) := do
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
      let o ← makeTerm K q I e.term B v.i c
      return o.map fun N => ⟨B, G, N⟩
    | _, _, _ => return none

/-- The offer of one term at the terminal `j`. -/
def askOne (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (j : ℤ) (e : Entry) : Steps (Option (ℤ × ℤ × ℤ)) := do
  tick
  if max v.lo e.term.l ≤ min e.term.h j ∧ e.term.v ≤ j ∧ j ≤ e.term.w then
    let o ← termOf K q I s g v e
    match o with
    | none => return none
    | some V => do
      let r ← askTerm K q I e.term V.B V.G V.N j
      let c ← v.b.get (v.cold I) (max v.lo e.term.l)
      return r.map fun r => (r.1 + c, r.2)
  else return none

/-- **The output at `j`, with the extreme sites.** -/
def ask (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (j : ℤ) : Steps (ℤ × ℤ × ℤ) := do
  let es ← nearS j s.p
  let l ← traverseL (askOne K q I s g v j) es
  let r ← bestOf l
  return r.getD (0, 0, 0)

/-! ### An edit of the input -/

/-- One term near an end of the interval `c … d` of the sites. `y` is the site after the end; only terms with a site on both sides of it change. -/
def shiftOne (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (up : Bool) (c d : ℤ) (y : ℤ) (e : Entry) (T : Table TermName) :
    Steps (Table TermName) := do
  let f := max v.lo e.term.l
  if e.term.l ≤ y ∧ y ≤ e.term.h ∧ f < y ∧ (y = c ∨ c ≤ f) then
    let o ← termOf K q I s g v e
    match o with
    | none => return T
    | some V => do
      let N ← if y = c then weightTerm K q I e.term V.B V.G V.N up c d else weightTerm K q I e.term V.B V.G V.N (!up) y e.term.h
      T.put e.id N
  else return T

def shiftAll (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (up : Bool) (c d y : ℤ) : List Entry → Table TermName → Steps (Table TermName)
  | [], T => do tick; return T
  | e :: es, T => do
    tick
    let T' ← shiftOne K q I s g v up c d y e T
    shiftAll K q I s g v up c d y es T'

/-- **One more or one less on the sites `c … d`**, and the outputs that change. -/
def shift (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (up : Bool) (c d : ℤ) : Steps (Name × (ℤ × ℤ)) := do
  if c ≤ d then
    let es ← nearS c s.p
    let T ← shiftAll K q I s g v up c d c es v.t
    let es ← nearS (d + 1) s.p
    let T ← shiftAll K q I s g v up c d (d + 1) es T
    let b ← v.b.add (v.cold I) c d (sign up)
    let v' : Name := ⟨v.i, v.lo, b, T⟩
    let J ← gains v.lo q.b (fun j => do let r ← ask K q I s g (if up then v' else v) j; return r.2) fun _ => return (c, d + 1)
    return (v', J)
  else return (v, (1, 0))

/-! ### A ticket -/

/-- Repair the touched terms of the list. Returned: the new table, and the changed outputs of each term. -/
def repairAll (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (t : Ticket σs σl) (v : Name) :
    List (Entry × TermEdit) → Table TermName → Steps (Table TermName × List (Entry × (ℤ × ℤ)))
  | [], T => do tick; return (T, [])
  | x :: xs, T => do
    tick
    let o ← termOf K q I s t.g v x.1
    let G' ← geoAt s t.g' x.1.id
    match o, G' with
    | some V, some G' => do
      let r ← repair K q I x.1.term V.B V.G G' V.N t.up x.2
      let T' ← T.put x.1.id r.1
      let l ← repairAll K q I s t v xs T'
      return (l.1, (x.1, r.2) :: l.2)
    | _, _ => repairAll K q I s t v xs T

/-- The bisection on `a ≤ x < c`. `test x`: is there a tie at `x`, and some best site of the whole. -/
def seekS (test : ℤ → Steps (Bool × ℤ)) (f a c : ℤ) : Steps (Option ℤ) := do
  tick
  if h : a < c then
    let r ← test ((a + c) / 2)
    if r.1 then return some ((a + c) / 2)
    else if r.2 < f then seekS test f ((a + c) / 2 + 1) c else seekS test f a ((a + c) / 2)
  else return none
termination_by (c - a).toNat
decreasing_by all_goals omega

/-- Does the term attain the output at `j`? Also the first best site of the whole. -/
def tie (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (e : Entry) (j : ℤ) : Steps (Bool × ℤ) := do
  let r ← askOne K q I s g v j e
  let w ← ask K q I s g v j
  return (match r with | none => false | some r => decide (r.1 = w.1), w.2.1)

/-- The hull of the intervals where a term changes and ties. `v`, `g` are the state without the point. -/
def unite (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) : List (Entry × (ℤ × ℤ)) → Steps (ℤ × ℤ)
  | [] => do tick; return (1, 0)
  | x :: xs => do
    tick
    let r ← unite K q I s g v xs
    let o ← seekS (tie K q I s g v x.1) (max v.lo x.1.term.l) x.2.1 (x.2.2 + 1)
    match o with
    | none => return r
    | some m => do
      let J ← around x.2.1 x.2.2 m fun j => do let y ← tie K q I s g v x.1 j; return y.1
      return if r.1 ≤ r.2 then (min r.1 J.1, max r.2 J.2) else J

/-- **A ticket for one name**, and the outputs that change. -/
def apply (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (t : Ticket σs σl) (v : Name) : Steps (Name × (ℤ × ℤ)) := do
  let r ← repairAll K q I s t v t.ts v.t
  let v' : Name := ⟨v.i, v.lo, v.b, r.1⟩
  let J ← if t.up then unite K q I s t.g v r.2 else unite K q I s t.g' v' r.2
  return (v', J)

/-- **The piece.** -/
def pieceOps (K : Inner σs σl) : PieceOps (Inst σs σl) (Geo σs σl) (Ticket σs σl) Name where
  build := build K
  name := name
  raw := raw K
  edit := edit K
  apply := apply K
  shift := shift K
  ask := ask K

end RangeLIS.BelowHalf.Piece
