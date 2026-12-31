module

public import Tests.Lib.BelowPieceWrong
public meta import Tests.Lib.BelowPieceWrong

/-!
# Part 7, the names: operations with one defect (used by `Tests/BelowNames.lean`, `Tests/BelowNamesLong.lean`)

`name`, `ask`, `shift`, `apply` of `PieceNameDefs.lean` with a number `bug`; with 0 they are the same. `names` says what is wrong. The defects are in other places than those of `BelowPieceWrong.lean`:
the two passes of a shift, the order of the repairs, the terms that a name has not yet, the borders.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece.Off

open Steps WaveLIS Store Sel

variable {σs σl : Type}

def names : List String := ["none", "shift: no second pass", "shift: the second pass forgets the first", "shift: the second pass at d, not at d + 1", "shift: a term with both ends is changed twice",
  "shift: the first site of the name is ignored", "shift: the first weights are not changed if it begins before the name", "shift: the second pass does not turn the sign",
  "ticket: only the last repair is kept", "ticket: the repair starts from the fresh term", "ticket: the last changed output is not searched", "ticket: the first weight after a shift is forgotten in the tie search",
  "a missing term is not made", "the name begins one site late", "ask: for equal terms the sites of one", "ask: only the terms above the last site"]

def name (bug : ℕ) (q : Spot) (I : Ink) (s : Inst σs σl) (i : ℤ) : Steps Name := do
  let lo ← I.low i
  let lo := if bug = 13 ∧ lo < q.b then lo + 1 else lo
  let b ← Vec.start lo q.b
  let t ← Table.start s.birth.lo s.birth.hi
  return ⟨i, lo, b, t⟩

def termOf (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (e : Entry) : Steps (Option (View σs σl)) := do
  let o ← v.t.get e.id
  if bug = 12 ∧ o.isNone ∧ e.term.kind ≠ .leaf then return none else Piece.termOf K q I s g v e

def bestOf (bug : ℕ) (l : List (Option (ℤ × ℤ × ℤ))) : Steps (Option (ℤ × ℤ × ℤ)) :=
  if bug = 14 then return l.foldl (fun r x => match r, x with | none, x => x | r, none => r | some a, some b => if a.1 < b.1 then some b else some a) none else Piece.bestOf l

def askOne (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (j : ℤ) (e : Entry) : Steps (Option (ℤ × ℤ × ℤ)) := do
  if max v.lo e.term.l ≤ min e.term.h j ∧ e.term.v ≤ j ∧ j ≤ e.term.w then
    let o ← termOf bug K q I s g v e
    match o with
    | none => return none
    | some V => do
      let r ← askTerm K q I e.term V.B V.G V.N j
      let c ← v.b.get (v.cold I) (max v.lo e.term.l)
      return r.map fun r => (r.1 + c, r.2)
  else return none

def ask (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (j : ℤ) : Steps (ℤ × ℤ × ℤ) := do
  let es ← nearS j s.p
  let l ← traverseL (askOne bug K q I s g v j) (if bug = 15 then es.filter fun e => decide (v.lo ≤ e.term.l ∨ e.term.kind = .leaf) else es)
  let r ← bestOf bug l
  return r.getD (0, 0, 0)

def shiftOne (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (up : Bool) (c d : ℤ) (y : ℤ) (e : Entry) (T : Table TermName) :
    Steps (Table TermName) := do
  let f := if bug = 5 then e.term.l else max v.lo e.term.l
  if e.term.l ≤ y ∧ y ≤ e.term.h ∧ f < y ∧ (y = c ∨ c ≤ f ∨ bug = 4) then
    let o ← termOf bug K q I s g v e
    match o with
    | none => return T
    | some V => do
      let N ← if y = c then weightTerm K q I e.term V.B V.G V.N up c d else weightTerm K q I e.term V.B V.G V.N (if bug = 7 then up else !up) y e.term.h
      T.put e.id N
  else return T

def shiftAll (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (up : Bool) (c d y : ℤ) :
    List Entry → Table TermName → Steps (Table TermName)
  | [], T => return T
  | e :: es, T => do
    let T' ← shiftOne bug K q I s g v up c d y e T
    shiftAll bug K q I s g v up c d y es T'

def shift (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (up : Bool) (c d : ℤ) : Steps (Name × (ℤ × ℤ)) := do
  if c ≤ d then
    let es ← nearS c s.p
    let T ← shiftAll bug K q I s g v up c d c es v.t
    let y := if bug = 3 then d else d + 1
    let es ← nearS y s.p
    let T ← if bug = 1 then pure T else shiftAll bug K q I s g v up c d y es (if bug = 2 then v.t else T)
    let b ← if bug = 6 ∧ c < v.lo then pure v.b else v.b.add (v.cold I) c d (sign up)
    let v' : Name := ⟨v.i, v.lo, b, T⟩
    let J ← gains v.lo q.b (fun j => do let r ← ask bug K q I s g (if up then v' else v) j; return r.2) fun _ => return (c, d + 1)
    return (v', J)
  else return (v, (1, 0))

def repairAll (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (t : Ticket σs σl) (v : Name) :
    List (Entry × TermEdit) → Table TermName → Steps (Table TermName × List (Entry × (ℤ × ℤ)))
  | [], T => return (T, [])
  | x :: xs, T => do
    let v₀ ← if bug = 9 then name 0 q I s v.i else pure v
    let o ← termOf bug K q I s t.g v₀ x.1
    let G' ← geoAt s t.g' x.1.id
    match o, G' with
    | some V, some G' => do
      let r ← repair K q I x.1.term V.B V.G G' V.N t.up x.2
      let T' ← (if bug = 8 then v.t else T).put x.1.id r.1
      let l ← repairAll bug K q I s t v xs T'
      return (l.1, (x.1, r.2) :: l.2)
    | _, _ => repairAll bug K q I s t v xs T

def tie (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) (e : Entry) (j : ℤ) : Steps (Bool × ℤ) := do
  let b ← if bug = 11 then Vec.start v.lo q.b else pure v.b
  let r ← askOne bug K q I s g ⟨v.i, v.lo, b, v.t⟩ j e
  let w ← ask bug K q I s g v j
  return (match r with | none => false | some r => decide (r.1 = w.1), w.2.1)

def unite (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : Name) : List (Entry × (ℤ × ℤ)) → Steps (ℤ × ℤ)
  | [] => return (1, 0)
  | x :: xs => do
    let r ← unite bug K q I s g v xs
    let hi := if bug = 10 then x.2.2 - 1 else x.2.2
    let o ← seekS (tie bug K q I s g v x.1) (max v.lo x.1.term.l) x.2.1 (hi + 1)
    match o with
    | none => return r
    | some m => do
      let J ← around x.2.1 hi m fun j => do let y ← tie bug K q I s g v x.1 j; return y.1
      return if r.1 ≤ r.2 then (min r.1 J.1, max r.2 J.2) else J

def apply (bug : ℕ) (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (t : Ticket σs σl) (v : Name) : Steps (Name × (ℤ × ℤ)) := do
  let r ← repairAll bug K q I s t v t.ts v.t
  let v' : Name := ⟨v.i, v.lo, v.b, r.1⟩
  let J ← if t.up then unite bug K q I s t.g v r.2 else unite bug K q I s t.g' v' r.2
  return (v', J)

def ops (bug : ℕ) (K : Inner σs σl) : PieceOps (Inst σs σl) (Geo σs σl) (Ticket σs σl) Name where
  build := build K
  name := name bug
  raw := raw K
  edit := edit K
  apply := apply bug K
  shift := shift bug K
  ask := ask bug K

end RangeLIS.BelowHalf.Piece.Off
