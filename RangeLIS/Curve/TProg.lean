import RangeLIS.Curve.TDefs
import RangeLIS.Charges.Static

/-!
# T5: the program that assembles two dates (definitions only)

**Paper:** `lem:dates`.

Source: T5.  `lostT Q y u t L` tests an ordered list `L` of boxes (of either date) against everything that the retired original regions have changed in `(u, t]`.

1. `logT`: "Enumerate touched generations … in `(u, t]` by the event records"; for each its closing date, if it closes by `t`.
2. "Filter and deduplicate by sorting": `uniqT`.  A generation is a **full life** (`u ≤ birth`, closes by `t`), a **first partial** life (`birth < u`, closes by `t`), a **last partial** life (`u < birth`, active at `t`), or active at both dates; the last kind gives nothing here.
3. The boxes are the leaves of one tree (`Tree`), a node has the box from the first corner of its first to the last corner of its last leaf.
   * Full life: `addFullT`, "the stored R1 signed index and list-tree bisections.  One tree serves all summands … lazy range additions … It does not require visiting each index for that summand".
   * Partial life: for each touched term `collectT` lists the boxes in its domain, `Services.back` compares "**backwards from that retirement** to `u`" (the sign is changed in `putT`), `Services.fwd` compares "**forward from birth** to `t`".
   * In both cases a box "meeting without containment" is flagged.
4. `unrollT` reads the constants, `none` is a flag.

**What is abstract** (`Services`): the event records, the terms that see a height, the closing dates, the R1 index of a completed life, and the screens of a term from the two ends of a life (T3 for a high term, the assumed screens for an ordinary term).
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps

/-- What the group has stored. -/
structure Services where
  /-- "persist the event path with its then current generation identifiers": who saw the event -/
  path : ℕ → Steps (List Gen)
  /-- "Dates of birth, retirement … are kept with the identifiers": the closing date, if it is at most `t` -/
  stop : Gen → ℕ → Steps (Option ℕ)
  /-- "lists … of touched terms per event" -/
  hit : Gen → ℤ → Steps (List Term)
  /-- "R1 on the difference of the two T1 static descriptions of the whole region", from the birth to the retirement: an exact constancy test -/
  index : Gen → Box → Steps (Option ℤ)
  /-- the screen of a term from the retirement back to a date of the life -/
  back : Gen → Term → ℕ → List Box → Steps (List (Option ℤ))
  /-- the screen of a term from the birth to a date of the life -/
  fwd : Gen → Term → ℕ → List Box → Steps (List (Option ℤ))

variable {α σ : Type}

/-! ### Lists -/

/-- One element of each class of equal keys, in a sorted list. -/
def onceT (key : α → ℕ) : List α → Steps (List α)
  | [] => do tick; return []
  | [a] => do tick; return [a]
  | a :: b :: L => do
    tick
    let r ← onceT key (b :: L)
    if key a = key b then return r else return a :: r

/-- "deduplicate by sorting". -/
def uniqT (key : α → ℕ) (L : List α) : Steps (List α) := do
  let n ← lenL L
  let S ← Charges.msortS (fun a b => decide (key a ≤ key b)) n L
  onceT key S

def foldT (f : σ → α → Steps σ) : σ → List α → Steps σ
  | s, [] => do tick; return s
  | s, a :: L => do
    tick
    let s' ← f s a
    foldT f s' L

/-- The lists `f a`, one after the other. -/
def bindT {β : Type} (f : α → Steps (List β)) : List α → Steps (List β)
  | [] => do tick; return []
  | a :: L => do
    tick
    let x ← f a
    let r ← bindT f L
    appendL x r

/-! ### The tree over the ordered boxes -/

inductive Tree where
  | leaf (b : Box) (v : Option ℤ)
  | node (hull : Box) (add : ℤ) (l r : Tree)

def Tree.box : Tree → Box
  | .leaf b _ => b
  | .node h _ _ _ => h

/-- From the first corner of `a` to the last corner of `b`. -/
def Box.span (a b : Box) : Box := ⟨a.r₁, b.r₂, a.c₁, b.c₂⟩

/-- The tree of a list that is not empty, by halving it; at the start every constant is zero. -/
def buildT : ℕ → List Box → Steps Tree
  | 0, _ => do tick; return .leaf ⟨0, 0, 0, 0⟩ none
  | d + 1, L => do
    tick
    match L with
    | [] => return .leaf ⟨0, 0, 0, 0⟩ none
    | [b] => return .leaf b (some 0)
    | b :: b' :: L' => do
      let n ← lenL (b :: b' :: L')
      let A ← takeL (n / 2) (b :: b' :: L')
      let B ← dropL (n / 2) (b :: b' :: L')
      let l ← buildT d A
      let r ← buildT d B
      return .node (l.box.span r.box) 0 l r

/-- **One full life**: `test` is the exact test of the stored index, `D` the region of the life.  A node inside `D` that is constant gets a lazy addition. -/
def addFullT (D : Box) (test : Box → Steps (Option ℤ)) : Tree → Steps Tree
  | .leaf b v => do
    tick
    if ¬ b.Meets D then return .leaf b v
    else if b.Within D then do
      let o ← test b
      match o with
      | some c => return .leaf b (v.map (· + c))
      | none => return .leaf b none
    else return .leaf b none
  | .node h a l r => do
    tick
    if ¬ h.Meets D then return .node h a l r
    else if h.Within D then do
      let o ← test h
      match o with
      | some c => return .node h (a + c) l r
      | none => do
        let l' ← addFullT D test l
        let r' ← addFullT D test r
        return .node h a l' r'
    else do
      let l' ← addFullT D test l
      let r' ← addFullT D test r
      return .node h a l' r'

/-- The boxes inside `D`, in order, in front of the list `R`. -/
def collectT (D : Box) : Tree → List Box → Steps (List Box)
  | .leaf b _, R => do
    tick
    if b.Meets D ∧ b.Within D then return b :: R else return R
  | .node h _ l r, R => do
    tick
    if h.Meets D then do
      let R' ← collectT D r R
      collectT D l R'
    else return R

/-- Adds the answers for the boxes inside `D`, with the sign `e`, and flags the boxes that meet `D` without containment.  The rest of the answers is handed back. -/
def putT (D : Box) (e : ℤ) : Tree → List (Option ℤ) → Steps (Tree × List (Option ℤ))
  | .leaf b v, R => do
    tick
    if ¬ b.Meets D then return (.leaf b v, R)
    else if b.Within D then
      match R with
      | some c :: R' => return (.leaf b (v.map (· + e * c)), R')
      | _ :: R' => return (.leaf b none, R')
      | [] => return (.leaf b none, [])
    else return (.leaf b none, R)
  | .node h a l r, R => do
    tick
    if h.Meets D then do
      let p ← putT D e l R
      let q ← putT D e r p.2
      return (.node h a p.1 q.1, q.2)
    else return (.node h a l r, R)

/-- The constants, with all lazy additions, in front of the list `R`. -/
def unrollT : ℤ → Tree → List (Option ℤ) → Steps (List (Option ℤ))
  | c, .leaf _ v, R => do tick; return v.map (· + c) :: R
  | c, .node _ a l r, R => do
    tick
    let R' ← unrollT (c + a) r R
    unrollT (c + a) l R'

/-! ### The lives between the two dates -/

/-- An event of `(u, t]` with one of the generations that saw it: the generation, its closing date if that is at most `t`, and the date of the event. -/
abbrev Record := Gen × Option ℕ × ℕ

/-- The event records of `(u, t]`. -/
def logT (Q : Services) (u t : ℕ) : Steps (List Record) :=
  bindT (fun s => do
    let gs ← Q.path s
    traverseL (fun g => do
      let v ← Q.stop g t
      return (g, v, s)) gs) (List.range' (u + 1) (t - u))

/-- "A full life": born at or after `u`, closed by `t`. -/
def isFull (u : ℕ) (a : Record) : Bool := decide (u ≤ a.1.birth) && a.2.1.isSome

/-- A first partial life (born before `u`, closed by `t`) or a last partial life (born after `u`, active at `t`). -/
def isPart (u : ℕ) (a : Record) : Bool := if a.2.1.isSome then decide (a.1.birth < u) else decide (u < a.1.birth)

/-- A touched term of a partial life; `back`: it closes by `t`. -/
structure Touched where
  g : Gen
  C : Term
  back : Bool

/-- The touched terms of the partial lives, each once. -/
def touchesT (Q : Services) (y : ℕ → ℤ) (u : ℕ) (E : List Record) : Steps (List Touched) := do
  let P ← filterL (isPart u) E
  let J ← bindT (fun a : Record => do
    let Cs ← Q.hit a.1 (y a.2.2)
    mapL (fun C => ⟨a.1, C, a.2.1.isSome⟩) Cs) P
  uniqT (fun j => j.C.name) J

/-- One touched term of a partial life. -/
def touchT (Q : Services) (u t : ℕ) (T : Tree) (j : Touched) : Steps Tree := do
  let B ← collectT j.C.dom T []
  let R ← if j.back then Q.back j.g j.C u B else Q.fwd j.g j.C t B
  let r ← putT j.C.dom (if j.back then -1 else 1) T R
  return r.1

/-- **T5.**  For each box of the list the constant of `History.lost u t`, or a flag. -/
def lostT (Q : Services) (y : ℕ → ℤ) (u t : ℕ) (L : List Box) : Steps (List (Option ℤ)) := do
  let n ← lenL L
  if n = 0 then return []
  else do
    let T ← buildT n L
    let E ← logT Q u t
    let F ← filterL (isFull u) E
    let F ← uniqT (fun a : Record => a.1.name) F
    let J ← touchesT Q y u E
    let T ← foldT (fun T (a : Record) => addFullT a.1.dom (Q.index a.1) T) T F
    let T ← foldT (touchT Q u t) T J
    unrollT 0 T []

/-! ### The list for S2 -/

/-- "Use the following list of ordinary and high cells in S2 …  For a generation alive throughout, list only its touched terms.  For every region belonging to a generation at `u` which retires by `t`, list **the whole region as one ordinary term**." -/
def changedT (Q : Services) (y : ℕ → ℤ) (u t : ℕ) : Steps (List Touched × List Gen) := do
  let E ← logT Q u t
  let S ← filterL (fun a : Record => decide (a.1.birth ≤ u) && a.2.1.isNone) E
  let J ← bindT (fun a : Record => do
    let Cs ← Q.hit a.1 (y a.2.2)
    mapL (fun C => ⟨a.1, C, false⟩) Cs) S
  let J ← uniqT (fun j => j.C.name) J
  let R ← filterL (fun a : Record => decide (a.1.birth ≤ u) && a.2.1.isSome) E
  let R ← mapL (fun a : Record => a.1) R
  let R ← uniqT Gen.name R
  return (J, R)

end RangeLIS.Curve
