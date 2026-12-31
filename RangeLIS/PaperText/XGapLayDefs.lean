import RangeLIS.GapDefs

/-!
# A list of places in an array with gaps (definitions only)

The list has at most `n` places; each place has a value or is empty.  It lies in the library's array with gaps (`RangeLIS/GapDefs.lean`): `slotN n ≤ 12 n` slots, a tree over them, and an insertion that finds no room spreads a part of the list evenly again.  Layout, insertion, deletion, search and the
amortisation are the library's, unchanged.  What is new:

* **A place can be empty**, and it keeps its number in the list.  The library's tree stores integers and never compares them, so it stores a code for the content of a place (`code`, `decode`).  An empty place and a gap give the same cell, `none`.
* **`set`**: a new content for a place (`none` empties it), without moving anything: one cell changes (`setLay`).

`editG` is one operation: the new layout, and the list of the assignments to cells ("every move is an assignment").  `readM` says what they are for the array of cells.  Nothing here speaks of queries: any structure for an array under assignments can be put on it.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap SqrtIndel

/-! ### The list and its operations -/

/-- Operations on a list; places are numbered from 0.  `ins i c`: a new place with content `c` in front of the place `i`, or at the end.  `del i`: the place `i` goes away, and the later ones move up.  `set i c`: the place `i` gets the content `c`; `set i none` empties it. -/
inductive Edit where
  | ins (i : ℕ) (c : Option ℤ)
  | del (i : ℕ)
  | set (i : ℕ) (c : Option ℤ)

/-- The list after an operation.  An insertion into a full list (`n` places), an insertion behind the end (`i` greater than the length), and `del` or `set` at a place that does not exist change nothing.  This is part of what the operations mean, and the structure does it; it is not a hypothesis: the theorems
allow every operation at every time. -/
def Edit.after (n : ℕ) (xs : Arr) : Edit → Arr
  | .ins i c => if xs.length < n then xs.insertIdx i c else xs
  | .del i => xs.eraseIdx i
  | .set i c => xs.set i c

/-! ### The code of a place -/

/-- The content of a place as an integer. -/
def code : Option ℤ → ℤ
  | none => 0
  | some v => if 0 ≤ v then v + 1 else v

def decode (x : ℤ) : Option ℤ := if x = 0 then none else if 0 < x then some (x - 1) else some x

/-- The cell for a slot: `none` is a gap. -/
def cell (c : Option ℤ) : Option ℤ := c.bind decode

/-! ### One operation -/

/-- Replace the element number `i` of a list. -/
def setL (y : ℤ) : ℕ → List ℤ → Steps (List ℤ)
  | _, [] => do tick; return []
  | 0, _ :: l => do tick; return y :: l
  | i + 1, z :: l => do tick; let r ← setL y i l; return z :: r

/-- Replace the element number `i` of a tree with `w` leaves, the first slot being `off`: the new tree, and the slot. -/
def setLay (s : ℕ) (y : ℤ) : ℕ → ℕ → ℕ → Lay → Steps (Lay × ℕ)
  | _, off, i, .leaf m xs => do
    tick
    let xs' ← setL y i xs
    return (.leaf m xs', off + i)
  | w, off, i, .node m l r => do
    tick
    if i < l.cnt then
      let A ← setLay s y (w / 2) off i l
      return (.node m A.1 r, A.2)
    else
      let A ← setLay s y (w / 2) (off + s * (w / 2)) (i - l.cnt) r
      return (.node m l A.1, A.2)

/-- **One operation**: the new layout, and the changes of slots, in order. -/
def editG (G : GapSt) : Edit → Steps (GapSt × Moves)
  | .ins i c => do tick; gapStep G (.ins i (code c))
  | .del i => do tick; gapStep G (.del i)
  | .set i c => do
    tick
    if i < G.lay.cnt then
      let A ← setLay G.s (code c) G.w 0 i G.lay
      return (⟨G.n, G.s, G.H, G.w, A.1⟩, [(A.2, some (code c))])
    else return (G, [])

/-- The list `xs` in its slots, for lists with at most `n` places. -/
def startG (n : ℕ) (xs : Arr) : Steps GapSt := do
  tick
  let ys ← mapL code xs
  gapStart n ys

/-- All cells, for the preprocessing of the structure for arrays. -/
def cellsG (G : GapSt) : Steps Arr := do
  tick
  let a ← cellsLay G.s G.lay []
  mapL cell a

/-- A change of a slot as an assignment to the cell. -/
def readM (m : ℕ × Option ℤ) : ℕ × Option ℤ := (m.1, cell m.2)

end RangeLIS.PaperText.XGap
