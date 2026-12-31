module

public import RangeLIS.CubeOuter.Programs
public import RangeLIS.CubeBlock.StoreUnit

/-!
# Row trees: the program

A row tree answers "which row is best in column `j`", for a matrix where a later row, once it wins, keeps winning (`Staircase`). It is a
balanced binary tree over the rows. A node stores for each of the two tie rules the first column at which its right half wins; a question goes
down one path, compares `j` with these switches, and reads the matrix once, at the leaf. The tree has no values of the matrix, so it stays
right when all rows below a node change by the same amount, and after a change only the nodes with a mark strictly inside are made again.

* `ask`: one path. `join`: finds both switches of a new node by binary search over each of the given column arrays (`least`).
* `build`: halves the rows; `grow n rows` makes the tree of the first `n` rows and returns the rest, so no list is cut.
* `repair`: a node keeps the marks in its own range; without any it is returned as it is, otherwise both halves are repaired and joined.

Trees are never overwritten: the old version stays readable. Values: `TreeVal.lean`, `TreeRepair.lean`. Steps, and the theorem `treeGood`:
`TreeGood.lean`. The binary search is `CubeBlock.K3.first` (`CubeBlock/StoreUnit.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open RangeLIS RangeLIS.Steps CubeBlock

/-- `lo` and `hi` are the first and the last row below the node; `strict` is the first column where the right half is better, `weak` the first
where it is at least as good (`none`: there is no such column). -/
inductive RowTree where
  | nil
  | leaf (v : ℤ)
  | node (lo hi : ℤ) (strict weak : Option ℤ) (l r : RowTree)

namespace RowTree

def lo : RowTree → ℤ
  | nil => 0
  | leaf v => v
  | node a _ _ _ _ _ => a

def hi : RowTree → ℤ
  | nil => 0
  | leaf v => v
  | node _ b _ _ _ _ => b

end RowTree

namespace O1

/-- Is the column `j` at or after the switch? -/
def reached (s : Option ℤ) (j : ℤ) : Bool :=
  match s with
  | none => false
  | some c => decide (c ≤ j)

def ask (e : ℤ → ℤ → Steps (Option ℤ)) (tie : Bool) : RowTree → ℤ → Run (Option (ℤ × ℤ))
  | .nil, _ => do tick; return none
  | .leaf v, j => do
    tick
    let x ← e v j
    return x.map fun x => (x, v)
  | .node _ _ s w l r, j => do
    tick
    if reached (if tie then w else s) j then ask e tie r j else ask e tie l j

/-- Does the answer `y` of the right half beat the answer `x` of the left half? -/
def beats (tie : Bool) (y x : Option (ℤ × ℤ)) : Bool :=
  match y, x with
  | none, _ => false
  | some _, none => true
  | some y, some x => decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ tie = true))

def test (e : ℤ → ℤ → Steps (Option ℤ)) (tie : Bool) (l r : RowTree) (c : ℤ) : Run Bool := do
  let y ← ask e tie r c
  let x ← ask e tie l c
  return beats tie y x

def lower (o o' : Option ℤ) : Option ℤ :=
  match o, o' with
  | none, o' => o'
  | some c, none => some c
  | some c, some d => some (min c d)

/-- The first column with a property that stays true, over a few sorted arrays. -/
def least (p : ℤ → Steps Bool) : List (Array ℤ) → Run (Option ℤ)
  | [] => do tick; return none
  | a :: cs => do
    tick
    let i ← K3.first 0 ((a.size : ℤ) - 1) fun i => p (a.getD i.toNat 0)
    let o ← least p cs
    return lower a[i.toNat]? o

def join (e : ℤ → ℤ → Steps (Option ℤ)) (cs : List (Array ℤ)) (l r : RowTree) : Run RowTree := do
  let s ← least (test e false l r) cs
  let w ← least (test e true l r) cs
  return .node l.lo r.hi s w l r

/-- The tree of the first `n` rows, and the other rows. -/
def grow (e : ℤ → ℤ → Steps (Option ℤ)) (cs : List (Array ℤ)) (n : ℕ) (rows : List ℤ) : Run (RowTree × List ℤ) := do
  tick
  if h : 2 ≤ n then
    let p ← grow e cs (n / 2) rows
    let q ← grow e cs (n - n / 2) p.2
    let t ← join e cs p.1 q.1
    return (t, q.2)
  else if n = 0 then return (.nil, rows)
  else match rows with
    | [] => return (.nil, [])
    | v :: rest => return (.leaf v, rest)
termination_by n
decreasing_by all_goals omega

def build (e : ℤ → ℤ → Steps (Option ℤ)) (cs : List (Array ℤ)) (rows : List ℤ) : Run RowTree := do
  let n ← lenL rows
  let p ← grow e cs n rows
  return p.1

/-- The marks need not be sorted. -/
def repair (e : ℤ → ℤ → Steps (Option ℤ)) (cs : List (Array ℤ)) : List ℤ → RowTree → Run RowTree
  | _, .nil => do tick; return .nil
  | _, .leaf v => do tick; return .leaf v
  | marks, .node lo hi s w l r => do
    tick
    let ms ← filterL (fun b => decide (lo < b ∧ b ≤ hi)) marks
    if ms.isEmpty then return .node lo hi s w l r
    else
      let l' ← repair e cs ms l
      let r' ← repair e cs ms r
      join e cs l' r'

end O1

def treeOps : TreeOps RowTree := ⟨O1.build, O1.ask, O1.repair⟩

end DynLIS.CubeOuter
