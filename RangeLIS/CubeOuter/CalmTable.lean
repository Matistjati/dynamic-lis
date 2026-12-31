module

public import RangeLIS.CubeOuter.Blocks
public import RangeLIS.CubeBlock.StoreUnit
public import RangeLIS.StaticDefs

/-!
# The table of the rooms of a block: the program

The windows of one scale overlap like tiles of a roof: sorted by their lower ends, their upper ends are sorted too, and at most three of them
meet a column. A row of the table holds the rooms of one scale in this order, in a balanced tree that is searched by number (`Tr`).

* `near j`: in each row, binary search for the first window that does not end below `j`; it and its two successors are looked at.
* `put ρ`: in the row of its scale, binary search for the window with the same lower end; the path to it is made again.
* `build`: for each scale the rooms are filtered out, sorted (`msort`) and made into a tree. `M` bounds the number of scales.

A list of the rooms would have to be copied for each change. Nothing is overwritten: the old table stays readable.
Values and steps: `CalmTree.lean`, `CalmRow.lean`, `CalmTableGood.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open RangeLIS RangeLIS.Steps CubeBlock

namespace O5

/-! ### A balanced tree, searched by number -/

/-- A node keeps the number of the leaves in its left half. -/
inductive Tr (α : Type) where
  | nil
  | leaf (x : α)
  | node (s : ℕ) (l r : Tr α)

variable {α π τ : Type}

/-- The tree of the first `n` entries, and the other entries. -/
def grow (n : ℕ) (xs : List α) : Steps (Tr α × List α) := do
  tick
  if h : 2 ≤ n then
    let p ← grow (n / 2) xs
    let q ← grow (n - n / 2) p.2
    return (.node (n / 2) p.1 q.1, q.2)
  else if n = 0 then return (.nil, xs)
  else match xs with
    | [] => return (.nil, [])
    | x :: rest => return (.leaf x, rest)
termination_by n
decreasing_by all_goals omega

def get : Tr α → ℕ → Steps (Option α)
  | .nil, _ => do tick; return none
  | .leaf x, i => do tick; if i = 0 then return some x else return none
  | .node s l r, i => do
    tick
    if i < s then get l i else get r (i - s)

def set : Tr α → ℕ → α → Steps (Tr α)
  | .nil, _, _ => do tick; return .nil
  | .leaf x, i, y => do tick; if i = 0 then return .leaf y else return .leaf x
  | .node s l r, i, y => do
    tick
    if i < s then
      let l' ← set l i y
      return .node s l' r
    else
      let r' ← set r (i - s) y
      return .node s l r'

/-! ### Tests on windows -/

/-- The lower end is at or below that of the other window. -/
def startLe (w w' : Win) : Bool :=
  match w.a, w'.a with
  | none, _ => true
  | some _, none => false
  | some x, some y => decide (x ≤ y)

/-- The window does not end below `j`. -/
def reaches (w : Win) (j : ℤ) : Bool :=
  match w.b with
  | none => true
  | some b => decide (j ≤ b)

/-- The window contains the column `j`, its ends included. -/
def meets (w : Win) (j : ℤ) : Bool :=
  match w.a with
  | none => reaches w j
  | some a => decide (a ≤ j) && reaches w j

def roomLe (ρ ρ' : Room π τ) : Bool := startLe ρ.win ρ'.win

/-! ### One scale -/

/-- The rooms of the scale `k`, `size` many, sorted by their lower ends. -/
structure Row (π τ : Type) where
  k : ℕ
  size : ℕ
  tree : Tr (Room π τ)

def mkRow (k : ℕ) (rs : List (Room π τ)) : Steps (Row π τ) := do
  let n ← lenL rs
  let l ← ofPair (msort roomLe n rs)
  let t ← grow n l
  return ⟨k, n, t.1⟩

/-- The test for the room with number `i`. -/
def testAt (p : Room π τ → Steps Bool) (R : Row π τ) (i : ℤ) : Steps Bool := do
  let o ← get R.tree i.toNat
  match o with
  | none => return true
  | some ρ => p ρ

/-- The number of the first room that passes a test which stays true. -/
def seek (p : Room π τ → Steps Bool) (R : Row π τ) : Steps ℕ := do
  let i ← K3.first 0 ((R.size : ℤ) - 1) (testAt p R)
  return i.toNat

/-- The rooms with the numbers `i, …, i + f - 1` that contain the column `j`, in front of `acc`. -/
def pick (j : ℤ) (t : Tr (Room π τ)) : ℕ → ℕ → List (Room π τ) → Steps (List (Room π τ))
  | 0, _, acc => do tick; return acc
  | f + 1, i, acc => do
    tick
    let o ← get t i
    let r ← pick j t f (i + 1) acc
    match o with
    | none => return r
    | some ρ => if meets ρ.win j then return ρ :: r else return r

/-! ### The table -/

abbrev Table (π τ : Type) := List (Row π τ)

/-- One row for each of the scales `k, k + 1, …`, until no room is left; at most `f` of them. -/
def rows : ℕ → ℕ → List (Room π τ) → Steps (Table π τ)
  | 0, _, _ => do tick; return []
  | f + 1, k, rs => do
    tick
    match rs with
    | [] => return []
    | rs =>
      let here ← filterL (fun ρ => decide (ρ.win.k = k)) rs
      let rest ← filterL (fun ρ => decide (ρ.win.k ≠ k)) rs
      let R ← mkRow k here
      let s ← rows f (k + 1) rest
      return R :: s

def near : Table π τ → ℤ → Steps (List (Room π τ))
  | [], _ => do tick; return []
  | R :: s, j => do
    tick
    let acc ← near s j
    let i ← seek (fun ρ => return reaches ρ.win j) R
    pick j R.tree 3 i acc

def put : Table π τ → Room π τ → Steps (Table π τ)
  | [], _ => do tick; return []
  | R :: s, ρ => do
    tick
    if R.k = ρ.win.k then
      let i ← seek (fun ρ' => return startLe ρ.win ρ'.win) R
      let t ← set R.tree i ρ
      return ⟨R.k, R.size, t⟩ :: s
    else
      let s' ← put s ρ
      return R :: s'

end O5

def tableOps (M : ℕ) (π τ : Type) : TableOps (O5.Table π τ) π τ := ⟨O5.rows (M + 1) 0, O5.near, O5.put⟩

end DynLIS.CubeOuter
