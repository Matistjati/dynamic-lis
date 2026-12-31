import RangeLIS.PaperText.ADefsRows
import RangeLIS.TreeAlgStoreBuild

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 2 of paper 1, "Switch trees": the tree and its procedures

Rows `0, …, m-1` and columns `0, …, N-1`; "row `i` is feasible for the columns from some `j_i` on, with `j_i` non-decreasing in
`i`": `J i` is `j_i`, stored in an array (reading it is part of a step). `ev i j` computes "a single value `ω(i) + σ(i,j)`". A node
stands for the rows `a, …, b`, its halves for `a, …, c` and `c+1, …, b` with `c = ⌊(a+b)/2⌋`; `a` and `b` are not stored. A switch that
does not exist is stored as `N`.

The procedures are counted with the library's model (`RangeLIS/CostModel.lean`); the binary search `TreeAlg.searchS` is the library's.
The tree in the library (`Corridor.swBuild`) is for one special score and has one switch per node; the one here is the one of the text.
-/

namespace RangeLIS.PaperText.Switch

open Steps

/-- "The *switch tree* is a balanced binary tree over the rows. An inner node stores two *switches*." -/
inductive SwT where
  | leaf
  | node (s s' : ℕ) (l r : SwT)

/-- The depth. -/
def SwT.depth : SwT → ℕ
  | .leaf => 0
  | .node _ _ l r => max l.depth r.depth + 1

/-! ### What a switch tree is -/

/-- The feasible pairs for the rows in `R`. -/
def rowsF (J : ℕ → ℕ) (R : ℕ → Prop) (i j : ℕ) : Prop := R i ∧ J i ≤ j

/-- The rows `a, …, b`. -/
def seg (a b i : ℕ) : Prop := a ≤ i ∧ i ≤ b

/-- `s` is the first column `j < N` with `lo ≤ j` and `P j`; `s = N` if there is none. -/
def IsFirst (N lo : ℕ) (P : ℕ → Prop) (s : ℕ) : Prop := ((s < N ∧ lo ≤ s ∧ P s) ∨ s = N) ∧ ∀ j, lo ≤ j → j < s → ¬ P j

/-- "We look at the columns where the right half of its rows has a feasible row; then the left half has one, too. The switches are the
first of these columns at which the maximum over the right half is at least that over the left half, and the first at which it is
larger." (The right half has a feasible row from column `J (c+1)` on.) -/
def SwT.Good (J : ℕ → ℕ) (N : ℕ) (σ : ℕ → ℕ → ℤ) (ω : ℕ → ℤ) : SwT → ℕ → ℕ → Prop
  | .leaf, a, b => a = b
  | .node s s' l r, a, b => a < b ∧
      IsFirst N (J ((a + b) / 2 + 1)) (fun j => maxAt (rowsF J (seg a ((a + b) / 2))) σ ω j ≤ maxAt (rowsF J (seg ((a + b) / 2 + 1) b)) σ ω j) s ∧
      IsFirst N (J ((a + b) / 2 + 1)) (fun j => maxAt (rowsF J (seg a ((a + b) / 2))) σ ω j < maxAt (rowsF J (seg ((a + b) / 2 + 1) b)) σ ω j) s' ∧
      l.Good J N σ ω a ((a + b) / 2) ∧ r.Good J N σ ω ((a + b) / 2 + 1) b

/-! ### The procedures. `st = true`: the least best row, `st = false`: the greatest. -/

/-- Is the second value ahead? Strictly, if the least best row is wanted. -/
def cmp (st : Bool) (v v' : ℤ) : Bool := if st then decide (v < v') else decide (v ≤ v')

/-- "So one finds the least and the greatest best row at a column by going down the tree." -/
def arg (st : Bool) : SwT → ℕ → ℕ → ℕ → Steps ℕ
  | .leaf, a, _, _ => do tick; return a
  | .node s s' l r, a, b, j => do
    tick
    if j < (if st then s' else s) then arg st l a ((a + b) / 2) j else arg st r ((a + b) / 2 + 1) b j

/-- The best row at a column with its value: "we go down the tree and evaluate one row at the end". -/
def ask (ev : ℕ → ℕ → Steps ℤ) (st : Bool) (t : SwT) (a b j : ℕ) : Steps (ℤ × ℕ) := do
  tick
  let k ← arg st t a b j
  let v ← ev k j
  return (v, k)

/-- "every test goes down the two halves". -/
def ahead (ev : ℕ → ℕ → Steps ℤ) (st : Bool) (l r : SwT) (a b j : ℕ) : Steps Bool := do
  tick
  let x ← ask ev st l a ((a + b) / 2) j
  let y ← ask ev st r ((a + b) / 2 + 1) b j
  return cmp st x.1 y.1

/-- "A switch is found by binary search over the columns". -/
def link (J : ℕ → ℕ) (N : ℕ) (ev : ℕ → ℕ → Steps ℤ) (l r : SwT) (a b : ℕ) : Steps SwT := do
  tick
  let s ← TreeAlg.searchS (ahead ev false l r a b) (J ((a + b) / 2 + 1)) N
  let s' ← TreeAlg.searchS (ahead ev true l r a b) (J ((a + b) / 2 + 1)) N
  return .node s s' l r

/-- "So the tree is built from the leaves upwards": the tree over the rows `a, …, b`. -/
def build (J : ℕ → ℕ) (N : ℕ) (ev : ℕ → ℕ → Steps ℤ) (a b : ℕ) : Steps SwT := do
  tick
  if a < b then
    let l ← build J N ev a ((a + b) / 2)
    let r ← build J N ev ((a + b) / 2 + 1) b
    link J N ev l r a b
  else return .leaf
termination_by b - a
decreasing_by all_goals omega

/-- The better of two results, the first for rows before those of the second. -/
def pick (st : Bool) : Option (ℤ × ℕ) → Option (ℤ × ℕ) → Option (ℤ × ℕ)
  | none, y => y
  | some x, none => some x
  | some x, some y => if cmp st x.1 y.1 then some y else some x

/-- The best row "among an interval of rows" `p, …, q`, with its value; `none` if no row of it is feasible. "An interval of rows
consists of `O(λ)` nodes." -/
def visit (J : ℕ → ℕ) (ev : ℕ → ℕ → Steps ℤ) (st : Bool) (p q j : ℕ) : SwT → ℕ → ℕ → Steps (Option (ℤ × ℕ))
  | t, a, b =>
    if b < p ∨ q < a then do tick; return none
    else if p ≤ a ∧ b ≤ q then do
      tick
      if J a ≤ j then
        let x ← ask ev st t a b j
        return some x
      else return none
    else match t with
      | .leaf => do tick; return none
      | .node _ _ l r => do
        tick
        let x ← visit J ev st p q j l a ((a + b) / 2)
        let y ← visit J ev st p q j r ((a + b) / 2 + 1) b
        return pick st x y

/-- The repair. `S` lists the seams of the node; `i` stands for the pair of rows `i, i+1`. "If a node has no seam between two of its
rows, then" its switches stay. "For every seam there is at most one node at each depth that contains both rows. We compute the switches
of these nodes again, from below." -/
def repair (J : ℕ → ℕ) (N : ℕ) (ev : ℕ → ℕ → Steps ℤ) : SwT → ℕ → ℕ → List ℕ → Steps SwT
  | .leaf, _, _, _ => do tick; return .leaf
  | .node s s' l r, a, b, S => do
    tick
    if S.isEmpty then return .node s s' l r
    else
      let S₁ ← filterL (fun i => decide (i < (a + b) / 2)) S
      let S₂ ← filterL (fun i => decide ((a + b) / 2 < i)) S
      let l' ← repair J N ev l a ((a + b) / 2) S₁
      let r' ← repair J N ev r ((a + b) / 2 + 1) b S₂
      link J N ev l' r' a b

end RangeLIS.PaperText.Switch
