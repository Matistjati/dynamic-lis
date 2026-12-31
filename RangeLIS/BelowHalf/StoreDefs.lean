module

public import RangeLIS.CubeBlock.StoreMap

/-!
# Part 3, stores: programs (definitions only)

Contracts: `StoreContracts.lean`. Orders are intervals `lo … hi` of integers, **both ends included**, as in `CubeBlock/StoreUnit.lean`, whose
searches `first`, `last` are used throughout.

**The lazy store** (`Vec`) is a function on `lo … hi` that starts as a given initial function and is changed by adding a number on an interval
(`add`) or giving one value to an interval (`set`). It is read at a point (`get`), by its least value on an interval (`least`), and by the
first or last place where it is at most `c` (`firstLe`, `lastLe`; for a function that is never negative and `c = 0`: the first or last zero).

It is a binary tree over the interval, halved at every node. *Nothing is built at the start*: `cold` stands for a range that no change has
split, where the initial function still holds. The initial function is not in the state. It is a pair of counted readers (`Cold`: a value, and
the least value on an interval) that every operation gets as an argument. `flat v` is a range with one value. `tag k m l r` is a range that is
split: its values are those of the halves plus `k`, and `m` is the least of them (with `k`). Tags are never pushed down: an operation that
goes below a tag takes it into account on the way (`edit` subtracts it from a value that is to be set). Nothing is overwritten, so old versions
stay readable. A store of which no minimum is asked gets `Cold.points`; its field `m` is then meaningless and never read.

**Arrays with sharing** (`Arr`): entries of any type, `none` at the start.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Store

open Steps
open DynLIS.CubeBlock.K3 (mid wide first last)

/-! ### The tree -/

/-- Readers of the initial function: the value at a place; the least value on `l … h`. -/
structure Cold where
  at' : ℤ → Steps ℤ
  least : ℤ → ℤ → Steps ℤ

/-- For stores of which no minimum is asked. -/
def Cold.points (f : ℤ → Steps ℤ) : Cold := ⟨f, fun _ _ => return 0⟩

inductive Node where
  | cold
  | flat (v : ℤ)
  | tag (k m : ℤ) (l r : Node)

namespace Node

/-- The value at `i`; the range of the node is `[a, b)`. -/
def read (C : Cold) (i : ℤ) : Node → ℤ → ℤ → Steps ℤ
  | cold, _, _ => do tick; C.at' i
  | flat v, _, _ => do tick; return v
  | tag k _ l r, a, b => do
    tick
    if i < mid a b then
      let v ← read C i l a (mid a b)
      return k + v
    else
      let v ← read C i r (mid a b) b
      return k + v

/-- The least value on `l … h`, which meets the range. -/
def low (C : Cold) (l h : ℤ) : Node → ℤ → ℤ → Steps ℤ
  | cold, a, b => do tick; C.least (max l a) (min h (b - 1))
  | flat v, _, _ => do tick; return v
  | tag k m x y, a, b => do
    tick
    if l ≤ a ∧ b ≤ h + 1 then return m
    else if h < mid a b then
      let v ← low C l h x a (mid a b)
      return k + v
    else if mid a b ≤ l then
      let v ← low C l h y (mid a b) b
      return k + v
    else
      let v ← low C l h x a (mid a b)
      let w ← low C l h y (mid a b) b
      return k + min v w

def tagOf : Node → ℤ
  | tag k _ _ _ => k
  | _ => 0

def left : Node → Node
  | tag _ _ l _ => l
  | t => t

def right : Node → Node
  | tag _ _ _ r => r
  | t => t

/-- The least value of the whole range. -/
def top (C : Cold) : Node → ℤ → ℤ → Steps ℤ
  | cold, a, b => C.least a (b - 1)
  | flat v, _, _ => return v
  | tag _ m _ _, _, _ => return m

/-- Change the whole range: set it to `c`, or add `c`. -/
def whole (C : Cold) (set : Bool) (c a b : ℤ) (t : Node) : Steps Node :=
  if set then return flat c
  else match t with
    | cold => do
      let m ← C.least a (b - 1)
      return tag c (c + m) cold cold
    | flat v => return flat (v + c)
    | tag k m l r => return tag (k + c) (m + c) l r

/-- Change the part `l … h` of the range `[a, b)`, whose length is at most `2 ^ d`. -/
def edit (C : Cold) (set : Bool) (l h : ℤ) : ℕ → ℤ → ℤ → ℤ → Node → Steps Node
  | 0, c, a, b, t => do
    tick
    if h < a ∨ b ≤ l then return t else whole C set c a b t
  | d + 1, c, a, b, t => do
    tick
    if h < a ∨ b ≤ l then return t
    else if l ≤ a ∧ b ≤ h + 1 then whole C set c a b t
    else
      let x ← edit C set l h d (if set then c - t.tagOf else c) a (mid a b) t.left
      let y ← edit C set l h d (if set then c - t.tagOf else c) (mid a b) b t.right
      let u ← top C x a (mid a b)
      let v ← top C y (mid a b) b
      return tag t.tagOf (t.tagOf + min u v) x y

end Node

/-! ### The store -/

/-- The interval `lo … hi`, a number `d` with `hi - lo < 2 ^ d`, and the tree. -/
structure Vec where
  lo : ℤ
  hi : ℤ
  d : ℕ
  t : Node

namespace Vec

/-- The initial function on `lo … hi`. -/
def start (lo hi : ℤ) : Steps Vec := do
  let q ← wide (hi - lo).toNat
  return ⟨lo, hi, q.1, .cold⟩

def get (C : Cold) (v : Vec) (i : ℤ) : Steps ℤ := v.t.read C i v.lo (v.hi + 1)

/-- Add `c` on `l … h`. -/
def add (C : Cold) (v : Vec) (l h c : ℤ) : Steps Vec := do
  let t ← v.t.edit C false l h v.d c v.lo (v.hi + 1)
  return ⟨v.lo, v.hi, v.d, t⟩

/-- Give the value `c` to `l … h`. -/
def set (C : Cold) (v : Vec) (l h c : ℤ) : Steps Vec := do
  let t ← v.t.edit C true l h v.d c v.lo (v.hi + 1)
  return ⟨v.lo, v.hi, v.d, t⟩

/-- The least value on `l … h`, which must not be empty. -/
def least (C : Cold) (v : Vec) (l h : ℤ) : Steps ℤ := v.t.low C l h v.lo (v.hi + 1)

/-- The first place in `l … h` with a value at most `c`. -/
def firstLe (C : Cold) (v : Vec) (l h c : ℤ) : Steps (Option ℤ) := do
  let i ← first l h fun i => do
    let m ← v.least C l i
    return decide (m ≤ c)
  return if i ≤ h then some i else none

/-- The last place in `l … h` with a value at most `c`. -/
def lastLe (C : Cold) (v : Vec) (l h c : ℤ) : Steps (Option ℤ) := do
  let i ← last l h fun i => do
    let m ← v.least C i h
    return decide (m ≤ c)
  return if l ≤ i then some i else none

end Vec

/-! ### Arrays with sharing -/

inductive Arr (α : Type) where
  | nil
  | leaf (x : α)
  | node (l r : Arr α)

namespace Arr

variable {α : Type}

def left : Arr α → Arr α
  | node l _ => l
  | _ => nil

def right : Arr α → Arr α
  | node _ r => r
  | _ => nil

def look (i : ℤ) : Arr α → ℤ → ℤ → Steps (Option α)
  | nil, _, _ => do tick; return none
  | leaf x, _, _ => do tick; return some x
  | node l r, a, b => do
    tick
    if i < mid a b then look i l a (mid a b) else look i r (mid a b) b

def put (i : ℤ) (x : α) : ℕ → ℤ → ℤ → Arr α → Steps (Arr α)
  | 0, _, _, _ => do tick; return leaf x
  | d + 1, a, b, t => do
    tick
    if i < mid a b then
      let l ← put i x d a (mid a b) t.left
      return node l t.right
    else
      let r ← put i x d (mid a b) b t.right
      return node t.left r

end Arr

/-- An array with the indices `lo … hi`. -/
structure Table (α : Type) where
  lo : ℤ
  hi : ℤ
  d : ℕ
  t : Arr α

namespace Table

variable {α : Type}

def start (lo hi : ℤ) : Steps (Table α) := do
  let q ← wide (hi - lo).toNat
  return ⟨lo, hi, q.1, .nil⟩

def get (T : Table α) (i : ℤ) : Steps (Option α) := T.t.look i T.lo (T.hi + 1)

def put (T : Table α) (i : ℤ) (x : α) : Steps (Table α) := do
  let t ← T.t.put i x T.d T.lo (T.hi + 1)
  return ⟨T.lo, T.hi, T.d, t⟩

end Table

end RangeLIS.BelowHalf.Store
