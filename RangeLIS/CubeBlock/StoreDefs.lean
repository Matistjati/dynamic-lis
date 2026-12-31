module

public import RangeLIS.CubeBlock.Programs

/-!
# The two stores inside a block: programs

Correctness and steps: `StoreMap.lean` (`mapGood`), `StoreDom.lean` (`domGood`).

Both states are binary trees over an integer range `[-w, w)` with `n < w` and `2 w = 2 ^ k`, built lazily; nothing is overwritten, so old
versions stay readable. A node over `[a, b)` splits at `(a + b + 1) / 2`. The number `k` limits the depth of the recursion.

**`MapOps`** (a function on integers, constant on an interval after `set`). A leaf stands for a constant function on its range, so no
time stamps are needed: `set` replaces the canonical nodes of the interval by leaves, and splits a leaf that it has to enter.

**`DomOps`** (weighted cells, sums over `e < s`, `c < t`). The node of a tree keeps the sum of what lies in its *left* half. A new cell
goes down one path and is added where the path turns left; a prefix sum goes down one path and collects where it turns right. The outer
tree is over `e`, and what it keeps are trees over `c`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open CubeOuter RangeLIS RangeLIS.Steps

namespace K3

/-! ### The range -/

/-- `(k, w)` with `n < w` and `2 w = 2 ^ k`, by halving `n`. -/
def wide (n : ℕ) : Run (ℕ × ℤ) := do
  tick
  if h : n = 0 then return (1, 1)
  else
    let q ← wide (n / 2)
    return (q.1 + 1, 2 * q.2)
termination_by n
decreasing_by omega

def mid (a b : ℤ) : ℤ := (a + b + 1) / 2

/-! ### Functions, constant on intervals -/

inductive Seg where
  | leaf (v : ℤ)
  | node (l r : Seg)

def Seg.left : Seg → Seg
  | leaf v => leaf v
  | node l _ => l

def Seg.right : Seg → Seg
  | leaf v => leaf v
  | node _ r => r

/-- Give the value `v` to the integers of `[a, b)` in `lo … hi`. -/
def paint (lo hi v : ℤ) : ℕ → ℤ → ℤ → Seg → Run Seg
  | 0, a, _, t => do
    tick
    if lo ≤ a ∧ a ≤ hi then return .leaf v else return t
  | k + 1, a, b, t => do
    tick
    if hi < a ∨ b ≤ lo then return t
    else if lo ≤ a ∧ b ≤ hi + 1 then return .leaf v
    else
      let l ← paint lo hi v k a (mid a b) t.left
      let r ← paint lo hi v k (mid a b) b t.right
      return .node l r

def look (i : ℤ) : Seg → ℤ → ℤ → Run ℤ
  | .leaf v, _, _ => do tick; return v
  | .node l r, a, b => do
    tick
    if i < mid a b then look i l a (mid a b) else look i r (mid a b) b

end K3

/-- The range `[-w, w)`, the depth `k`, and the tree. -/
structure SegMap where
  k : ℕ
  w : ℤ
  t : K3.Seg

namespace SegMap

def const (n : ℕ) (v : ℤ) : Run SegMap := do
  let q ← K3.wide n
  return ⟨q.1, q.2, .leaf v⟩

def set (m : SegMap) (lo hi v : ℤ) : Run SegMap := do
  let t ← K3.paint lo hi v m.k (-m.w) m.w m.t
  return ⟨m.k, m.w, t⟩

def get (m : SegMap) (i : ℤ) : Run ℤ := K3.look i m.t (-m.w) m.w

end SegMap

def mapOps : MapOps SegMap := ⟨SegMap.const, SegMap.set, SegMap.get⟩

/-! ### Weighted cells -/

namespace K3

/-- What a node keeps belongs to the left half of its range. -/
inductive Tr (α : Type) where
  | nil
  | node (x : α) (l r : Tr α)

variable {α : Type}

def Tr.left : Tr α → Tr α
  | nil => nil
  | node _ l _ => l

def Tr.right : Tr α → Tr α
  | nil => nil
  | node _ _ r => r

def Tr.top (z : α) : Tr α → α
  | nil => z
  | node x _ _ => x

/-- Change by `f` what the nodes keep whose left half contains `c`; a new node keeps `z`. -/
def put (z : α) (f : α → Steps α) (c : ℤ) : ℕ → ℤ → ℤ → Tr α → Run (Tr α)
  | 0, _, _, t => do
    tick
    let x ← f (t.top z)
    return .node x t.left t.right
  | k + 1, a, b, t => do
    tick
    if c < mid a b then
      let x ← f (t.top z)
      let l ← put z f c k a (mid a b) t.left
      return .node x l t.right
    else
      let r ← put z f c k (mid a b) b t.right
      return .node (t.top z) t.left r

/-- The sum of the readings `g` of all left halves below `s`. -/
def ask (g : α → Steps ℤ) (s : ℤ) : Tr α → ℤ → ℤ → Run ℤ
  | .nil, _, _ => do tick; return 0
  | .node x l r, a, b => do
    tick
    if s < mid a b then ask g s l a (mid a b)
    else
      let u ← g x
      let v ← ask g s r (mid a b) b
      return u + v

end K3

structure CellSum where
  k : ℕ
  w : ℤ
  t : K3.Tr (K3.Tr ℤ)

namespace CellSum

def empty (n : ℕ) : Run CellSum := do
  let q ← K3.wide n
  return ⟨q.1, q.2, .nil⟩

def add (d : CellSum) (e c v : ℤ) : Run CellSum := do
  let t ← K3.put .nil (K3.put 0 (fun x => return x + v) c d.k (-d.w) d.w) e d.k (-d.w) d.w d.t
  return ⟨d.k, d.w, t⟩

def sum (d : CellSum) (s t : ℤ) : Run ℤ := K3.ask (fun u => K3.ask (fun x => return x) t u (-d.w) d.w) s d.t (-d.w) d.w

end CellSum

def domOps : DomOps CellSum := ⟨CellSum.empty, CellSum.add, CellSum.sum⟩

end DynLIS.CubeBlock
