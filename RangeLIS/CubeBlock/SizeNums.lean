module

public import RangeLIS.BelowHalf.SizeCells
public import RangeLIS.BelowHalf.SizeSnapTree
public import RangeLIS.CubeBlock.FaceDefs
public import RangeLIS.CubeBlock.LegsProg
public import RangeLIS.CubeBlock.SelProg
public import RangeLIS.CubeBlock.StripStat

/-!
# Every number in a short index and in a leg index

**`Nums.whole B A s`** and **`Nums.face B A s`**: all numbers that a short index `s` (`Face*.lean` over K6) or a leg index `s` (K9 over K8, with K4, K5, K6 and the stores of K3 inside) keeps are between `-B` and `B`,
and all sums in its stores of weighted cells (`CellSum`) between `-A` and `A`. Two bounds, since only these sums grow when the index is changed. That the programs keep to bounds is proved in
`SizeStores.lean`, `SizeSel.lean`, `SizeStrip.lean`, `SizeLegs.lean` and `SizeFace.lean`.

This file is only the list. Each definition takes one type apart by the pattern of its constructor, so every field occurs, with a condition; **no field is left out**. Two remarks:

* The two cuts of a strip (`p`, `q` in `strip`) are functions. Such a value consists of a program and the numbers that it has captured. `eye` lists the three programs that occur (`K9.lowS`, `K9.highS`, `K8.cutS`),
  and asks that `p` and `q` are equal, as functions, to one of them with captured numbers between `-B` and `B`. So a captured number that changes neither a result nor a number of steps is not seen.
* The waves of `Wave*.lean` keep nothing: `WaveOps` has no state, and a wave ends with the operation.

The depth of the trees with sums is in the list, and the size of each array that is searched. The lengths of lists are not.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.Nums

open WaveLIS CubeOuter RangeLIS RangeLIS.Steps

variable (B A : ℤ)

def pt (p : Point) : Prop := |p.1| ≤ B ∧ |p.2| ≤ B

/-! ### Stores (K3) -/

/-- A function on intervals: its values. -/
def seg : K3.Seg → Prop
  | .leaf v => |v| ≤ B
  | .node l r => seg l ∧ seg r

def segMap : SegMap → Prop
  | ⟨k, w, t⟩ => (k : ℤ) ≤ B ∧ |w| ≤ B ∧ seg B t

/-- A tree, with the condition `f` for what the nodes keep. -/
def tr {α : Type} (f : α → Prop) : K3.Tr α → Prop
  | .nil => True
  | .node x l r => f x ∧ tr f l ∧ tr f r

/-- Weighted cells: the sums in both levels are at most `A`, and the trees are not deeper than `k + 1`. The depth is needed for the sums along a path (`Machine/BlocksSafeStore.lean`): without it they have no bound. -/
def cellSum : CellSum → Prop
  | ⟨k, w, t⟩ => (k : ℤ) ≤ B ∧ |w| ≤ B ∧ tr (tr fun x => |x| ≤ A) t ∧ tr (fun u => u.dep ≤ k + 1) t ∧ t.dep ≤ k + 1

/-! ### Static scores (K4) -/

/-- A link: its target and its gain. -/
def ref (r : K4.Ref) : Prop := (∀ t, r.1 = some t → (t : ℤ) ≤ B) ∧ |r.2| ≤ B

def score : K4.Cell → Prop
  | ⟨val, lo, hi⟩ => |val| ≤ B ∧ ref B lo ∧ ref B hi

def halves : K4.Halves → Prop
  | .nil => True
  | .node m cells lo hi => (m : ℤ) ≤ B ∧ (∀ c ∈ cells, score B c) ∧ halves lo ∧ halves hi

def vertex : K4.Spot → Prop
  | ⟨pos, key, west, kind⟩ => |pos| ≤ B ∧ |key| ≤ B ∧ |west| ≤ B ∧ (kind : ℤ) ≤ B

/-- The last parts are the depth of the tree, since a score is a sum along a path, and the number of the vertices, since they are searched. -/
def snap : K4.Snap → Prop
  | ⟨top, src, spots, tree⟩ => |top| ≤ B ∧ (∀ p ∈ src, pt B p) ∧ (∀ s ∈ spots, vertex B s) ∧ halves B tree ∧ (tree.depth : ℤ) ≤ B ∧ (spots.size : ℤ) ≤ B

/-- A cut: the points that define it, and their number. -/
def cut (a : Array Point) : Prop := (a.size : ℤ) ≤ B ∧ ∀ v ∈ a, pt B v

/-! ### The selector of a strip (K5) -/

def node : K5.Node SegMap → Prop
  | .flat => True
  | .fork θ l r => segMap B θ ∧ node l ∧ node r

def sel : K5.Sel SegMap → Prop
  | ⟨⟨X, Y, N, src⟩, root⟩ => |X| ≤ B ∧ |Y| ≤ B ∧ (N : ℤ) ≤ B ∧ cut B src ∧ node B root

/-! ### The kernels of a strip (K6) -/

/-- The numbers of a frame. -/
def frame : K9.Frame → Prop
  | ⟨M, U, l⟩ => |M| ≤ B ∧ |U| ≤ B ∧ |l| ≤ B

/-- How a cut is read: one of three programs, with the numbers that it has captured. -/
def eye (p : ℤ → Run ℤ) : Prop :=
  p = K9.lowS ∨ (∃ F, frame B F ∧ p = K9.highS F) ∨ ∃ (X Y : ℤ) (a : Array Point), |X| ≤ B ∧ |Y| ≤ B ∧ cut B a ∧ p = K8.cutS X Y a

def kers : K6.Kers CellSum → Prop
  | ⟨pq, pt, bq, bt⟩ => cellSum B A pq ∧ cellSum B A pt ∧ cellSum B A bq ∧ cellSum B A bt

def kerTree : K6.Tree CellSum → Prop
  | .nil => True
  | .node k a b => kers B A k ∧ kerTree a ∧ kerTree b

def strip : K6.Strip CellSum → Prop
  | ⟨n, X, Y, p, q, tree⟩ => (n : ℤ) ≤ B ∧ |X| ≤ B ∧ |Y| ≤ B ∧ eye B p ∧ eye B q ∧ kerTree B A tree

/-! ### All legs on one side of a layer (K8) -/

/-- The state of `Legs*.lean`, with the real parts. -/
abbrev LegS := K8.Leg K4.Snap (K6.Strip CellSum) (K5.Sel SegMap) CellSum

abbrev StageS := K8.Stage (K6.Strip CellSum) (K5.Sel SegMap) CellSum

def env : K8.Env K4.Snap → Prop
  | ⟨n, X, Y, src, snap'⟩ => (n : ℤ) ≤ B ∧ |X| ≤ B ∧ |Y| ≤ B ∧ (∀ p ∈ src, pt B p) ∧ snap B snap'

def stage : StageS → Prop
  | ⟨lo, hi, strip', sel', log⟩ => cut B lo ∧ cut B hi ∧ strip B A strip' ∧ sel B sel' ∧ cellSum B A log

def leg : LegS → Prop
  | ⟨env', live, hi, strip', rest, log⟩ => env B env' ∧ cellSum B A live ∧ cut B hi ∧ strip B A strip' ∧ (∀ g ∈ rest, stage B A g) ∧ cellSum B A log

/-! ### Both indices, in the coordinates of the array (K9) -/

/-- **A leg index.** -/
def face : K9.Face LegS → Prop
  | ⟨piv, up, dn⟩ => cut B piv ∧ leg B A up ∧ leg B A dn

/-- **A short index.** -/
def whole : K9.Whole (K6.Strip CellSum) → Prop
  | ⟨a, strip'⟩ => (∀ x, a = some x → |x| ≤ B) ∧ strip B A strip'

end DynLIS.CubeBlock.Nums
