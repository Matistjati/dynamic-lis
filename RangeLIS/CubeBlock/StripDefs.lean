module

public import RangeLIS.CubeBlock.Programs
public import RangeLIS.CubeBlock.StoreUnit
public import RangeLIS.ProductIndexCost

/-!
# The transfer matrix of one strip under point changes: the program (definitions only)

The operations are `stripOps O`, for any store `O` of weighted cells.

**State.** A tree over the positions `(0, X]`, halved down to single positions; a node without points may be missing (`nil`). A node with the
points `N` keeps four kernels: from `P` or from the lowest cut `bot`, to `Q` or to the highest cut `top`. A kernel is a store `w` with
`sum w s t = mat N s t - mat [] s t`; the second term is a formula, so an entry costs two readings of cuts and one of the store (`kread`).

**Toggle.** Down to the leaf of the point, then up. At a node the new entries in the box of the point come from its children: an entry whose
target is left of the middle, or whose source is right of it, is an entry of one child; the others are the larger of two sides (`sideB`,
`sideQ`: Theorem Z above and below the key of the point, with the index `KP`). `patch` then finds the rows with a cell at the box by halving
(`rowsIn`), the old and the new column of each by binary search (`strand`), and moves the cells. At a leaf the entry in the box is `0` or `1`
and flips, so nobody has to say whether the point comes or goes.

**Build.** Each kernel of each node by itself (`stat`): halve the positions, complete both halves by the cells that join equal labels (`ids`),
and multiply with `ant` (`glue`). The cut between the halves is `clampE p q d`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K6

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps WaveLIS DirectLIS
open K3 (first)

/-- How a cut is read. -/
abbrev Eye := ℤ → Run ℤ

abbrev Moves := List (ℤ × ℤ × ℤ)

variable {δ : Type}

/-! ### Cuts and entries -/

/-- The lowest and the highest cut. -/
def botE (s : ℤ) : Run ℤ := return max 0 (-s)
def topE (X Y s : ℤ) : Run ℤ := return min X (Y - s)

/-- `P`, but `Q` left of the position `v`, and the line at `v` in between. -/
def clampE (p q : Eye) (v s : ℤ) : Run ℤ := do
  let a ← p s
  let b ← q s
  return max a (min b v)

/-- An entry of a kernel; no store means no points. -/
def kread (O : DomOps δ) (p q : Eye) (w : Option δ) (s t : ℤ) : Run ℤ := do
  let a ← p s
  let b ← q t
  match w with
  | none => return - max 0 (a - b) - max 0 (a + s - (b + t))
  | some w =>
    let x ← O.sum w s t
    return - max 0 (a - b) - max 0 (a + s - (b + t)) + x

/-! ### Moving the cells at the box of a point -/

/-- The row edges in `[a, b)` whose cell lies in the columns `[c, d)`. -/
def rowsIn (f : ℤ → ℤ → Run ℤ) (c d a b : ℤ) : Run (List ℤ) := do
  tick
  if h : a < b then
    let x ← f b d
    let y ← f a c
    let z ← f a d
    let w ← f b c
    if x + y - z - w ≤ 0 then return []
    else if h' : a + 1 = b then return [a]
    else
      let l ← rowsIn f c d a ((a + b) / 2)
      let r ← rowsIn f c d ((a + b) / 2) b
      appendL l r
  else return []
termination_by (b - a).toNat
decreasing_by all_goals omega

/-- The column of the row edge `e`, if it is one of `[c, d)`. -/
def strand (f : ℤ → ℤ → Run ℤ) (c d e : ℤ) : Run ℤ := do
  let x ← f (e + 1) c
  let y ← f e c
  first c (d - 1) fun j => do
    let u ← f (e + 1) (j + 1)
    let v ← f e (j + 1)
    return decide (x - y < u - v)

/-- Move cells: row, old column, new column. -/
def shift (O : DomOps δ) : Moves → δ → Run δ
  | [], w => do tick; return w
  | m :: l, w => do
    tick
    let w ← O.add w m.1 m.2.1 (-1)
    let w ← O.add w m.1 m.2.2 1
    shift O l w

/-- `new` in the box `r₀ … r₁` × `s₀ … s₁`, `old` elsewhere. -/
def inBox (old new : ℤ → ℤ → Run ℤ) (r₀ r₁ s₀ s₁ s t : ℤ) : Run ℤ :=
  if r₀ ≤ s ∧ s ≤ r₁ ∧ s₀ ≤ t ∧ t ≤ s₁ then new s t else old s t

/-- Change a kernel in a box: the store, the moved cells, the new cells at the box. -/
def patch (O : DomOps δ) (old new : ℤ → ℤ → Run ℤ) (r₀ r₁ s₀ s₁ : ℤ) (w : δ) : Run (δ × Moves × Cells) := do
  let rows ← rowsIn old (s₀ - 1) (s₁ + 1) (r₀ - 1) (r₁ + 1)
  let tr ← traverseL (fun e => do
    let x ← strand old (s₀ - 1) (s₁ + 1) e
    let y ← strand (inBox old new r₀ r₁ s₀ s₁) (s₀ - 1) (s₁ + 1) e
    return (e, x, y)) rows
  let mv ← filterL (fun m => decide (m.2.1 ≠ m.2.2)) tr
  let box ← mapL (fun m => (m.1, m.2.2)) tr
  let w ← shift O mv w
  return (w, mv, box)

/-! ### One side of a node -/

/-- The next `m` places where `f` steps up, from `lo` on; `x` is its value before. -/
def climb (f : ℤ → Run ℤ) (top : ℤ) : ℕ → ℤ → ℤ → Run (List ℤ)
  | 0, _, _ => do tick; return []
  | m + 1, x, lo => do
    tick
    let k ← first lo top fun k => do
      let y ← f k
      return decide (x < y)
    let l ← climb f top m (x + 1) (k + 1)
    return k :: l

/-- The first row in `a … b` that has the step `r`. -/
def firstRow (C : ℤ → ℤ → Run ℤ) (a b r : ℤ) : Run ℤ :=
  first a (b - 1) fun s => do
    let x ← C s (r - 1)
    let y ← C s r
    return decide (x < y)

/-- For each step the first column where it beats all earlier ones; `w` holds the earlier answers. -/
def beatCols (O : DomOps δ) (U : ℤ → ℤ → Run ℤ) (ok : ℤ → ℤ → Run Bool) (K c d : ℤ) : List ℤ → ℤ → δ → Run (List ℤ)
  | [], _, _ => do tick; return []
  | r :: rs, i, w => do
    tick
    let D ← first c d fun t => do
      let g ← ok r t
      let x ← U K t
      let m ← O.sum w (t + 1) 1
      let y ← U r t
      return g && decide (x + m < i + 1 + y)
    let w ← O.add w D 0 1
    let l ← beatCols O U ok K c d rs (i + 1) w
    return D :: l

/-- The index of one side: the rows `a … b`, the columns `c … d`, the middle keys `K … top`. -/
def sideB (O : DomOps δ) (n : ℕ) (C U : ℤ → ℤ → Run ℤ) (ok : ℤ → ℤ → Run Bool) (K top a b c d : ℤ) : Run KP.PIdx := do
  let x ← C b K
  let y ← C b top
  let rs ← climb (C b) top (y - x).toNat x (K + 1)
  let ls ← traverseL (firstRow C a b) rs
  let w ← O.empty n
  let ds ← beatCols O U ok K c d rs 0 w
  let ls ← mapL (fun x : ℤ => (x + n).toNat) ls
  let ds ← mapL (fun x : ℤ => (x + n).toNat) ds
  ofPair (KP.pBuild ls ds)

def sideQ (n : ℕ) (C U : ℤ → ℤ → Run ℤ) (K : ℤ) (I : KP.PIdx) (s t : ℤ) : Run ℤ := do
  let x ← C s K
  let y ← U K t
  let z ← ofPair (KP.pQuery I (s + n).toNat (t + n).toNat)
  return x + y + z

/-! ### One kernel of a node -/

/-- From a source to the key `k` on the right end of the left child, and from there to a target. -/
def leftE (O : DomOps δ) (X Y : ℤ) (p : Eye) (w : Option δ) (s k : ℤ) : Run ℤ := kread O p (topE X Y) w s (k - X)
def rightE (O : DomOps δ) (q : Eye) (w : Option δ) (k t : ℤ) : Run ℤ := kread O botE q w k t

/-- The new entry at a node: `L`, `R` are the kernel of the children, `a` the first row left of the middle, `c` the first column not right of it. -/
def nodeE (O : DomOps δ) (n : ℕ) (p q : Eye) (L R : Option δ) (C U : ℤ → ℤ → Run ℤ) (K a c : ℤ) (hi lo : KP.PIdx) (s t : ℤ) : Run ℤ := do
  if c ≤ t then kread O p q L s t
  else if s < a then kread O p q R s t
  else
    let x ← sideQ n C U K hi s t
    let y ← sideQ n (fun t k => U (-k) (-t)) (fun k s => C (-s) (-k)) (-K) lo (-t) (-s)
    return max x y

/-- Bring one kernel of a node up to date after the point `z` came or went. `d` is the middle, `LT` the kernel of the left child from the same
source cut to `top`, `RB` that of the right child from `bot` to the same target cut. -/
def newKer (O : DomOps δ) (n : ℕ) (X Y : ℤ) (z : Point) (leaf : Bool) (d : ℤ) (p q : Eye) (w : δ) (L R LT RB : Option δ) :
    Run (δ × Moves × Cells) := do
  let r₀ ← first (-X) Y fun s => do let x ← p s; return decide (x < z.1)
  let r₁ ← first (-X) Y fun s => do let x ← p s; return decide (z.2 ≤ x + s)
  let s₀ ← first (-X) Y fun s => do let x ← q s; return decide (z.2 ≤ x + s)
  let s₁ ← first (-X) Y fun s => do let x ← q s; return decide (x < z.1)
  if leaf then
    patch O (kread O p q (some w)) (fun s t => do let x ← kread O p q (some w) s t; return 1 - x) r₀ (r₁ - 1) s₀ (s₁ - 1) w
  else
    let a ← first r₀ (r₁ - 1) fun s => do let x ← p s; return decide (x < d)
    let c ← first s₀ (s₁ - 1) fun s => do let x ← q s; return decide (x ≤ d)
    let hi ← sideB O n (leftE O X Y p LT) (rightE O q RB) (fun k t => do let x ← q t; return decide (k ≤ x + t)) (z.2 - 1) Y a (r₁ - 1) s₀ (c - 1)
    let lo ← sideB O n (fun t k => rightE O q RB (-k) (-t)) (fun k s => leftE O X Y p LT (-s) (-k))
      (fun k s => do let x ← p (-s); return decide (x - s ≤ -k)) (-(z.2 - 1)) 0 (-(c - 1)) (-s₀) (-(r₁ - 1)) (-a)
    patch O (kread O p q (some w)) (nodeE O n p q L R (leftE O X Y p LT) (rightE O q RB) (z.2 - 1) a c hi lo) r₀ (r₁ - 1) s₀ (s₁ - 1) w

/-! ### The tree -/

/-- The four kernels of a node: from `P` or `bot`, to `Q` or `top`. -/
structure Kers (δ : Type) where
  pq : δ
  pt : δ
  bq : δ
  bt : δ

inductive Tree (δ : Type) where
  | nil : Tree δ
  | node (k : Kers δ) (a b : Tree δ) : Tree δ

def Tree.kers : Tree δ → Option (Kers δ)
  | .nil => none
  | .node k _ _ => some k

def Tree.pq (T : Tree δ) : Option δ := T.kers.map Kers.pq
def Tree.pt (T : Tree δ) : Option δ := T.kers.map Kers.pt
def Tree.bq (T : Tree δ) : Option δ := T.kers.map Kers.bq
def Tree.bt (T : Tree δ) : Option δ := T.kers.map Kers.bt

/-- A node; a missing one is made. -/
def open' (O : DomOps δ) (n : ℕ) : Tree δ → Run (Kers δ × Tree δ × Tree δ)
  | .node k a b => return (k, a, b)
  | .nil => do
    let x ← O.empty n
    let y ← O.empty n
    let u ← O.empty n
    let v ← O.empty n
    return (⟨x, y, u, v⟩, .nil, .nil)

/-- All four kernels of a node, and the changes of the first. -/
def newKers (O : DomOps δ) (n : ℕ) (X Y : ℤ) (p q : Eye) (z : Point) (leaf : Bool) (d : ℤ) (k : Kers δ) (a b : Tree δ) :
    Run (Kers δ × Moves × Cells) := do
  let x ← newKer O n X Y z leaf d p q k.pq a.pq b.pq a.pt b.bq
  let y ← newKer O n X Y z leaf d p (topE X Y) k.pt a.pt b.pt a.pt b.bt
  let u ← newKer O n X Y z leaf d botE q k.bq a.bq b.bq a.bt b.bq
  let v ← newKer O n X Y z leaf d botE (topE X Y) k.bt a.bt b.bt a.bt b.bt
  return (⟨x.1, y.1, u.1, v.1⟩, x.2)

/-- The point `z` comes or goes in the node of the positions `(l, r]`. -/
def togT (O : DomOps δ) (n : ℕ) (X Y : ℤ) (p q : Eye) (z : Point) (l r : ℤ) (T : Tree δ) : Run (Tree δ × Moves × Cells) := do
  tick
  let k ← open' O n T
  if h : l + 1 < r then
    if z.1 ≤ (l + r) / 2 then
      let x ← togT O n X Y p q z l ((l + r) / 2) k.2.1
      let y ← newKers O n X Y p q z false ((l + r) / 2) k.1 x.1 k.2.2
      return (.node y.1 x.1 k.2.2, y.2)
    else
      let x ← togT O n X Y p q z ((l + r) / 2) r k.2.2
      let y ← newKers O n X Y p q z false ((l + r) / 2) k.1 k.2.1 x.1
      return (.node y.1 k.2.1 x.1, y.2)
  else
    let y ← newKers O n X Y p q z true l k.1 .nil .nil
    return (.node y.1 .nil .nil, y.2)
termination_by (r - l).toNat
decreasing_by all_goals omega

end DynLIS.CubeBlock.K6
