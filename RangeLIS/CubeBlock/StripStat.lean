module

public import RangeLIS.CubeBlock.StripDefs

/-!
# The transfer matrix of one strip: the static build, and the operations `stripOps` (definitions only)

The comment in `StripDefs.lean` explains the build. `stat` returns the cells of a kernel with the label of a point, as `ant` gives them.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K6

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps WaveLIS DirectLIS
open K3 (first)

variable {δ : Type}

/-- The edge of a cut that crosses the position `x`, and the one that crosses the key `y`. -/
def edgeX (X Y : ℤ) (p : Eye) (x : ℤ) : Run ℤ := first (-X) (Y - 1) fun s => do
  let a ← p (s + 1)
  return decide (a < x)

def edgeY (X Y : ℤ) (p : Eye) (y : ℤ) : Run ℤ := first (-X) (Y - 1) fun s => do
  let a ← p (s + 1)
  return decide (y ≤ a + s + 1)

/-- An entry when `z` is the only point. -/
def oneE (p q : Eye) (z : Point) (s t : ℤ) : Run ℤ := do
  let a ← p s
  let b ← q t
  return if a < z.1 ∧ a + s < z.2 ∧ z.1 ≤ b ∧ z.2 ≤ b + t then 1 else - max 0 (a - b) - max 0 (a + s - (b + t))

def oneCells (X Y : ℤ) (p q : Eye) (z : Point) : Run Cells := do
  let e ← edgeX X Y p z.1
  let e' ← edgeY X Y p z.2
  let c ← strand (oneE p q z) (-X) Y e
  let c' ← strand (oneE p q z) (-X) Y e'
  return [(e, c), (e', c')]

/-- The cells that join equal labels, for the labels of the points `Z`. -/
def ids (X Y : ℤ) (p q : Eye) : List Point → Run Cells
  | [] => do tick; return []
  | z :: Z => do
    tick
    let e ← edgeX X Y p z.1
    let c ← edgeX X Y q z.1
    let e' ← edgeY X Y p z.2
    let c' ← edgeY X Y q z.2
    let l ← ids X Y p q Z
    return (e, c) :: (e', c') :: l

/-- The product of two kernels given by their cells on the same labels; all edges are below `2 ^ B - X`. -/
def glue (B : ℕ) (X : ℤ) (x y : Cells) : Run Cells := do
  let a ← mapL (fun c => ((c.1 + X).toNat, some (c.2 + X).toNat)) x
  let b ← mapL (fun c => ((c.2 + X).toNat, some (c.1 + X).toNat)) y
  let na ← lenL a
  let nb ← lenL b
  let a ← ofPair (msort KP.fstLe na a)
  let b ← ofPair (msort KP.fstLe nb b)
  let r ← ofPair (ant B 0 a b)
  mapL (fun e => ((e.1 : ℤ) - X, ((e.2.getD 0 : ℕ) : ℤ) - X)) r.1

/-- The cells of the kernel between the lines at `l` and `r`, clamped to the strip; `Z` are the points with positions in `(l, r]`. -/
def stat (B : ℕ) (X Y : ℤ) (p q : Eye) (l r : ℤ) (Z : List Point) : Run Cells := do
  tick
  match Z with
  | [] => return []
  | [z] => oneCells X Y (clampE p q l) (clampE p q r) z
  | Z =>
    if h : l + 1 < r then
      let u ← filterL (fun z => decide (z.1 ≤ (l + r) / 2)) Z
      let v ← filterL (fun z => decide ((l + r) / 2 < z.1)) Z
      let x ← stat B X Y p q l ((l + r) / 2) u
      let y ← stat B X Y p q ((l + r) / 2) r v
      let x' ← ids X Y (clampE p q l) (clampE p q ((l + r) / 2)) v
      let y' ← ids X Y (clampE p q ((l + r) / 2)) (clampE p q r) u
      let x ← appendL x x'
      let y ← appendL y y'
      glue B X x y
    else return []
termination_by (r - l).toNat
decreasing_by all_goals omega

/-- The column edge with the label of the row edge `e`. -/
def twin (X Y : ℤ) (p q : Eye) (e : ℤ) : Run ℤ := do
  let a ← p e
  let b ← p (e + 1)
  if b < a then edgeX X Y q a else edgeY X Y q (a + e + 1)

/-- Store the cells, minus the cells without points. -/
def fill (O : DomOps δ) (X Y : ℤ) (p q : Eye) : Cells → δ → Run δ
  | [], w => do tick; return w
  | x :: l, w => do
    tick
    let c ← twin X Y p q x.1
    let w ← O.add w x.1 x.2 1
    let w ← O.add w x.1 c (-1)
    fill O X Y p q l w

def kerB (O : DomOps δ) (n B : ℕ) (X Y : ℤ) (p q : Eye) (Z : List Point) : Run δ := do
  let cs ← stat B X Y p q 0 X Z
  let w ← O.empty n
  fill O X Y p q cs w

/-- The node of the positions `(l, r]` with the points `Z`. -/
def buildT (O : DomOps δ) (n B : ℕ) (X Y : ℤ) (p q : Eye) (l r : ℤ) (Z : List Point) : Run (Tree δ) := do
  tick
  if Z.isEmpty then return .nil
  else
    let x ← kerB O n B X Y p q Z
    let y ← kerB O n B X Y p (topE X Y) Z
    let u ← kerB O n B X Y botE q Z
    let v ← kerB O n B X Y botE (topE X Y) Z
    if h : l + 1 < r then
      let A ← filterL (fun z => decide (z.1 ≤ (l + r) / 2)) Z
      let C ← filterL (fun z => decide ((l + r) / 2 < z.1)) Z
      let a ← buildT O n B X Y p q l ((l + r) / 2) A
      let b ← buildT O n B X Y p q ((l + r) / 2) r C
      return .node ⟨x, y, u, v⟩ a b
    else return .node ⟨x, y, u, v⟩ .nil .nil
termination_by (r - l).toNat
decreasing_by all_goals omega

/-- The number of binary digits. -/
def bits (m : ℕ) : Run ℕ := do
  tick
  if h : m = 0 then return 0
  else
    let b ← bits (m / 2)
    return b + 1
decreasing_by omega

/-- The state: the grid, how the cuts are read, the tree. -/
structure Strip (δ : Type) where
  n : ℕ
  X : ℤ
  Y : ℤ
  p : Eye
  q : Eye
  tree : Tree δ

end K6

open K6 in
/-- **The program of part 5.** -/
def stripOps {δ : Type} (O : DomOps δ) : StripOps (Strip δ) where
  build n X Y p q Z := do
    let B ← bits n
    let cs ← stat B X Y p q 0 X Z
    let T ← buildT O n B X Y p q 0 X Z
    return (⟨n, X, Y, p, q, T⟩, cs)
  read S s t := kread O S.p S.q S.tree.pq s t
  toggle S z := do
    let x ← togT O S.n S.X S.Y S.p S.q z 0 S.X S.tree
    return ({ S with tree := x.1 }, x.2.1, x.2.2)

end DynLIS.CubeBlock
