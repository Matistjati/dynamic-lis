module

public import RangeLIS.CubeBlock.SelDefs

/-!
# The shared selector of a strip: build and repair (definitions only)

The invariant that these programs keep, and why, is in the header of `SelDefs.lean`; the last definition is the record `selOps`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K5

open WaveLIS CubeOuter RangeLIS RangeLIS.Steps K3

variable {μ : Type}

/-! ### Build -/

/-- `cs` are the cells of the row edges inside `a … b`, by column. -/
def bld (M : MapOps μ) (o : Eyes) (g : Base) (cs : Cells) (a b : ℤ) : Run (Node μ) := do
  tick
  if h : a < b ∧ cs.isEmpty = false then
    let cl ← filterL (fun z => decide (z.1 < (a + b) / 2)) cs
    let cr ← filterL (fun z => decide ((a + b) / 2 < z.1)) cs
    let l ← bld M o g cl a ((a + b) / 2)
    let r ← bld M o g cr ((a + b) / 2 + 1) b
    let J ← colsOf o g a b
    let I ← srcsOf o g a b
    let θ ← M.const g.N 0
    if I.1 ≤ I.2 ∧ J.1 ≤ J.2 then
      let cc ← filterL (fun z => decide (J.1 ≤ z.2 ∧ z.2 < J.2)) cs
      let ev ← mapL (fun z => z.2 + 1) cc
      let θ ← sweep M (wins M o l r a b) I.1 (J.2 + 1) (J.1 :: ev) I.2 θ
      return .fork θ l r
    else return .fork θ l r
  else return .flat
termination_by (b - a).toNat
decreasing_by all_goals omega

def byCol (cs : Cells) : Run Cells := do
  let n ← lenL cs
  ofPair (msort (fun p q => decide (p.2 ≤ q.2)) n cs)

def buildS (M : MapOps μ) (X Y : ℤ) (o : Eyes) (src : List Point) (cs : Cells) : Run (Sel μ) := do
  let A ← toArrayL src
  let g : Base := ⟨X, Y, max (X + Y).toNat A.size, A⟩
  if A.size = 0 then return ⟨g, .flat⟩
  else
    let cs ← byCol cs
    let T ← bld M o g cs (-X) Y
    return ⟨g, T⟩

/-! ### Repair -/

/-- One of the row edges `x`, `y` is inside `a … b`. -/
def hot (x y a b : ℤ) : Bool := decide ((a ≤ x ∧ x < b) ∨ (a ≤ y ∧ y < b))

/-- The scores of source `i` changed by a constant between the row edges `x` and `y`. -/
def shift (M : MapOps μ) (o : Eyes) (g : Base) (i : ℕ) (x y : ℤ) : Node μ → ℤ → ℤ → Run (Node μ)
  | .flat, _, _ => do
    tick
    return .flat
  | .fork θ l r, a, b => do
    tick
    if hot x y a b then
      let l ← shift M o g i x y l a ((a + b) / 2)
      let r ← shift M o g i x y r ((a + b) / 2 + 1) b
      let J ← colsOf o g a b
      let I ← srcsOf o g a b
      if (I.1 ≤ i ∧ i ≤ I.2) ∧ J.1 ≤ J.2 then
        let t ← first J.1 J.2 fun t => wins M o l r a b i t
        let θ ← M.set θ i i t
        return .fork θ l r
      else return .fork θ l r
    else return .fork θ l r

def sourceS (M : MapOps μ) (o : Eyes) (s : Sel μ) (i : ℕ) (a b : ℤ) : Run (Sel μ) := do
  let T ← shift M o s.base i (a - 1) b s.root (-s.base.X) s.base.Y
  return ⟨s.base, T⟩

/-- The row edges of a point, and the first and last column that see it. -/
structure Edit where
  x : ℤ
  y : ℤ
  c₁ : ℤ
  c₂ : ℤ

/-- Table and halves; a flat stretch is opened. -/
def kids (M : MapOps μ) (g : Base) : Node μ → Run (μ × Node μ × Node μ)
  | .flat => do
    tick
    let θ ← M.const g.N 0
    return (θ, .flat, .flat)
  | .fork θ l r => do
    tick
    return (θ, l, r)

/-- `mv` are the moved cells and `box` the new cells at the box of the point, both of the row edges inside `a … b`; `box` by column. -/
def fix (M : MapOps μ) (o : Eyes) (g : Base) (d : Edit) (mv : List (ℤ × ℤ × ℤ)) (box : Cells) (T : Node μ) (a b : ℤ) : Run (Node μ) := do
  tick
  if h : a < b ∧ (hot d.x d.y a b = true ∨ mv.isEmpty = false) then
    let ml ← filterL (fun z => decide (z.1 < (a + b) / 2)) mv
    let mr ← filterL (fun z => decide ((a + b) / 2 < z.1)) mv
    let bl ← filterL (fun z => decide (z.1 < (a + b) / 2)) box
    let br ← filterL (fun z => decide ((a + b) / 2 < z.1)) box
    let K ← kids M g T
    let l ← fix M o g d ml bl K.2.1 a ((a + b) / 2)
    let r ← fix M o g d mr br K.2.2 ((a + b) / 2 + 1) b
    let J ← colsOf o g a b
    let I ← srcsOf o g a b
    if I.1 ≤ I.2 ∧ J.1 ≤ J.2 then
      if hot d.x d.y a b then
        let θ ← anew M (wins M o l r a b) J.1 J.2 (I.2 + 1 - I.1).toNat I.1 K.1
        return .fork θ l r
      else
        let cc ← filterL (fun z => decide (d.c₁ ≤ z.2 ∧ z.2 < d.c₂)) box
        let ev ← mapL (fun z => z.2 + 1) cc
        let θ ← patch M (wins M o l r a b) (d.c₁ :: ev) d.c₁ d.c₂ I J K.1
        return .fork θ l r
    else return .fork K.1 l r
  else return T
termination_by (b - a).toNat
decreasing_by all_goals omega

/-- Where the point `z` lies between the cuts. -/
def locate (o : Eyes) (g : Base) (z : Point) : Run Edit := do
  let x ← first (-g.X) g.Y fun w => do
    let p ← o.P w
    return decide (p < z.1)
  let y ← last (-g.X) g.Y fun w => do
    let p ← o.P w
    return decide (p + w < z.2)
  let c₁ ← first (-g.X) g.Y fun t => do
    let q ← o.Q t
    return decide (z.2 ≤ q + t)
  let c₂ ← last (-g.X) g.Y fun t => do
    let q ← o.Q t
    return decide (z.1 ≤ q)
  return ⟨x - 1, y, c₁, c₂⟩

def stripS (M : MapOps μ) (o : Eyes) (s : Sel μ) (z : Point) (mv : List (ℤ × ℤ × ℤ)) (box : Cells) : Run (Sel μ) := do
  if s.base.src.size = 0 then return s
  else
    let d ← locate o s.base z
    let box ← byCol box
    let T ← fix M o s.base d mv box s.root (-s.base.X) s.base.Y
    return ⟨s.base, T⟩

def selOps (M : MapOps μ) : SelOps (Sel μ) := ⟨fun _ => buildS M, probeS M, sourceS M, stripS M⟩

end DynLIS.CubeBlock.K5
