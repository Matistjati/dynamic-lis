import RangeLIS.Short.ClaimsLow

/-!
# Short proof, contract 15: the program of a crossing unit

**Paper:** `sec:sizes` ("A crossing unit belongs to the pairs `h₋ ≤ x < μ ≤ z ≤ h₊` of its node. We divide them by lem:cells with the threshold `V` … It contains …"), eq:quota, lem:dense.

| words of the text | here |
|---|---|
| "at most one low rectangle and `≲ 1` high ones, with layers" | `Cell`, found once at the birth by a program `cells`; `CellsOk` says what it must give |
| "for each layer a leg calculation for the second legs, with the pivots as sources, and one in the turned grid for the first legs, both with the slab of the group and the heights `[x₁,z₂]` of the rectangle" | `LayerSt`, `sndGivenT`, `fstGivenT` |
| "The turned grid reverses an ordered list. So the helper of the first legs is that of a leg calculation in the turned grid" | `Side.mirror`; the pivot `p` of `w` is the source `w + 1 - p` there |
| "for the low rectangle the low calculation and the divider calculation" | `lowOf` (contract 14) |
| eq:quota: `u x ≤ δ Λ`, `W ≤ S/(2g)` | in `CellsOk`: dense at all dates of the life, `2 g W ≤ S` |

The terms have the names `0, 1, …`; they never change in the life of the unit, so `act` returns no new names.
**Known**: `MText.lem_cells`, `MText.lem_cells_time` (thresholds that are multiples of `M`: `V = M (2 S g x)`), `MText.lem_dense` with `AllDense`, in which `W.Ok b` is a consequence (`Truth.Ok`).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.BelowHalf.Sel (Marks)
open RangeLIS.Curve (Screen Entry revT)
open RangeLIS.Curve.Low (turnPtsT)
open RangeLIS.Curve.Ind (Truth Place Seed)
open RangeLIS.Curve.Text (L)
open Pass (Term)

/-! ### The rectangles -/

/-- One rectangle of the crossing: `none` low, `some` the pivots of each layer by increasing heights.  `rows`, `points` as in `TermView`. -/
structure Cell where
  box : Term
  layers : Option (List (List PaperText.Below.Pt))
  rows : List ℤ
  points : ℕ

/-- Pivots without legs. -/
def bare (ps : List PaperText.Below.Pt) : LayerView := ⟨ps.toArray, idleSide, idleSide⟩

/-- The lives of a crossing unit, with any number of points. -/
def CrossLife (W : Truth) (r : Life) : Prop := r.G.src = [] ∧ (r.G.I.d < r.G.mid ∧ r.G.mid ≤ r.G.I.e) ∧ r.G.x = sizeOf r.G.N.S r.G.Z.length ∧ r.Quota W

/-- One right cell, with a number `ω`. -/
structure Cell.Ok (c : Cell) (W : Truth) (r : Life) (ω : ℕ) : Prop where
  box : (r.G.I.d ≤ c.box.X₀ ∧ c.box.X₀ ≤ c.box.X₁ ∧ c.box.X₁ < r.G.mid) ∧ r.G.mid ≤ c.box.C₀ ∧ c.box.C₀ ≤ c.box.C₁ ∧ c.box.C₁ ≤ r.G.I.e
  low : c.layers = none → (c.box.X₁ = r.G.mid - 1 ∧ c.box.C₀ = r.G.mid) ∧ ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → transAt W r.G.I D c.box.X₀ c.box.C₁ ≤ (5 * Curve.Sample.bins W.n * r.G.N.S * r.G.N.g * r.G.x : ℕ)
  many : ∀ ls, c.layers = some ls → 1 ≤ ls.length ∧ ls.length ≤ ω
  pivots : ∀ ls, c.layers = some ls → ∀ ps ∈ ls, 2 * r.G.N.g * ps.length ≤ r.G.N.S ∧ Marks r.G.I.a r.G.I.b 1 (bare ps).W (bare ps).mk' ∧ ps.Pairwise (fun p q => p.2 < q.2) ∧ (∀ p ∈ ps, c.box.X₀ < p.2 ∧ p.2 ≤ c.box.C₁)
  /-- lem:dense, "at all dates until more than `δ Λ` events have concerned it" -/
  dense : ∀ ls, c.layers = some ls → ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → Dense W r.G.I (ls.map bare) c.box D
  /-- eq:pivots; `S ≤ Λ`, since a high rectangle has a score above `V = 2 M S g x`: so `W ≲ points / S` (`ViewClaims.size`) also for a small crossing -/
  thin : ∀ ls, c.layers = some ls → ∃ Λ : ℕ, r.G.N.S ≤ Λ ∧ (∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → transAt W r.G.I D c.box.X₀ c.box.C₁ ≤ Λ) ∧ ∀ ps ∈ ls, ps.length * Λ ≤ ω * c.points
  rows : c.rows.Pairwise (· < ·) ∧ ∀ x, x ∈ c.rows ↔ c.box.Site x ∧ (x = c.box.X₁ ∨ ∃ q ∈ r.G.I.pop W r.G.I.D₀, q.2 = x + 1)
  points : ((r.G.I.pop W r.G.I.D₀).filter fun q => c.box.X₀ < q.2 ∧ q.2 ≤ c.box.C₁).card ≤ c.points ∧ c.points ≤ 2 * W.n

/-- **lem:cells with eq:pivots, lem:dense and eq:quota**, about the program that a crossing unit calls at its birth. -/
def CellsOk (cells : Given → Steps (List Cell)) : Prop := ∀ b, ∃ a, ∀ (H : ℕ) (W : Truth) (r : Life), r.Ok W ⟨b, W.n, H⟩ → 2 ≤ W.n → CrossLife W r →
  let c := cells r.G
  (∀ q ∈ c.val, q.Ok W r (L W.n ^ a)) ∧ (c.val.filter fun q => q.layers.isNone).length ≤ 1 ∧ c.val.length ≤ L W.n ^ a ∧
    (∀ x z, Crosses r.G.I r.G.mid x z → ∃! i : ℕ, ∃ q : Cell, c.val[i]? = some q ∧ q.box.Site x ∧ q.box.End z) ∧
    (c.val.map fun q => q.points).sum ≤ L W.n ^ a * r.G.Z.length ∧ c.cost ≤ L W.n ^ a * (1 + r.G.Z.length)

/-! ### Legs in the turned grid -/

/-- The screen of `D' x p = D (w + 1 - p) (n - x)`. -/
def Screen.mirror (w n : ℤ) (Q : Screen) : Screen where
  points l := do
    let l ← revT l []
    let l ← mapL (fun x : ℤ × ℤ => (w + 1 - x.2, n - x.1)) l
    let r ← Q.points l
    revT r []
  test l := do
    let l ← revT l []
    let l ← mapL (fun b : Curve.Box => (⟨w + 1 - b.c₂, w + 1 - b.c₁, n - b.r₂, n - b.r₁⟩ : Curve.Box)) l
    let r ← Q.test l
    revT r []

/-- First legs from the legs in the turned grid. -/
def Side.mirror (w n : ℤ) (s : Side) : Side :=
  ⟨fun x p => do tick; s.old (w + 1 - p) (n - x), fun x p => do tick; s.new (w + 1 - p) (n - x), Screen.mirror w n s.diff, fun b => do tick; s.flat ⟨w + 1 - b.c₂, w + 1 - b.c₁, n - b.r₂, n - b.r₁⟩⟩

/-! ### The program -/

/-- One layer: the calculations for the first and the second legs. -/
structure LayerSt (B : SMaker) where
  ps : Array PaperText.Below.Pt
  fst : Chair B
  snd : Chair B

/-- A term with its supplier. -/
structure CellSt (B Lw : SMaker) where
  c : Cell
  size : ℕ
  body : Chair Lw ⊕ List (LayerSt B)

structure CrossState (B Lw : SMaker) where
  G : Given
  cells : Array (CellSt B Lw)

variable {B Lw : SMaker}

/-- The heights `(X₀, C₁]` of the rectangle, in the slab of the group; `mid`: the divider for a low rectangle.  The divider is `C₀`: `X₁ < C₀`, and a low rectangle has the starts `X₀ … X₁ = C₀ - 1`, since it is closed under smaller intervals. -/
def cellGivenT (G : Given) (t : Term) : Steps Given := do
  let Z ← filterL (fun q => decide (t.X₀ < q.2 ∧ q.2 ≤ t.C₁)) G.Z
  return ⟨G.N, G.sd, ⟨G.I.g, G.I.a, G.I.b, t.X₀, t.C₁, G.I.D₀⟩, Z, [], 0, G.x, t.C₀⟩

def layerT (B : SMaker) (g : Given) (ps : List PaperText.Below.Pt) : Steps (LayerSt B) := do
  let snd ← chairT B { g with src := ps, i₀ := 1 }
  let n : ℤ := g.sd.n
  let X : ℤ := g.sd.X
  let Z ← turnPtsT X n g.Z []
  let qs ← revT ps []
  let qs ← mapL (fun p : PaperText.Below.Pt => (X - p.1, n - p.2)) qs
  let J : Place := ⟨!g.I.g, X - g.I.b, X - g.I.a, n - g.I.e, n - g.I.d, g.I.D₀⟩
  let fst ← chairT B { g with I := J, Z := Z, src := qs, i₀ := 1 }
  let a ← toArrayL ps
  return ⟨a, fst, snd⟩

def cellT (B Lw : SMaker) (G : Given) (c : Cell) : Steps (CellSt B Lw) := do
  let g ← cellGivenT G c.box
  match c.layers with
  | none => let s ← chairT Lw g; return ⟨c, 1, .inl s⟩
  | some ls =>
    let l ← stepsT (layerT B g) ls
    let k ← stepsT (fun y : LayerSt B => do tick; return y.ps.size) l
    return ⟨c, 1 + k.sum, .inr l⟩

def LayerSt.step (sd : Seed) (g : Bool) (D : ℕ) (c : Cmd) (y : LayerSt B) : Steps (LayerSt B) := do
  let u ← y.fst.step sd g D c
  let v ← y.snd.step sd g D c
  return ⟨y.ps, u, v⟩

def CellSt.step (sd : Seed) (g : Bool) (D : ℕ) (c : Cmd) (y : CellSt B Lw) : Steps (CellSt B Lw) := do
  tick
  match y.body with
  | .inl s => let s ← s.step sd g D c; return { y with body := .inl s }
  | .inr ls => let ls ← stepsT (LayerSt.step sd g D c) ls; return { y with body := .inr ls }

/-- The term of the view.  `mapL` is not needed: the number of layers is `≲ 1`. -/
def CellSt.view (n : ℕ) (y : CellSt B Lw) : TermView :=
  ⟨y.c.box, false, match y.body with
    | .inl s => .ord s.side
    | .inr ls => .high (ls.map fun l => ⟨l.ps, l.fst.side.mirror l.ps.size n, l.snd.side⟩), y.c.rows, y.size, y.c.points⟩

/-- The numbers `0, …, k - 1` before the list `l`, one step for each. -/
def cellNums : ℕ → List ℕ → Steps (List ℕ)
  | 0, l => do tick; return l
  | k + 1, l => do tick; cellNums k (k :: l)

/-- The names of the cells with a property. -/
def CrossState.named (s : CrossState B Lw) (p : CellSt B Lw → Bool) : Steps (List ℕ) := do
  let I ← cellNums s.cells.size []
  filterL (fun i => (s.cells[i]?).any p) I

/-- Has an event concerned the cell since the last save?  All layers of a cell have the same slab and the same heights: the first one is enough. -/
def CellSt.busy (y : CellSt B Lw) : Bool := match y.body with
  | .inl s => decide (0 < s.k)
  | .inr (l :: _) => decide (0 < l.snd.k)
  | .inr [] => false

def CrossState.view (s : CrossState B Lw) : GView where
  all := s.named fun _ => true
  term j := do
    tick
    match s.cells[j]? with
    | some y => let _ ← stepsT (fun _ => do tick; return ()) (match y.body with | .inl _ => [] | .inr ls => ls); return some (y.view s.G.sd.n)
    | none => return none
  ends z := s.named fun y => decide (y.c.box.C₀ ≤ z ∧ z ≤ y.c.box.C₁)
  sites x := s.named fun y => decide (y.c.box.X₀ ≤ x ∧ x ≤ y.c.box.X₁)
  marked := s.named CellSt.busy
  legs := idleSide

/-- **A crossing unit** from a program for the cells, a leg calculation `B` and a low calculation `Lw`. -/
def crossOf (cells : Given → Steps (List Cell)) (B Lw : SMaker) : GMaker where
  State := CrossState B Lw
  birth G := do
    let cs ← cells G
    let ys ← stepsT (cellT B Lw G) cs
    let ys ← toArrayL ys
    return ⟨G, ys⟩
  act s D c := do
    let ys ← stepsT (CellSt.step s.G.sd s.G.I.g D c) s.cells.toList
    let ys ← toArrayL ys
    return (⟨s.G, ys⟩, [])
  view := CrossState.view

/-! `CrossOk (crossOf cells)` is `cross_ok'` in `CrossMain.lean`. -/

end RangeLIS.Short
