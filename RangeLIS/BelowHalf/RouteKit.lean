module

public import RangeLIS.BelowHalf.PieceSpec

/-!
# Range LIS with both operations below `√n`, parts 8 and 9: small pieces as abstract objects (definitions only)

The routes and the replay need only the following of a small piece.

**A piece** has a strip of columns `(x₀, x₁]` and heights `a … b` (`Frame`). A *version* `γ` of its geometry belongs to a list of points. For a start `l` and weights `w` its
output at `j` is `thru H l w j = max { w t + H(t, j) : l ≤ t ≤ j }` where `H = strip Z x₀ x₁`. A *private name* `ν` is a state for one start and one vector of weights;
a *ticket* `τ` leads from a version to the next. A *root* `ρ` is a vector at a cut between two pieces.

**A change** (`Wave`) is one more or one less on one interval, which may be empty or stick out.

**Contract** (`Kit.Good`). `κ` bounds all direct operations, `T` is the lifetime. Common work of one edit: `κ T`. Installation with at most `T` names: `κ (m + T)`. A ticket
can be applied to **every** name that is right at its source version, whatever its weights are, so to a private copy too. `cov F Z₀ Z` is the event for a piece
installed on `Z₀` that has now the points `Z`; it is asked at the installation and at every edit.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open Piece (sign Turns)

/-! ### Changes and maxima -/

/-- One more (`up`) or one less on `lo … hi`. No change if `hi < lo`. -/
structure Wave where
  up : Bool
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

/-- The change at one place: `-1`, `0` or `1`. -/
def Wave.at (e : Wave) (t : ℤ) : ℤ := if e.lo ≤ t ∧ t ≤ e.hi then sign e.up else 0

/-- No change. -/
def Wave.none : Wave := ⟨true, 1, 0⟩

/-- `max { w t + H t j : l ≤ t ≤ j }`, and `0` if there is no such `t`. -/
def thru (H : ℤ → ℤ → ℤ) (l : ℤ) (w : ℤ → ℤ) (j : ℤ) : ℤ :=
  if h : l ≤ j then (Finset.Icc l j).sup' ⟨l, Finset.mem_Icc.2 ⟨le_rfl, h⟩⟩ fun t => w t + H t j else 0

/-! ### The abstract piece -/

/-- Columns `(x₀, x₁]`, heights `a … b`. -/
structure Frame where
  x₀ : ℤ
  x₁ : ℤ
  a : ℤ
  b : ℤ
deriving DecidableEq, Repr

/-- The points in the frame. -/
def Frame.box (F : Frame) (Z : List Point) : List Point := boxOf (F.x₀, F.a) (F.x₁, F.b) Z

structure Kit (ρ γ τ ν : Type) where
  /-- one entry of a vector at a cut -/
  rd : ρ → ℤ → Steps ℤ
  /-- one change of such a vector -/
  fix : ρ → Wave → Steps ρ
  /-- installation on points, with one name for each start and vector of the list -/
  build : Frame → List (ℤ × ρ) → List Point → Steps (γ × List ν)
  /-- the common work of one edit: the next version, and the ticket -/
  edit : γ → Point → Bool → Steps (γ × τ)
  /-- a ticket for one name, and the change of its output -/
  apply : τ → ν → Steps (ν × Wave)
  /-- a change of the weights of one name, and the change of its output -/
  shift : γ → ν → Wave → Steps (ν × Wave)
  /-- `H(i, j)`, without a name -/
  raw : γ → ℤ → ℤ → Steps ℤ

/-- What the values stand for. -/
structure KitInv (ρ γ τ ν : Type) where
  /-- the vector `w` on `l … b` -/
  vec : ρ → ℤ → ℤ → (ℤ → ℤ) → Prop
  /-- a version of the piece on `F` for the points `Z`, after so many edits -/
  geo : γ → Frame → List Point → ℕ → Prop
  /-- the points at the installation -/
  base : γ → List Point
  /-- the ticket leads from the first version to the second one -/
  tick : τ → γ → List Point → γ → List Point → Prop
  /-- the name is right for this version, these points, the start `l` and the weights `w` -/
  name : γ → List Point → ν → ℤ → (ℤ → ℤ) → Prop

/-- What a frame and its points have to satisfy. -/
structure Frame.Good (F : Frame) (n : ℕ) (Z : List Point) : Prop where
  cols : F.x₀ ≤ F.x₁ ∧ F.x₁ - F.x₀ ≤ n
  heights : 0 ≤ F.a ∧ F.a ≤ F.b ∧ F.b ≤ n
  sorted : Sorted Z
  apart : (Z.map Prod.snd).Nodup
  inside : ∀ z ∈ Z, (F.x₀ < z.1 ∧ z.1 ≤ F.x₁) ∧ F.a < z.2 ∧ z.2 ≤ F.b

/-- The vectors at an installation: later names start later, no vector decreases, and the differences increase. -/
structure Feeds (F : Frame) (ls : List (ℤ × (ℤ → ℤ))) : Prop where
  range : ∀ p ∈ ls, F.a ≤ p.1 ∧ p.1 ≤ F.b
  rise : ∀ p ∈ ls, ∀ t, p.1 ≤ t → t + 1 ≤ F.b → p.2 t ≤ p.2 (t + 1)
  pair : ls.Pairwise fun p p' => p.1 ≤ p'.1 ∧ ∀ t u, p'.1 ≤ t → t ≤ u → u ≤ F.b → p.2 u + p'.2 t ≤ p.2 t + p'.2 u

variable {ρ γ τ ν : Type}

/-- Two lists of the same length, related place by place. -/
abbrev Match {α β : Type} (R : α → β → Prop) (l : List α) (l' : List β) : Prop := List.Forall₂ R l l'

/-- **The contract.** `n` bounds coordinates. -/
structure Kit.Good (K : Kit ρ γ τ ν) (V : KitInv ρ γ τ ν) (cov : Frame → List Point → List Point → Prop) (n T κ : ℕ) : Prop where
  pos : 1 ≤ κ ∧ 1 ≤ T
  -- vectors at cuts
  vec_congr : ∀ {r l b w w'}, V.vec r l b w → (∀ t, l ≤ t → t ≤ b → w t = w' t) → V.vec r l b w'
  rd : ∀ {r l b w t}, V.vec r l b w → l ≤ t → t ≤ b → (K.rd r t).val = w t ∧ (K.rd r t).cost ≤ κ
  fix : ∀ {r l b w} (e : Wave), V.vec r l b w → V.vec (K.fix r e).val l b (fun t => w t + e.at t) ∧ (K.fix r e).cost ≤ κ
  -- installation
  build : ∀ {F : Frame} {Z : List Point} {ins : List (ℤ × ρ)} {ls : List (ℤ × (ℤ → ℤ))}, F.Good n Z → Z.length ≤ 2 * T ^ 2 → ins.length ≤ T → cov F Z Z → Feeds F ls →
    Match (fun i p => i.1 = p.1 ∧ V.vec i.2 p.1 F.b p.2) ins ls → let r := K.build F ins Z
    (V.geo r.val.1 F Z 0 ∧ V.base r.val.1 = Z ∧ Match (fun x p => V.name r.val.1 Z x p.1 p.2) r.val.2 ls) ∧ r.cost ≤ κ * (Z.length + T)
  -- without a name
  raw : ∀ {g F Z k i j}, V.geo g F Z k → F.a ≤ i → i ≤ j → j ≤ F.b → (K.raw g i j).val = strip Z F.x₀ F.x₁ i j ∧ (K.raw g i j).cost ≤ κ * T
  -- one edit
  edit : ∀ {g F Z Z' k} (z : Point) (up : Bool), V.geo g F Z k → k < T → Turns up z Z Z' → F.Good n Z' → cov F (V.base g) Z' → let r := K.edit g z up
    (V.geo r.val.1 F Z' (k + 1) ∧ V.base r.val.1 = V.base g ∧ V.tick r.val.2 g Z r.val.1 Z') ∧ r.cost ≤ κ * T
  -- names
  name_congr : ∀ {g F Z k x l w w'}, V.geo g F Z k → V.name g Z x l w → (∀ t, l ≤ t → t ≤ F.b → w t = w' t) → V.name g Z x l w'
  shift : ∀ {g F Z k x l w} (e : Wave), V.geo g F Z k → V.name g Z x l w → let r := K.shift g x e
    (V.name g Z r.val.1 l (fun t => w t + e.at t) ∧
      ∀ j, l ≤ j → j ≤ F.b → thru (strip Z F.x₀ F.x₁) l (fun t => w t + e.at t) j = thru (strip Z F.x₀ F.x₁) l w j + r.val.2.at j) ∧ r.cost ≤ κ
  apply : ∀ {t g g' F Z Z' k k' x l w}, V.geo g F Z k → V.geo g' F Z' k' → V.tick t g Z g' Z' → V.name g Z x l w → let r := K.apply t x
    (V.name g' Z' r.val.1 l w ∧ ∀ j, l ≤ j → j ≤ F.b → thru (strip Z' F.x₀ F.x₁) l w j = thru (strip Z F.x₀ F.x₁) l w j + r.val.2.at j) ∧ r.cost ≤ κ

/-! ### One name through a row of pieces -/

/-- One name at one piece: the last column of the piece, its version, the vector at its left cut, the state of the name. -/
structure Cell (ρ γ ν : Type) where
  b : ℤ
  ver : γ
  inp : ρ
  name : ν

/-- **A strand**: one name at all pieces from its first cut on, and its vector at the last cut. -/
structure Strand (ρ γ ν : Type) where
  cells : List (Cell ρ γ ν)
  out : ρ

/-- A change of the vector at the first cut of the cells, sent through all of them. Returned: the cells, the last vector and its change. -/
def wave (K : Kit ρ γ τ ν) : Wave → List (Cell ρ γ ν) → ρ → Steps (Strand ρ γ ν × Wave)
  | e, [], o => do
    tick
    let o' ← K.fix o e
    return (⟨[], o'⟩, e)
  | e, c :: cs, o => do
    tick
    if e.lo ≤ e.hi then
      let v ← K.fix c.inp e
      let x ← K.shift c.ver c.name e
      let r ← wave K x.2 cs o
      return (⟨⟨c.b, c.ver, v, x.1⟩ :: r.1.cells, r.1.out⟩, r.2)
    else return (⟨c :: cs, o⟩, e)

/-- An edit at column `x`: the ticket `t` to the version `g` at the piece with this column, and the change of its output through all later pieces. -/
def editAt (K : Kit ρ γ τ ν) (x : ℤ) (g : γ) (t : τ) : List (Cell ρ γ ν) → ρ → Steps (Strand ρ γ ν × Wave)
  | [], o => do tick; return (⟨[], o⟩, .none)
  | c :: cs, o => do
    tick
    if c.b < x then
      let r ← editAt K x g t cs o
      return (⟨c :: r.1.cells, r.1.out⟩, r.2)
    else
      let y ← K.apply t c.name
      let r ← wave K y.2 cs o
      return (⟨⟨c.b, g, c.inp, y.1⟩ :: r.1.cells, r.1.out⟩, r.2)

/-! ### The synthetic weights of one start, and their replay -/

/-- The weights of the level `v`: `min(0, v - q(t))`. For the start `i` of a query `v = q(i)`. -/
def level (q : ℤ → ℤ) (v t : ℤ) : ℤ := min 0 (v - q t)

/-- **The change of the weights of the start `i`** when `q` changes by `e`; `l` is the first height. -/
def turned (l i : ℤ) (e : Wave) : Wave := if i < e.lo then .none else if i ≤ e.hi then ⟨e.up, l, e.lo - 1⟩ else ⟨!e.up, e.lo, e.hi⟩

/-- One phase in the log: the change of `q`, the column of the edit, the next version and the ticket. -/
structure Entry (γ τ : Type) where
  dq : Wave
  x : ℤ
  ver : γ
  tkt : τ

/-- One phase for a private copy: first the change of its weights through the old pieces, then the ticket. -/
def Entry.play (K : Kit ρ γ τ ν) (l i : ℤ) (E : Entry γ τ) (s : Strand ρ γ ν) : Steps (Strand ρ γ ν) := do
  let r ← wave K (turned l i E.dq) s.cells s.out
  let r' ← editAt K E.x E.ver E.tkt r.1.cells r.1.out
  return r'.1

/-- **The replay**: the log, last phase first, for the copy `s`. The oldest phase is played first. -/
def replay (K : Kit ρ γ τ ν) (l i : ℤ) : List (Entry γ τ) → Strand ρ γ ν → Steps (Strand ρ γ ν)
  | [], s => do tick; return s
  | E :: Es, s => do
    tick
    let s' ← replay K l i Es s
    E.play K l i s'

/-- **The capture**: strands for the levels `k`, `k - 1`, …, `0` of `q` on `l … c`, from that of level `k`. -/
def sweep (K : Kit ρ γ τ ν) (q : ℤ → Steps ℤ) (l c : ℤ) : ℕ → Strand ρ γ ν → Steps (List (Strand ρ γ ν))
  | 0, s => do tick; return [s]
  | k + 1, s => do
    tick
    let i ← DynLIS.CubeBlock.K3.first l c fun t => do let v ← q t; return decide (v ≤ k)
    let r ← wave K ⟨false, l, i - 1⟩ s.cells s.out
    let ss ← sweep K q l c k r.1
    return s :: ss

end RangeLIS.BelowHalf.Route
