module

public import RangeLIS.BelowHalf.RouteChunks

/-!
# Range LIS with both operations below `√n`, parts 8 and 9: a small piece as a `Kit`, the programs (definitions only)

Statement and proof: `pieceKit` in `PieceKit.lean`.

**A version** (`Ver`) keeps what the installation was given: the piece, its points `Z₀` (the list itself, nothing is copied) and the array of starts and roots. The readers `Ink` and the
`Setup` are functions of these three, so every later operation gets the same readers. An edit replaces only the geometry `g`. The inputs of the `Setup` are, by definition, what the readers
return; that these are the vectors of the caller is needed only at the installation and for the weights of the first names.

**A ticket** is the version before the edit, the ticket of the piece and the direction. **A name** is its number and its state.

One reading of an input is one step more than one reading of a vector.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route.OfPiece

open Steps WaveLIS
open Piece (Spot PieceOps PieceInv Ink Setup Covered)

variable {ι γ τ ν ρ : Type}

/-! ### Readers -/

/-- The start of the name `i`. -/
def lowS (R : Array (ℤ × ρ)) (i : ℤ) : Steps ℤ := do
  tick
  match R[i.toNat]? with
  | some p => return p.1
  | none => return 0

/-- The weight of the name `i` at the height `t`. -/
def wtS (U : Vecs ρ) (R : Array (ℤ × ρ)) (i t : ℤ) : Steps ℤ := do
  tick
  match R[i.toNat]? with
  | some p => U.rd p.2 t
  | none => return 0

def ink (U : Vecs ρ) (R : Array (ℤ × ρ)) : Ink := ⟨wtS U R, lowS R⟩

/-! ### Values -/

structure Ver (ι γ ρ : Type) where
  q : Spot
  Z₀ : List Point
  roots : Array (ℤ × ρ)
  s : ι
  g : γ

structure Tkt (ι γ ρ τ : Type) where
  old : Ver ι γ ρ
  t : τ
  up : Bool

/-- Number and state. -/
structure Nm (ν : Type) where
  i : ℤ
  v : ν

/-- What was given at the installation. `κ₀` bounds one reading of a vector. -/
def Ver.setup (U : Vecs ρ) (κ₀ : ℕ) (g : Ver ι γ ρ) : Setup :=
  ⟨g.q, g.Z₀, ink U g.roots, κ₀ + 1⟩

/-! ### Programs -/

/-- The first states of the names `i`, `i + 1`, …, one for each root. -/
def names (O : PieceOps ι γ τ ν) (q : Spot) (I : Ink) (s : ι) : ℕ → List (ℤ × ρ) → Steps (List (Nm ν))
  | _, [] => do tick; return []
  | i, _ :: is => do
    tick
    let v ← O.name q I s i
    let r ← names O q I s (i + 1) is
    return ⟨i, v⟩ :: r

/-- `q` is the piece; its names are numbered here, one for each root. -/
def build (O : PieceOps ι γ τ ν) (U : Vecs ρ) (q : Spot) (ins : List (ℤ × ρ)) (Z : List Point) : Steps (Ver ι γ ρ × List (Nm ν)) := do
  let R ← toArrayL ins
  let q : Spot := { q with n0 := 0, n1 := (R.size : ℤ) - 1 }
  let r ← O.build q (ink U R) Z
  let xs ← names O q (ink U R) r.1 0 ins
  return (⟨q, Z, R, r.1, r.2⟩, xs)

def edit (O : PieceOps ι γ τ ν) (g : Ver ι γ ρ) (z : Point) (up : Bool) : Steps (Ver ι γ ρ × Tkt ι γ ρ τ) := do
  let r ← O.edit g.q g.s g.g z up
  return ({ g with g := r.1 }, ⟨g, r.2, up⟩)

def apply (O : PieceOps ι γ τ ν) (U : Vecs ρ) (t : Tkt ι γ ρ τ) (x : Nm ν) : Steps (Nm ν × Wave) := do
  let r ← O.apply t.old.q (ink U t.old.roots) t.old.s t.t x.v
  return (⟨x.i, r.1⟩, ⟨t.up, r.2.1, r.2.2⟩)

def shift (O : PieceOps ι γ τ ν) (U : Vecs ρ) (g : Ver ι γ ρ) (x : Nm ν) (e : Wave) : Steps (Nm ν × Wave) := do
  let r ← O.shift g.q (ink U g.roots) g.s g.g x.v e.up e.lo e.hi
  return (⟨x.i, r.1⟩, ⟨e.up, r.2.1, r.2.2⟩)

/-- **The small piece as a kit.** -/
def kit (O : PieceOps ι γ τ ν) (U : Vecs ρ) (n T : ℕ) (ws : List ℕ) : Kit ρ (Ver ι γ ρ) (Tkt ι γ ρ τ) (Nm ν) where
  rd := U.rd
  fix := U.fix
  build F ins Z := build O U (spotOf n T ws F 0) ins Z
  edit := edit O
  apply := apply O U
  shift := shift O U
  raw g i j := O.raw g.q g.s g.g i j

/-! ### What the values stand for -/

/-- The version `g` belongs to the frame `F` and the points `Z`, after `k` edits. The certificate holds for `Z`. -/
structure Geo (V : PieceInv ι γ τ ν) (U : Vecs ρ) (n T : ℕ) (ws : List ℕ) (κ₀ : ℕ) (g : Ver ι γ ρ) (F : Frame) (Z : List Point) (k : ℕ) : Prop where
  spot : g.q = spotOf n T ws F g.roots.size
  good : (g.setup U κ₀).Good
  small : g.Z₀.length ≤ 2 * T ^ 2
  sure : Covered g.q g.Z₀ Z
  geo : V.geo (g.setup U κ₀) g.s g.g Z k

/-- The ticket leads from `g` with the points `Z` to `g'` with the points `Z'`; both have the same installation. -/
structure Leads (V : PieceInv ι γ τ ν) (U : Vecs ρ) (κ₀ : ℕ) (t : Tkt ι γ ρ τ) (g : Ver ι γ ρ) (Z : List Point) (g' : Ver ι γ ρ) (Z' : List Point) : Prop where
  old : t.old = g
  new : g' = { g with g := g'.g }
  tick : V.tick (g.setup U κ₀) g.s t.t t.up Z Z'

/-- The name has the start `l`, and its state is right for some vector that is `w` from `l` on. -/
structure Right (V : PieceInv ι γ τ ν) (U : Vecs ρ) (κ₀ : ℕ) (g : Ver ι γ ρ) (Z : List Point) (x : Nm ν) (l : ℤ) (w : ℤ → ℤ) : Prop where
  num : g.q.n0 ≤ x.i ∧ x.i ≤ g.q.n1
  start : (lowS g.roots x.i).val = l
  name : ∃ β, (∀ t, l ≤ t → t ≤ g.q.b → β t = w t) ∧ V.name (g.setup U κ₀) g.s x.i β Z x.v

def inv (V : PieceInv ι γ τ ν) (U : Vecs ρ) (vec : ρ → ℤ → ℤ → (ℤ → ℤ) → Prop) (n T : ℕ) (ws : List ℕ) (κ₀ : ℕ) : KitInv ρ (Ver ι γ ρ) (Tkt ι γ ρ τ) (Nm ν) where
  vec := vec
  geo := Geo V U n T ws κ₀
  base := Ver.Z₀
  tick := Leads V U κ₀
  name := Right V U κ₀

end RangeLIS.BelowHalf.Route.OfPiece
