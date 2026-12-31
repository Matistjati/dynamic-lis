module

public import RangeLIS.BelowHalf.RouteDuoDefs

/-!
# Part 8: outer high terms and outer leaves, programs (definitions only)

Statements: `RouteCuts.lean` for the lists, `HighTerm*.lean` for the terms.

**A layer** has two families with two levels (`Duo`) on the span `(lo, hi]` of the term, with the marks of the layer as sources: `fwd` gives `B(p, j)` from the
marks to the right border, `rot` on the reflected grid gives `A(i, p)` from the left border to the marks. There is a main cut at every `R * R`-th mark; a mark strictly between two main cuts
begins in the finer row of pieces inside, and enters the main row with the vector that it has there. Queries read only the last vectors of the main row. In the grid of the oracle of `fwd` the heads of the marks are left out: no way from a
mark uses them, and then no point shares a coordinate with a source. The pieces always have all present points. On the reflected grid of even size no point can.

`High.ask` reads both last vectors for every mark between the heights `i` and `j`. **A leaf** is one piece for the full width, without names; a query reads `H(i, j)` in it.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS

variable {ρ γ τ ν σ : Type}

/-- The static oracle of the birth: built from sources and points, and the vector of source number `i` at `p` for the column `x`. -/
structure Start (σ ρ : Type) where
  build : List Point → List Point → Steps σ
  root : ℤ → σ → ℕ → Point → ℤ → Steps ρ

/-! ### Two powers

The charge checker refuses `^`, which is a loop; these are a constant number of multiplications. -/

def three (R : ℕ) : ℕ := R * R * R

def four (R : ℕ) : ℕ := R * R * R * R

theorem three_eq (R : ℕ) : three R = R ^ 3 := by unfold three; ring

theorem four_eq (R : ℕ) : four R = R ^ 4 := by unfold four; ring

/-! ### Lists -/

/-- The list backwards, before `acc`. -/
def back {α : Type} : List α → List α → Steps (List α)
  | [], acc => do tick; return acc
  | x :: l, acc => do tick; back l (x :: acc)

/-- The points of `Z` that are not in `ps`; both by increasing column. -/
def without : List Point → List Point → Steps (List Point)
  | _, [] => do tick; return []
  | [], z :: Z => do tick; return z :: Z
  | p :: ps, z :: Z => do
    tick
    if p.1 < z.1 then without ps (z :: Z)
    else if p.1 = z.1 ∧ p.2 = z.2 then without ps Z
    else
      let r ← without (p :: ps) Z
      return z :: r
termination_by ps Z => ps.length + Z.length

/-- The reflected points, by increasing column. -/
def turnS (X Y : ℤ) (Z : List Point) : Steps (List Point) := do
  let Z' ← mapL (turnP X Y) Z
  back Z' []

/-! ### High terms -/

structure Layer (ρ γ ν : Type) where
  fwd : Duo ρ γ ν
  rot : Duo ρ γ ν

/-- The grid has the vertices `(0, 0) … (X, Y)`. The layers all have the same points. -/
structure High (ρ γ ν : Type) where
  X : ℤ
  Y : ℤ
  layers : List (Layer ρ γ ν)

/-- `d`: the greatest width of a piece; there is a main cut at every `R * R`-th mark; `ps`: the marks in the order northwest. -/
def Layer.build (K : Kit ρ γ τ ν) (S : Start σ ρ) (R : ℕ) (d X Y lo hi : ℤ) (Z ps : List Point) : Steps (Layer ρ γ ν) := do
  let qs ← back ps []
  let Zo ← without qs Z
  let o ← S.build ps Zo
  let F ← Duo.build K (S.root hi o) lo hi d X (R * R) ps qs Z
  let Zr ← turnS X Y Z
  let pr ← mapL (turnV X Y) qs
  let qr ← mapL (turnV X Y) ps
  let o' ← S.build pr Zr
  let B ← Duo.build K (S.root (Y - lo) o') (Y - hi) (Y - lo) d X (R * R) pr qr Zr
  return ⟨F, B⟩

def High.build (K : Kit ρ γ τ ν) (S : Start σ ρ) (R : ℕ) (d X Y lo hi : ℤ) (Z : List Point) (Ls : List (List Point)) : Steps (High ρ γ ν) := do
  let ls ← traverseL (Layer.build K S R d X Y lo hi Z) Ls
  return ⟨X, Y, ls⟩

def Layer.push (K : Kit ρ γ τ ν) (T : ℕ) (X Y : ℤ) (z : Point) (up : Bool) (L : Layer ρ γ ν) : Steps (Layer ρ γ ν) := do
  let f ← L.fwd.push K T z up
  let b ← L.rot.push K T (turnP X Y z) up
  return ⟨f, b⟩

/-- The point `z` in the span comes or goes. -/
def High.push (K : Kit ρ γ τ ν) (T : ℕ) (H : High ρ γ ν) (z : Point) (up : Bool) : Steps (High ρ γ ν) := do
  let ls ← traverseL (Layer.push K T H.X H.Y z up) H.layers
  return ⟨H.X, H.Y, ls⟩

/-- The best of `m` and the ways through the marks between `i` and `j`: the lines to the right, and to the left in the same order. -/
def askLines (K : Kit ρ γ τ ν) (i i' j : ℤ) : List (Line ρ γ ν) → List (Line ρ γ ν) → ℤ → Steps ℤ
  | F :: Fs, B :: Bs, m => do
    tick
    if i ≤ F.src.2 ∧ F.src.2 ≤ j then
      let u ← K.rd B.run.out i'
      let v ← K.rd F.run.out j
      askLines K i i' j Fs Bs (max m (u + v))
    else askLines K i i' j Fs Bs m
  | _, _, m => do tick; return m

def askLayers (K : Kit ρ γ τ ν) (Y i j : ℤ) : List (Layer ρ γ ν) → ℤ → Steps ℤ
  | [], m => do tick; return m
  | L :: Ls, m => do
    tick
    let Bs ← back L.rot.main.lines []
    let m' ← askLines K i (Y - i) j L.fwd.main.lines Bs m
    askLayers K Y i j Ls m'

def High.ask (K : Kit ρ γ τ ν) (H : High ρ γ ν) (i j : ℤ) : Steps ℤ := askLayers K H.Y i j H.layers 0

/-! ### Leaves -/

/-- A leaf with the heights `lo … hi`; it is a family with one piece and without sources. -/
def Leaf.build (K : Kit ρ γ τ ν) (S : Start σ ρ) (X lo hi : ℤ) (Z : List Point) : Steps (Family ρ γ ν) := do
  let o ← S.build [] []
  Family.build K (S.root hi o) lo hi 0 [X] [] Z

def Leaf.ask (K : Kit ρ γ τ ν) (R : Family ρ γ ν) (i j : ℤ) : Steps ℤ :=
  match R.slabs with
  | [] => return 0
  | s :: _ => K.raw s.ver i j

end RangeLIS.BelowHalf.Route
