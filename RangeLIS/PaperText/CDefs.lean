import Mathlib

/-! # Definitions of §"Points and staircases", §"The chain of blocks", §"Windows, layers and sampling", §"Probes"

Everything here is written from the text of the paper (Part "whole array"), not from the library.
Positions, keys and vertices are natural numbers; a point and a vertex are pairs (position, key). -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

/-- `u < v` of the text: strictly smaller in BOTH coordinates. (`u ≤ v` is the order of Mathlib on pairs: both coordinates.) -/
def SLt (u v : ℕ × ℕ) : Prop := u.1 < v.1 ∧ u.2 < v.2

instance : DecidableRel SLt := fun u v => inferInstanceAs (Decidable (u.1 < v.1 ∧ u.2 < v.2))

/-- "The set `P` of points always has at most one point in every position and for every key"; positions in `[1,M]`, keys in `[1,Y]`. -/
structure IsPts (M Y : ℕ) (P : Finset (ℕ × ℕ)) : Prop where
  pos : ∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ M
  key : ∀ c ∈ P, 1 ≤ c.2 ∧ c.2 ≤ Y
  inj_pos : ∀ c ∈ P, ∀ c' ∈ P, c.1 = c'.1 → c = c'
  inj_key : ∀ c ∈ P, ∀ c' ∈ P, c.2 = c'.2 → c = c'

/-- "A vertex is a pair `u` of integers with `0 ≤ u₁ ≤ M` and `0 ≤ u₂ ≤ Y`." -/
def IsVtx (M Y : ℕ) (u : ℕ × ℕ) : Prop := u.1 ≤ M ∧ u.2 ≤ Y

/-- A chain, as a set of points: any two different ones are comparable, strictly in both coordinates. -/
def IsCh (B : Finset (ℕ × ℕ)) : Prop := ∀ a ∈ B, ∀ b ∈ B, a ≠ b → SLt a b ∨ SLt b a

instance : DecidablePred IsCh := fun B =>
  inferInstanceAs (Decidable (∀ a ∈ B, ∀ b ∈ B, a ≠ b → SLt a b ∨ SLt b a))

/-- "The length of a set of points is the length of its longest chain." -/
def len (A : Finset (ℕ × ℕ)) : ℕ := (A.powerset.filter IsCh).sup Finset.card

/-- The points `c` with `u < c ≤ v`. -/
def box (P : Finset (ℕ × ℕ)) (u v : ℕ × ℕ) : Finset (ℕ × ℕ) := P.filter fun c => SLt u c ∧ c ≤ v

/-- `ch(u,v)`, with the negative values for `u ≰ v`. -/
def ch (P : Finset (ℕ × ℕ)) (u v : ℕ × ℕ) : ℤ :=
  if u ≤ v then (len (box P u v) : ℤ)
  else -(max 0 ((u.1 : ℤ) - v.1)) - max 0 ((u.2 : ℤ) - v.2)

/-- The transfer of the block: `T(x,z) = ch((0,x),(M,z))`. -/
def T (M : ℕ) (P : Finset (ℕ × ℕ)) (x z : ℕ) : ℤ := ch P (0, x) (M, z)

/-- A staircase from `(M,0)` to `(0,Y)`; every step goes one to the west or one to the north. -/
structure IsStair (M Y : ℕ) (Γ : ℕ → ℕ × ℕ) : Prop where
  first : Γ 0 = (M, 0)
  last : Γ (M + Y) = (0, Y)
  step : ∀ s < M + Y, ((Γ (s+1)).1 + 1 = (Γ s).1 ∧ (Γ (s+1)).2 = (Γ s).2) ∨
    ((Γ (s+1)).1 = (Γ s).1 ∧ (Γ (s+1)).2 = (Γ s).2 + 1)

/-- The number of the diagonal of a vertex: `s` with `u₂ - u₁ = s - M`. -/
def dg (M : ℕ) (u : ℕ × ℕ) : ℕ := M + u.2 - u.1

/-- "A vertex `u` on this diagonal is under `Γ` if `u ≤ Γ(s)`, and otherwise it is past `Γ`." -/
def Under (M : ℕ) (Γ : ℕ → ℕ × ℕ) (u : ℕ × ℕ) : Prop := u ≤ Γ (dg M u)

/-- `u` is a vertex of the staircase. -/
def OnStair (M Y : ℕ) (Γ : ℕ → ℕ × ℕ) (u : ℕ × ℕ) : Prop := ∃ s ≤ M + Y, Γ s = u

/-- `Γ ≤ Γ'` if `Γ(s) ≤ Γ'(s)` for all `s`. -/
def StairLe (M Y : ℕ) (Γ Γ' : ℕ → ℕ × ℕ) : Prop := ∀ s ≤ M + Y, Γ s ≤ Γ' s

/-- Step `ξ` (from vertex `ξ-1` to vertex `ξ`) goes west through position `j`. -/
def West (Γ : ℕ → ℕ × ℕ) (ξ j : ℕ) : Prop := (Γ (ξ-1)).1 = j ∧ (Γ ξ).1 + 1 = j ∧ (Γ ξ).2 = (Γ (ξ-1)).2

/-- Step `ξ` goes north through key `k`. -/
def North (Γ : ℕ → ℕ × ℕ) (ξ k : ℕ) : Prop := (Γ ξ).2 = k ∧ (Γ (ξ-1)).2 + 1 = k ∧ (Γ ξ).1 = (Γ (ξ-1)).1

/-- An event: one point appears or disappears. -/
def Event (P P' : Finset (ℕ × ℕ)) : Prop := ∃ c, (c ∉ P ∧ P' = insert c P) ∨ (c ∈ P ∧ P' = P.erase c)

/-! ## The chain of blocks -/

/-- "Let `f_k(z)` be the length of the set of points in the first `k` blocks with keys at most `z`." -/
def prof (M : ℕ) (P : Finset (ℕ × ℕ)) (k z : ℕ) : ℕ := len (P.filter fun c => c.1 ≤ k * M ∧ c.2 ≤ z)

/-- The points of block `k` (`k = 1, 2, …`), with their positions counted inside of the block. -/
def blk (M : ℕ) (P : Finset (ℕ × ℕ)) (k : ℕ) : Finset (ℕ × ℕ) :=
  (P.filter fun c => (k-1) * M < c.1 ∧ c.1 ≤ k * M).image fun c => (c.1 - (k-1) * M, c.2)

/-- What the text says about a profile: `f(0) = 0`, and it grows by `0` or `1` from `z-1` to `z`. -/
def IsProf (Y : ℕ) (f : ℕ → ℕ) : Prop := f 0 = 0 ∧ ∀ z < Y, f z ≤ f (z+1) ∧ f (z+1) ≤ f z + 1

/-- The profile that leaves the block: `f̂(z) = max_{x ≤ z} (f(x) + T(x,z))`. -/
def fo (M : ℕ) (P : Finset (ℕ × ℕ)) (f : ℕ → ℕ) (z : ℕ) : ℤ :=
  (Finset.range (z+1)).sup' ⟨0, by simp⟩ fun x => (f x : ℤ) + T M P x z

/-! ## Windows, layers, covered -/

/-- "A scale is a number `D = S 2^i ≤ M` with `i ≥ 0`." -/
def IsScale (S M D : ℕ) : Prop := ∃ i, D = S * 2 ^ i ∧ D ≤ M

/-- `β₀ = 0`, and `β_{j+1}` is the largest `β ≤ Y` with `T₀(β_j, β) ≤ 400 D`. -/
def cut (M Y : ℕ) (P0 : Finset (ℕ × ℕ)) (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => Nat.findGreatest (fun b => cut M Y P0 D j ≤ b ∧ T M P0 (cut M Y P0 D j) b ≤ 400 * D) Y

/-- The number `g` of pieces: the first `j` with `β_j = Y`. -/
noncomputable def pieces (M Y : ℕ) (P0 : Finset (ℕ × ℕ)) (D : ℕ) : ℕ := sInf {j | cut M Y P0 D j = Y}

/-- The windows `(α,β]` of scale `D`, as pairs `(α,β)`: `(β_{j-1}, β_{j+1}]` for `0 < j < g`, or `(0,Y]` if `g = 1`. -/
noncomputable def windows (M Y : ℕ) (P0 : Finset (ℕ × ℕ)) (D : ℕ) : Finset (ℕ × ℕ) :=
  if pieces M Y P0 D = 1 then {(0, Y)}
  else (Finset.Ioo 0 (pieces M Y P0 D)).image fun j => (cut M Y P0 D (j-1), cut M Y P0 D (j+1))

/-- The points with keys in the window `(α,β]`. -/
def inWin (P0 : Finset (ℕ × ℕ)) (W : ℕ × ℕ) : Finset (ℕ × ℕ) := P0.filter fun c => W.1 < c.2 ∧ c.2 ≤ W.2

/-- The rank of a point: the length of a longest chain of points of `A` that ends there. -/
def rank (A : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : ℕ :=
  (A.powerset.filter fun B => IsCh B ∧ c ∈ B ∧ ∀ b ∈ B, b = c ∨ SLt b c).sup Finset.card

/-- `P_D`, the power of two in `[800 D, 1600 D)`. -/
def PD (D : ℕ) : ℕ := 2 ^ Nat.clog 2 (800 * D)

/-- The number of bits of one random number: `⌈log₂(1600 M)⌉`. -/
def bits (M : ℕ) : ℕ := Nat.clog 2 (1600 * M)

/-- The points of `P0` in `W` whose rank is the one that `x` gives: `1 + (x mod P_D)`. -/
def ranked (P0 : Finset (ℕ × ℕ)) (W : ℕ × ℕ) (D x : ℕ) : Finset (ℕ × ℕ) :=
  (inWin P0 W).filter fun c => rank (inWin P0 W) c = 1 + x % PD D

/-- The layer of the number `x` in the window `W` of scale `D`; empty if there are more than `m_W / D` points of this rank. -/
def layer (P0 : Finset (ℕ × ℕ)) (W : ℕ × ℕ) (D x : ℕ) : Finset (ℕ × ℕ) :=
  if #(inWin P0 W) < #(ranked P0 W D x) * D then ∅ else ranked P0 W D x

/-- Definition "covered". `χ q` are the random numbers. A window is short if its scale is `S`; the windows of the scales `≥ 2 S` have layers. -/
def Covered (S M Y : ℕ) (P0 : Finset (ℕ × ℕ)) {Q : ℕ} (χ : Fin Q → ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  ∀ x z, x < z → z ≤ Y → ∃ D, IsScale S M D ∧ ∃ W ∈ windows M Y P0 D, W.1 ≤ x ∧ z ≤ W.2 ∧
    (D = S ∨ (2 * S ≤ D ∧ ∃ q, ∃ p ∈ layer P0 W D (χ q), x < p.2 ∧ p.2 ≤ z ∧
      ch P (0, x) p + ch P p (M, z) = T M P x z))

/-- The probability of an event under the uniform distribution on a finite set. -/
noncomputable def Pr {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical exact (#(Finset.univ.filter E) : ℝ) / Fintype.card Ω

/-- `Q` independent uniform random numbers of `bits M` bits each. -/
abbrev Rnd (M Q : ℕ) : Type := Fin Q → Fin (2 ^ bits M)

/-! ## Probes -/

/-- The rows at `z`: `X(z) = {y-1 : y ∈ K, y ≤ z} ∪ {z}`. -/
def rows (K : Finset ℕ) (z : ℕ) : Finset ℕ := insert z ((K.filter fun y => 1 ≤ y ∧ y ≤ z).image fun y => y - 1)

/-- `x` is a best row at `z`: a row with `f(x) + T(x,z) = f̂(z)`. -/
def IsBest (M : ℕ) (P : Finset (ℕ × ℕ)) (K : Finset ℕ) (f : ℕ → ℕ) (z x : ℕ) : Prop :=
  x ∈ rows K z ∧ (f x : ℤ) + T M P x z = fo M P f z

/-- `λ(z)`, the least best row. -/
noncomputable def lam (M : ℕ) (P : Finset (ℕ × ℕ)) (K : Finset ℕ) (f : ℕ → ℕ) (z : ℕ) : ℕ :=
  sInf {x | IsBest M P K f z x}

/-- `ρ(z)`, the greatest best row. -/
noncomputable def rho (M : ℕ) (P : Finset (ℕ × ℕ)) (K : Finset ℕ) (f : ℕ → ℕ) (z : ℕ) : ℕ :=
  sSup {x | IsBest M P K f z x}

/-- The rows of the trees of a window `(α,β]`: the `x ∈ [α,β)` with `x + 1 ∈ K`. -/
def winRows (K : Finset ℕ) (W : ℕ × ℕ) : Finset ℕ := (Finset.Ico W.1 W.2).filter fun x => x + 1 ∈ K

/-- A pivot of the copy with its place: scale, window, number of the layer, point. -/
abbrev Piv (Q : ℕ) : Type := ℕ × (ℕ × ℕ) × Fin Q × (ℕ × ℕ)

/-- `(D, W, q, p)` is a pivot of the copy. -/
def IsPiv (S M Y : ℕ) (P0 : Finset (ℕ × ℕ)) {Q : ℕ} (χ : Fin Q → ℕ) (v : Piv Q) : Prop :=
  IsScale S M v.1 ∧ 2 * S ≤ v.1 ∧ v.2.1 ∈ windows M Y P0 v.1 ∧ v.2.2.2 ∈ layer P0 v.2.1 v.1 (χ v.2.2.1)

/-- The rows of the first tree for the pivot `p` in the window `W`: those with `x < p₂`. -/
def legRows (K : Finset ℕ) (W p : ℕ × ℕ) : Finset ℕ := (winRows K W).filter fun x => x < p.2

/-- `x` is a best one of the rows `R` for the values `v`. -/
def BestIn {ι : Type*} (R : Finset ι) (v : ι → ℤ) (x : ι) : Prop := x ∈ R ∧ ∀ x' ∈ R, v x' ≤ v x

/-- The values of the first tree: `f(x) + a_p(x)` with the first leg `a_p(x) = ch((0,x),p)`. -/
def fstVal (P : Finset (ℕ × ℕ)) (f : ℕ → ℕ) (p : ℕ × ℕ) (x : ℕ) : ℤ := (f x : ℤ) + ch P (0, x) p

/-- The weight of a pivot: the value of a best row in the first tree. (It is `0` if there is no row, which does not happen.) -/
noncomputable def wt (P : Finset (ℕ × ℕ)) (K : Finset ℕ) (f : ℕ → ℕ) (W p : ℕ × ℕ) : ℤ :=
  if h : (legRows K W p).Nonempty then (legRows K W p).sup' h (fstVal P f p) else 0

/-- The values of the second tree: `w_p + b_p(z)` with the second leg `b_p(z) = ch(p,(M,z))`. -/
noncomputable def sndVal (M : ℕ) (P : Finset (ℕ × ℕ)) (K : Finset ℕ) (f : ℕ → ℕ) (W : ℕ × ℕ) (z : ℕ)
    (p : ℕ × ℕ) : ℤ := wt P K f W p + ch P p (M, z)

end RangeLIS.PaperText.Cube
