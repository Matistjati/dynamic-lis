module

public import RangeLIS.BelowHalf.CertDefs

/-!
# Range LIS with both operations below `√n`, part 7: the contract of a small piece (definitions only)

This file is the interface to the routes and the replay. It does not mention how a piece works.

**A piece** (`Spot`) is a strip of columns `(x₀, x₁]` with the heights `a … b`; `H(t, j) = strip Z x₀ x₁ t j` for its present points `Z`. It lives for at most `T` edits
(one point comes or goes). It serves the *names* `n0 … n1`: name `i` has an input vector `β t` on the heights `lo i ≤ t ≤ b`, and its output is

    G j = max { β t + H(t, j) : lo i ≤ t ≤ j }      (lo i ≤ j ≤ b).

At the installation the inputs are given by counted readers (`Ink`) and must have the properties `Inputs.Good`. Later each may change by one on any interval, and
nothing is asked of the changed vectors.

**Four types of values.** `ι`: what is fixed at the installation. `γ`: a version of the geometry. `τ`: a *ticket*, one edit from one version to the next. `ν`: a version
of one name. Nothing is overwritten: all versions stay readable. Readers are not stored: every operation on a name gets `Ink`, with the same values each time.

**Three predicates**, chosen by the proof. `geo A ι g Z age`: version `g` belongs to the points `Z`, after `age` edits. `tick A ι t up Z Z'`: the ticket `t` leads
from `Z` to `Z'`. `name A ι i β Z v`: the version `v` of name `i` is right for the vector `β` and the points `Z`. So **a ticket can be applied to every name that is right at `Z`,
also to a private copy**, and any geometry of the points `Z` serves to read it.

**Sampling.** `Covered q Z₀ Z`: for the points `Z₀` of the installation and the present points `Z` the certificate holds in every high term. It is a hypothesis of all
answers.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS
open DynLIS.CubeOuter (Price)

/-! ### The piece and its inputs -/

/-- `n` bounds all sizes and coordinates, `T` is the scale and the lifetime, `B` the number of bins (256 in the proof on paper), `ws` the random words. -/
structure Spot where
  n : ℕ
  T : ℕ
  B : ℕ
  ws : List ℕ
  x₀ : ℤ
  x₁ : ℤ
  a : ℤ
  b : ℤ
  n0 : ℤ
  n1 : ℤ

/-- What is asked of the numbers. No name is `n1 < n0`. -/
structure Spot.Good (q : Spot) : Prop where
  scale : 1 ≤ q.T ∧ q.T ≤ q.n
  bins : 2 ≤ q.B ∧ q.B ≤ 400
  cols : q.x₀ ≤ q.x₁ ∧ q.x₁ - q.x₀ ≤ q.n
  heights : 0 ≤ q.a ∧ q.a ≤ q.b ∧ q.b ≤ q.n
  names : q.n1 - q.n0 ≤ q.n

/-- The points of the piece: by column, with different heights, inside. -/
structure Spot.Holds (q : Spot) (Z : List Point) : Prop where
  sorted : Sorted Z
  heights : (Z.map Prod.snd).Nodup
  inside : ∀ z ∈ Z, (q.x₀ < z.1 ∧ z.1 ≤ q.x₁) ∧ q.a < z.2 ∧ z.2 ≤ q.b
  size : Z.length ≤ q.n

/-- `up`: the point `z` comes; else it goes. -/
def Turns (up : Bool) (z : Point) (Z Z' : List Point) : Prop := if up then z ∈ Z' ∧ Z = Z'.erase z else z ∈ Z ∧ Z' = Z.erase z

/-- The inputs at the installation. -/
structure Inputs where
  F : ℤ → ℤ → ℤ
  lo : ℤ → ℤ

/-- They do not decrease with the height, begin later for later names, and have increasing differences. -/
structure Inputs.Good (W : Inputs) (q : Spot) : Prop where
  range : ∀ i, q.n0 ≤ i → i ≤ q.n1 → q.a ≤ W.lo i ∧ W.lo i ≤ q.b
  later : ∀ i k, q.n0 ≤ i → i ≤ k → k ≤ q.n1 → W.lo i ≤ W.lo k
  rise : ∀ i t, q.n0 ≤ i → i ≤ q.n1 → W.lo i ≤ t → t + 1 ≤ q.b → W.F i t ≤ W.F i (t + 1)
  inc : ∀ i k t u, q.n0 ≤ i → i ≤ k → k ≤ q.n1 → W.lo k ≤ t → t ≤ u → u ≤ q.b → W.F i u + W.F k t ≤ W.F i t + W.F k u

/-- Readers of the inputs: name and height; name. -/
structure Ink where
  wt : ℤ → ℤ → Steps ℤ
  low : ℤ → Steps ℤ

/-- They are right, and one reading takes at most `κ` steps. -/
structure Ink.Reads (I : Ink) (κ : ℕ) (q : Spot) (W : Inputs) : Prop where
  wt : ∀ i t, q.n0 ≤ i → i ≤ q.n1 → W.lo i ≤ t → t ≤ q.b → (I.wt i t).val = W.F i t ∧ (I.wt i t).cost ≤ κ
  low : ∀ i, q.n0 ≤ i → i ≤ q.n1 → (I.low i).val = W.lo i ∧ (I.low i).cost ≤ κ

/-! ### Outputs -/

/-- What the site `t` offers to the height `j`. -/
def Spot.bid (q : Spot) (Z : List Point) (β : ℤ → ℤ) (t j : ℤ) : ℤ := β t + strip Z q.x₀ q.x₁ t j

/-- `v` is the output at `j` for the sites from `l` on. -/
def Spot.Out (q : Spot) (Z : List Point) (l : ℤ) (β : ℤ → ℤ) (j v : ℤ) : Prop := IsGreatest {v | ∃ t, (l ≤ t ∧ t ≤ j) ∧ v = q.bid Z β t j} v

/-- The sites that attain it. -/
def Spot.Wins (q : Spot) (Z : List Point) (l : ℤ) (β : ℤ → ℤ) (j t : ℤ) : Prop := (l ≤ t ∧ t ≤ j) ∧ q.Out Z l β j (q.bid Z β t j)

/-- One more or one less. -/
def sign (up : Bool) : ℤ := if up then 1 else -1

/-- The vector `β` changed by one on `v … w`; the interval may be empty and may stick out. -/
def shifted (up : Bool) (v w : ℤ) (β : ℤ → ℤ) : ℤ → ℤ := fun t => β t + if v ≤ t ∧ t ≤ w then sign up else 0

/-- `J` is the interval on which the output changes, by one, from `β`, `Z` to `β'`, `Z'`. It is empty, or in `l … b`. -/
def Spot.Moves (q : Spot) (l : ℤ) (up : Bool) (Z Z' : List Point) (β β' : ℤ → ℤ) (J : ℤ × ℤ) : Prop :=
  (J.1 ≤ J.2 → l ≤ J.1 ∧ J.2 ≤ q.b) ∧ ∀ j v v', l ≤ j → j ≤ q.b → q.Out Z l β j v → q.Out Z' l β' j v' → v' = v + if J.1 ≤ j ∧ j ≤ J.2 then sign up else 0

/-! ### Sampling -/

/-- The partition of the piece at its installation. -/
def Spot.part (q : Spot) (Z₀ : List Point) : Part := (partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z₀).val.1

/-- **The certificate holds** in every high term. -/
def Covered (q : Spot) (Z₀ Z : List Point) : Prop :=
  ∀ e ∈ (q.part Z₀).entries, e.term.kind = .high → Cert Z q.x₀ q.x₁ e.term (layersS q.B q.ws e.pts).val.2

/-! ### The operations -/

structure PieceOps (ι γ τ ν : Type) where
  /-- the installation, without the names -/
  build : Spot → Ink → List Point → Steps (ι × γ)
  /-- the first version of a name -/
  name : Spot → Ink → ι → ℤ → Steps ν
  /-- `H(i, j)`, without a name -/
  raw : Spot → ι → γ → ℤ → ℤ → Steps ℤ
  /-- the common work of an edit: the new geometry and the ticket -/
  edit : Spot → ι → γ → Point → Bool → Steps (γ × τ)
  /-- a ticket for one name; also the interval of the changed outputs -/
  apply : Spot → Ink → ι → τ → ν → Steps (ν × (ℤ × ℤ))
  /-- one more or one less on `v … w` of the input of one name; also the interval of the changed outputs -/
  shift : Spot → Ink → ι → γ → ν → Bool → ℤ → ℤ → Steps (ν × (ℤ × ℤ))
  /-- the output of one name at `j`, with the first and the last best site -/
  ask : Spot → Ink → ι → γ → ν → ℤ → Steps (ℤ × ℤ × ℤ)

/-- One direct step: `κ` bounds one reading of an input. -/
def Spot.unit (q : Spot) (P : Price) (κ : ℕ) : ℕ := P.unit q.n κ * (q.ws.length + 1) ^ 2

/-- What is given at an installation: the piece, the points at that time, the readers of the inputs and their price. The readers are the same ones as long as the piece lives. -/
structure Setup where
  q : Spot
  Z₀ : List Point
  I : Ink
  κ : ℕ

/-- **The inputs**: what the readers return. -/
def Setup.W (A : Setup) : Inputs := ⟨fun i t => (A.I.wt i t).val, fun i => (A.I.low i).val⟩

structure Setup.Good (A : Setup) : Prop where
  spot : A.q.Good
  holds : A.q.Holds A.Z₀
  inputs : A.W.Good A.q
  reads : A.I.Reads A.κ A.q A.W

/-- The three predicates; all speak of one installation. -/
structure PieceInv (ι γ τ ν : Type) where
  geo : Setup → ι → γ → List Point → ℕ → Prop
  tick : Setup → ι → τ → Bool → List Point → List Point → Prop
  name : Setup → ι → ℤ → (ℤ → ℤ) → List Point → ν → Prop

variable {ι γ τ ν : Type}

/-- **The contract of a piece.** `m` are the points at the installation. Build: `m + T`. A pair without a name: `1 + m / T`. One edit: `T + m / T`, which is `O(T)` for `m ≤ 2 T²`.
Everything that is done to one name, its installation included: one unit. -/
def PieceGood (O : PieceOps ι γ τ ν) (V : PieceInv ι γ τ ν) (P : Price) : Prop :=
  ∀ A : Setup, A.Good → let q := A.q; let Z₀ := A.Z₀; let W := A.W; let I := A.I; let u := q.unit P A.κ
    -- installation
    (let r := O.build q I Z₀; V.geo A r.val.1 r.val.2 Z₀ 0 ∧ r.cost ≤ u * (Z₀.length + q.T)) ∧
    ∀ (s : ι) (g : γ) (Z : List Point) (age : ℕ), V.geo A s g Z age →
      (∀ i, q.n0 ≤ i → i ≤ q.n1 → let r := O.name q I s i; V.name A s i (W.F i) Z₀ r.val ∧ r.cost ≤ u) ∧
      -- without a name
      (Covered q Z₀ Z → ∀ i j, q.a ≤ i → i ≤ j → j ≤ q.b → let r := O.raw q s g i j; r.val = strip Z q.x₀ q.x₁ i j ∧ r.cost ≤ u * (Z₀.length / q.T + 1)) ∧
      -- one edit
      (∀ z up Z', age < q.T → Turns up z Z Z' → q.Holds Z' → let r := O.edit q s g z up
        V.geo A s r.val.1 Z' (age + 1) ∧ V.tick A s r.val.2 up Z Z' ∧ r.cost ≤ u * (q.T + Z₀.length / q.T)) ∧
      ∀ (i : ℤ) (β : ℤ → ℤ) (v : ν), q.n0 ≤ i → i ≤ q.n1 → V.name A s i β Z v → Covered q Z₀ Z →
        -- reading, and an edit of the input
        (∀ j, W.lo i ≤ j → j ≤ q.b → let r := O.ask q I s g v j
          (q.Out Z (W.lo i) β j r.val.1 ∧ IsLeast {t | q.Wins Z (W.lo i) β j t} r.val.2.1 ∧ IsGreatest {t | q.Wins Z (W.lo i) β j t} r.val.2.2) ∧ r.cost ≤ u) ∧
        (∀ up c d, let r := O.shift q I s g v up c d
          (V.name A s i (shifted up c d β) Z r.val.1 ∧ q.Moves (W.lo i) up Z Z β (shifted up c d β) r.val.2) ∧ r.cost ≤ u) ∧
        -- **a ticket for any name that is right at its source version**
        ∀ (t : τ) (up : Bool) (Z' : List Point), V.tick A s t up Z Z' → Covered q Z₀ Z' → let r := O.apply q I s t v
          (V.name A s i β Z' r.val.1 ∧ q.Moves (W.lo i) up Z Z' β β r.val.2) ∧ r.cost ≤ u

end RangeLIS.BelowHalf.Piece
