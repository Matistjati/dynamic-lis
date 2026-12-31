module

public import RangeLIS.BelowHalf.AccountTable
public import RangeLIS.BelowHalf.PieceGeoSpec

/-!
# Range LIS with both operations below `√n`: a leaf of the outer partition (programs, invariant)

A leaf `[l, w]` may have `T ^ 2` points and serves all pairs `l ≤ i ≤ j ≤ w`. It is **one small piece over the full width, without names**, that is installed again after
`T` own phases (phases with a point in the leaf).

* `LeafSt`: the piece (`s` is fixed at an installation, `g` is the present version), the points `base` at its last installation in the order of the columns, the points that came and went
  since then (`ins`, `outs`, with repetitions) and its age. The present points are not stored.
* `LeafSt.push`: an own phase, that is an edit of the piece; the one that makes the age `T` collects the present points instead (`mergeS`) and installs the piece again (`install`).
* **`mergeS`**: a point can come and go many times. As lists with repetitions, `present + outs = ins + base`. So both sides are sorted, by column and then by height, and `outs` is
  taken away in one pass (`lessS`). This needs no search in `base`.
* `LeafSt.ask`: `Piece.raw`.

`LeafInv` is the invariant, for any invariant `V` of the geometry (`Piece.GeoGood`). Its clock is the age. The theorem is `leafGood` in `LeafTermGood.lean`.
Tests: `Tests/BelowLeaf.lean`. The programs take every number from the `Spot`, so tests can use a small `T`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open Steps WaveLIS
open DynLIS.CubeOuter (Price)
open Piece (Spot Ink Inputs Setup Inst Geo Laidout)
open Scale (side)

variable {a c : ℕ} {σs σl : Type}

/-! ### The present points -/

/-- By column, then by height. -/
def lexLe (p q : Point) : Bool := decide (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2)

/-- `A` without the members of `B`, each as often as it occurs in `B`. Both are sorted. -/
def lessS : List Point → List Point → Steps (List Point)
  | [], _ => do tick; return []
  | z :: A, [] => do tick; return z :: A
  | z :: A, b :: B => do
    tick
    if z.1 = b.1 ∧ z.2 = b.2 then lessS A B
    else
      let r ← lessS A (b :: B)
      return z :: r

/-- `ins + base - outs`. -/
def mergeS (base ins outs : List Point) : Steps (List Point) := do
  let A ← appendL ins base
  let m ← lenL A
  let A ← ofPair (msort lexLe m A)
  let k ← lenL outs
  let B ← ofPair (msort lexLe k outs)
  lessS A B

/-! ### The piece of a leaf -/

/-- One small piece: the full width, the heights of the leaf, scale `T`. Its only name has no use; the numbers `n0 = n1 = 0` make the contract of a piece apply. -/
def leafSpot (env : Env) (t : Term) : Spot :=
  let T := Scale.powT env.R
  ⟨env.X + 2 * env.n + T, T, env.B, env.ws, 0, env.X, t.l, t.w, 0, 0⟩

theorem leafSpot_eq (env : Env) (t : Term) : leafSpot env t = ⟨env.X + 2 * env.n + T⟮env.R⟯, T⟮env.R⟯, env.B, env.ws, 0, env.X, t.l, t.w, 0, 0⟩ := by
  unfold leafSpot
  rw [Scale.powT_eq]

/-- The readers for the name that is not used. -/
def noInk (q : Spot) : Ink := ⟨fun _ _ => return 0, fun _ => return q.a⟩

/-- `ins`, `outs`: what came and went since the last installation. -/
structure LeafSt (σs σl : Type) where
  q : Spot
  s : Inst σs σl
  g : Geo σs σl
  base : List Point
  ins : List Point
  outs : List Point
  age : ℕ

variable (K : Piece.Inner σs σl)

def install (q : Spot) (Z : List Point) : Steps (LeafSt σs σl) := do
  tick
  let r ← Piece.build K q (noInk q) Z
  return ⟨q, r.1, r.2, Z, [], [], 0⟩

/-- **An own phase.** -/
def LeafSt.push (x : LeafSt σs σl) (z : Point) (up : Bool) : Steps (LeafSt σs σl) := do
  tick
  let ins := if up then z :: x.ins else x.ins
  let outs := if up then x.outs else z :: x.outs
  if x.age + 1 < x.q.T then
    let r ← Piece.edit K x.q x.s x.g z up
    return ⟨x.q, x.s, r.1, x.base, ins, outs, x.age + 1⟩
  else
    let Z ← mergeS x.base ins outs
    install K x.q Z

def LeafSt.ask (x : LeafSt σs σl) (i j : ℤ) : Steps ℤ := do
  tick
  Piece.raw K x.q x.s x.g i j

def leafBuild (env : Env) (e : Entry) : Steps (LeafSt σs σl) := do
  tick
  install K (leafSpot env e.term) e.pts

def leafEdit (_ : Env) (x : LeafSt σs σl) (z : Point) (up : Bool) : Steps (LeafSt σs σl) := x.push K z up

def leafAsk (_ : Env) (x : LeafSt σs σl) (i j : ℤ) : Steps ℤ := x.ask K i j

/-! ### The invariant -/

/-- What was given at the last installation. -/
def LeafSt.setup (x : LeafSt σs σl) : Setup := ⟨x.q, x.base, noInk x.q, 0⟩

/-- The points of the span of `en` at the date `t`. -/
def Ctx.own (C : Ctx a c) (en : Entry) (t : ℕ) : List Point := band (C.pts t) en.term.l en.term.w

/-- The own phases between two dates. -/
def Ctx.calls (C : Ctx a c) (en : Entry) (s t : ℕ) : List Phase := Odds.between C.n C.f C.zs false s t (0, en.term.l) (wide C.f, en.term.w)

/-- **The state is right at the date `t`**; `r` is the date of the last installation. -/
structure LeafAt (V : Setup → Inst σs σl → Geo σs σl → List Point → ℕ → Prop) (P : Price) (C : Ctx a c) (s t : ℕ) (en : Entry) (x : LeafSt σs σl) (r : ℕ) : Prop where
  born : Born C s en ∧ en.term.kind = .leaf
  spot : x.q = leafSpot C.env en.term
  since : s ≤ r ∧ r ≤ t
  base : x.base = C.own en r
  size : x.base.length ≤ 2 * T⟮side C.n⟯ ^ 2
  calm : (C.calls en r t).length ≤ x.age
  young : x.age < T⟮side C.n⟯
  log : (C.own en t ++ x.outs).Perm (x.ins ++ x.base)
  logs : x.ins.length + x.outs.length = x.age
  laid : Laidout K x.setup (P.unit x.q.n 0) x.s
  geo : V x.setup x.s x.g (C.own en t) x.age

/-- **The invariant of a leaf.** -/
def LeafInv (V : Setup → Inst σs σl → Geo σs σl → List Point → ℕ → Prop) (P : Price) (C : Ctx a c) (s t : ℕ) (en : Entry) (x : LeafSt σs σl) (k : Clocks) : Prop :=
  k = ⟨x.age, 0⟩ ∧ ∃ r, LeafAt K V P C s t en x r

/-! ### Prices -/

/-- The constant, for the words of `numDraws a c`: `P.c 8 ^ P.e` comes from the price of a piece, and `64 (2 a + c + 12) + 1` stands for the words. -/
def leafK (a c : ℕ) (P : Price) : ℕ := 4 * (P.c * 8 ^ P.e * (64 * (2 * a + c + 12) + 1) ^ 2) + 300

/-- The power of the logarithm: the price of a piece, and the words twice. -/
def leafE (P : Price) : ℕ := P.e + 2

end RangeLIS.BelowHalf.Frame
