import RangeLIS.PaperText.FTermsDef

/-!
# What a small piece computes (a section of an earlier version of the text), as functions

`FTermsDef` has the values.  Here are the least and the greatest best rows ("Reading"), the intervals of an event:
`changed`, `gain` (`J_η`), `vote`, `ties` (`E_η`), and the procedure `Ties`.
-/

namespace RangeLIS.PaperText.Below
open Finset

/-- The least row of `R` where `w` is largest (`⊤` if there is no row). -/
def leastRow (R : Finset ℤ) (w : ℤ → ℤ) : WithTop ℤ :=
  (R.filter fun s => (w s : WithBot ℤ) = maxW R w).inf fun s => (s : WithTop ℤ)

/-- The greatest row of `R` where `w` is largest (`⊥` if there is no row). -/
def greatestRow (R : Finset ℤ) (w : ℤ → ℤ) : WithBot ℤ :=
  (R.filter fun s => (w s : WithBot ℤ) = maxW R w).sup fun s => (s : WithBot ℤ)

namespace Piece
variable {Q : ℕ} (χ : Fin Q → ℕ) (pc : Piece)

/-- "A *small piece* is a slab together with a range of heights, in which there are at most `2S²` points at its
birth." -/
structure Valid : Prop where
  slab : pc.a ≤ pc.b
  range : pc.xm ≤ pc.xp
  size : 1 ≤ pc.S
  one : OneEach pc.P₀
  few : (btw pc.P₀ (pc.a, pc.xm) (pc.b, pc.xp)).card ≤ 2 * pc.S ^ 2

/-- The terms with the end `z`. -/
def at_ (z : ℤ) : Finset Term := pc.terms.filter fun η => z ∈ η.ends pc.P₀ pc.a pc.b pc.S

/-- The best pivots of a layer `L` at `z`. -/
def bestPiv (P : Finset Pt) (η : Term) (L : Finset Pt) (l : ℤ) (ω : ℤ → ℤ) (z : ℤ) : Finset Pt :=
  (L.filter fun p => p.2 ≤ z).filter fun p =>
    pc.first P η l ω p + ((ch P p (pc.b, z) : ℤ) : WithBot ℤ) = pc.second P η L l ω z

/-- "Among them the least one belongs to the least best pivot of the second maximum and its least best row in the
first." -/
def layLeast (P : Finset Pt) (η : Term) (L : Finset Pt) (l : ℤ) (ω : ℤ → ℤ) (z : ℤ) : WithTop ℤ :=
  ((pc.bestPiv P η L l ω z).filter fun p => ∀ p' ∈ pc.bestPiv P η L l ω z, p.2 ≤ p'.2).inf fun p =>
    leastRow (pc.used η l p.2) fun s => ω s + ch P (pc.a, s) p

/-- "In the same way we get the greatest one." -/
def layGreatest (P : Finset Pt) (η : Term) (L : Finset Pt) (l : ℤ) (ω : ℤ → ℤ) (z : ℤ) : WithBot ℤ :=
  ((pc.bestPiv P η L l ω z).filter fun p => ∀ p' ∈ pc.bestPiv P η L l ω z, p'.2 ≤ p.2).sup fun p =>
    greatestRow (pc.used η l p.2) fun s => ω s + ch P (pc.a, s) p

/-- The least best row of `g` at `z`: the least one over the terms that attain the value, and in a high rectangle
"over the layers that attain the value". -/
def readLeast (P : Finset Pt) (l : ℤ) (ω : ℤ → ℤ) (z : ℤ) : WithTop ℤ :=
  ((pc.at_ z).filter fun η => pc.termVal χ P η l ω z = pc.read χ P l ω z).inf fun η =>
    if η.isHigh then
      (univ.filter fun q => pc.second P η (pc.lay χ η q) l ω z = pc.read χ P l ω z).inf fun q =>
        pc.layLeast P η (pc.lay χ η q) l ω z
    else leastRow (pc.used η l z) fun s => ω s + tr P pc.a pc.b s z

/-- The greatest best row of `g` at `z`. -/
def readGreatest (P : Finset Pt) (l : ℤ) (ω : ℤ → ℤ) (z : ℤ) : WithBot ℤ :=
  ((pc.at_ z).filter fun η => pc.termVal χ P η l ω z = pc.read χ P l ω z).sup fun η =>
    if η.isHigh then
      (univ.filter fun q => pc.second P η (pc.lay χ η q) l ω z = pc.read χ P l ω z).sup fun q =>
        pc.layGreatest P η (pc.lay χ η q) l ω z
    else greatestRow (pc.used η l z) fun s => ω s + tr P pc.a pc.b s z

/-! ### An event -/

/-- The changed terms of an event at `c`: "each term whose span contains the height of `c*`". -/
def changed (c : Pt) : Finset Term :=
  pc.terms.filter fun η => η.x₁ pc.P₀ pc.a pc.b pc.S < c.2 ∧ c.2 ≤ η.z₂ pc.P₀ pc.a pc.b pc.S

/-- `J_η`: "the set of the `z` with `V_η⁺(z) > V_η⁻(z)`". `L`, `H` are the points of the lower and the higher state. -/
def gain (L H : Finset Pt) (η : Term) (l : ℤ) (ω : ℤ → ℤ) : Finset ℤ :=
  (η.ends pc.P₀ pc.a pc.b pc.S).filter fun z => pc.trueVal L η l ω z < pc.trueVal H η l ω z

/-- `J_η` as the piece finds it: returned by the live maximum in a leaf or a low rectangle, and in a high rectangle
"the set of the `z` that are in more than half of these `Q` intervals", those of the ends where a layer changes. -/
def vote (L H : Finset Pt) (η : Term) (l : ℤ) (ω : ℤ → ℤ) : Finset ℤ :=
  if η.isHigh then (η.ends pc.P₀ pc.a pc.b pc.S).filter fun z =>
    Q < 2 * (univ.filter fun q =>
      pc.second L η (pc.lay χ η q) l ω z ≠ pc.second H η (pc.lay χ η q) l ω z).card
  else pc.gain L H η l ω

/-- `E_η`: "the set of the *ties* in the lower state, those `z` with `V_η⁻(z) = g_i⁻(z)`".  (Both sides are `⊥` if
no row is feasible at `z`; then `z` is not an end that the input uses.) -/
def ties (L : Finset Pt) (η : Term) (l : ℤ) (ω : ℤ → ℤ) : Finset ℤ :=
  (η.ends pc.P₀ pc.a pc.b pc.S).filter fun z =>
    pc.trueVal L η l ω z ≠ ⊥ ∧ pc.trueVal L η l ω z = out L pc.a pc.b l ω z

/-! ### The procedure `Ties` -/

/-- Binary search downwards: the least `y ∈ [z₁, z]` such that `ok` holds from `y` to `z`, if `ok` is true exactly on
an interval that contains `z`.  The first argument bounds the number of rounds. -/
def seekDown (ok : ℤ → Bool) : ℕ → ℤ → ℤ → ℤ
  | 0, _, z => z
  | k + 1, z₁, z => if z₁ ≥ z then z else
      let y := (z₁ + z) / 2
      if ok y then seekDown ok k z₁ y else seekDown ok k (y + 1) z

/-- Binary search upwards. -/
def seekUp (ok : ℤ → Bool) : ℕ → ℤ → ℤ → ℤ
  | 0, z, _ => z
  | k + 1, z, z₂ => if z ≥ z₂ then z else
      let y := (z + z₂ + 1) / 2
      if ok y then seekUp ok k y z₂ else seekUp ok k z (y - 1)

/-- The loop of `Ties(η)`: `val` is `V_η`, `g` the value of the input, `least` the least best row of `g`, all in the
lower state; `R` is the set of the rows of `η`. -/
def tiesLoop (val g : ℤ → WithBot ℤ) (least : ℤ → WithTop ℤ) (R : Finset ℤ) : ℕ → ℤ → ℤ → Finset ℤ
  | 0, _, _ => ∅
  | k + 1, z₁, z₂ =>
    if z₁ ≤ z₂ then
      let z := (z₁ + z₂) / 2
      if val z = g z then
        Icc (seekDown (fun y => val y = g y) k z₁ z) (seekUp (fun y => val y = g y) k z z₂)
      else if ∀ t ∈ R, least z < (t : WithTop ℤ) then tiesLoop val g least R k (z + 1) z₂
      else tiesLoop val g least R k z₁ (z - 1)
    else ∅

/-- The ends of `η` that have a feasible row in `η` which the input uses. -/
def usedEnds (η : Term) (l : ℤ) : Finset ℤ :=
  (η.ends pc.P₀ pc.a pc.b pc.S).filter fun z => (pc.used η l z).Nonempty

/-- The procedure `Ties(η)`, with the values and best rows that the piece reads in the lower state `L`. -/
def tiesProc (L : Finset Pt) (η : Term) (l : ℤ) (ω : ℤ → ℤ) : Finset ℤ :=
  let Z := pc.usedEnds η l
  if Z.Nonempty then
    tiesLoop (fun z => pc.termVal χ L η l ω z) (fun z => pc.read χ L l ω z) (fun z => pc.readLeast χ L l ω z)
      (η.rows pc.P₀ pc.a pc.b pc.S) ((hi Z - lo Z).toNat + 2) (lo Z) (hi Z)
  else ∅

/-- Application of a ticket to an input: "`J` is found … as a union over the changed terms". -/
def applyJ (L H : Finset Pt) (c : Pt) (l : ℤ) (ω : ℤ → ℤ) : Finset ℤ :=
  (pc.changed c).biUnion fun η => pc.vote χ L H η l ω ∩ pc.tiesProc χ L η l ω

/-- A change of the input by `τ = ±1` on `[y₁,y₂]`: "the interval on which `g_i` changes is found by binary search …
in the higher one of the two versions", with the condition of Lemma "Change of maxima". -/
def inputJ (P : Finset Pt) (l : ℤ) (ω : ℤ → ℤ) (y₁ y₂ τ : ℤ) : Finset ℤ :=
  let ωh := if τ = 1 then bump ω y₁ y₂ τ else ω
  (Icc l pc.xp).filter fun z =>
    (y₁ : WithTop ℤ) ≤ pc.readLeast χ P l ωh z ∧ pc.readGreatest χ P l ωh z ≤ (y₂ : WithBot ℤ)

end Piece

end RangeLIS.PaperText.Below
