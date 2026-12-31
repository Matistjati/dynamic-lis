import RangeLIS.Curve.RLayerDefs
import RangeLIS.BelowHalf.SelGridDefs

/-!
# R2 and R5, the birth of a layer: the programs (definitions only)

**Paper:** `lem:joint`, `lem:layer-solvers`.

Source: R2, around (5); paper 2, "Shared selector", "Rows without points", "Pivots as rows", and "Start" of the live maximum.  Statements: `RBirthStatements.lean`.

* `legFirst`, `legSecond`: the two legs of a layer with the steep extension of H: `A(x, p) = -L (x - p₂)` for `x > p₂`, `C(p, j) = -L (p₂ - j)` for `j < p₂`.
* `legBirthT`: the two selectors of paper 2 on the **physical** domains (`buildLegs`), and what they give for the extended matrices: "for a restricted search in the finite extensions clip to physical sites first. If entirely artificial, take the earliest site".
* `soloBase`: the initial functions of one live maximum from a restricted oracle: "initial switches need not be constructed when a direct interval oracle exists".
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps WaveLIS
open RangeLIS.BelowHalf (Dual.Base)
open RangeLIS.BelowHalf.Store (Cold)
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.BelowHalf.Sel (Frame2 Two legSrc buildLegs Tree)
open DynLIS.CubeBlock.K3 (first)

/-- The first leg from the vertices `(a, x)` to the marks, extended. -/
def legFirst (Z : List Point) (a : ℤ) (mk : ℤ → Point) (L : ℤ) : Mat := fun x p => if x ≤ (mk p).2 then score Z (a, x) (mk p) else -L * (x - (mk p).2)

/-- The second leg from the marks to the vertices `(b, j)`, extended. -/
def legSecond (Z : List Point) (b : ℤ) (mk : ℤ → Point) (L : ℤ) : Mat := fun p j => if (mk p).2 ≤ j then score Z (mk p) (b, j) else -L * ((mk p).2 - j)

/-- A restricted oracle of one name for its second product: the terminal, and an interval of pivots. -/
abbrev Pick₂ := (j q q' : ℤ) → Steps (ℤ × ℤ)

/-- The maximum over the pivots `q … q'`. -/
def soloMax (C : Pick₂) (w : ℤ → Steps ℤ) (c : Entry) (j q q' : ℤ) : Steps ℤ := do
  let r ← C j q q'
  let u ← w r.1
  let v ← c r.1 j
  return u + v

/-- **The least slack of the pivots `s … t`**, with the terminal where it is found; "so one looks at two columns": the first terminal whose least winner is not before `s`, and the terminal before it. -/
def soloLeast (C : Pick₂) (w : ℤ → Steps ℤ) (c : Entry) (p₀ p₁ z₀ z₁ s t : ℤ) : Steps (ℤ × ℤ) := do
  let m ← first z₀ z₁ fun j => do
    let r ← C j p₀ p₁
    return decide (s ≤ r.1)
  let gap : ℤ → Steps ℤ := fun j => do
    let g ← soloMax C w c j p₀ p₁
    let v ← soloMax C w c j s t
    return g - v
  if m = z₀ then
    let g ← gap m
    return (g, m)
  else if m = z₁ + 1 then
    let g ← gap z₁
    return (g, z₁)
  else
    let g ← gap m
    let g' ← gap (m - 1)
    return if g' ≤ g then (g', m - 1) else (g, m)

/-- **The initial functions of a live maximum**: weights `w`, matrix `c`. -/
def soloBase (C : Pick₂) (w : ℤ → Steps ℤ) (c : Entry) (p₀ p₁ z₀ z₁ : ℤ) : Dual.Base where
  lo := p₀
  hi := p₁
  x0 := z₀
  x1 := z₁
  adm _ := return z₀
  b := Cold.points w
  G := Cold.points fun j => soloMax C w c j p₀ p₁
  u := Cold.points fun p => do
    let y ← soloLeast C w c p₀ p₁ z₀ z₁ p p
    first z₀ (y.2 - 1) fun j => do
      let g ← soloMax C w c j p₀ p₁
      let v ← soloMax C w c j p p
      return decide (g - v ≤ y.1)
  z := ⟨fun p => do let y ← soloLeast C w c p₀ p₁ z₀ z₁ p p; return y.1, fun s t => do let y ← soloLeast C w c p₀ p₁ z₀ z₁ s t; return y.1⟩

/-- A reader of an extended leg from a reader `r` of the physical scores; `h` reads the heights of the marks. -/
def extA (r : Entry) (h : ℤ → Steps ℤ) (L : ℤ) : Entry := fun x p => do
  let y ← h p
  if x ≤ y then r x p else return -L * (x - y)

def extC (r : Entry) (h : ℤ → Steps ℤ) (L : ℤ) : Entry := fun p j => do
  let y ← h p
  if y ≤ j then r p j else return -L * (y - j)

/-- **The birth of a layer.**  `f`: the weights; `ra`, `rc`: the physical scores of the legs; `h`: the heights of the marks; `Z`: the points of the cell. -/
def legBirthT (X : Slab) (z₀ z₁ : ℤ) (f ra rc : Entry) (h : ℤ → Steps ℤ) (L : ℤ) (Z : List Point) : Steps Birth := do
  let B : Frame2 := ⟨X.i₀, X.i₁, X.x₀, X.x₁, X.p₀, X.p₁, z₁⟩
  let S := legSrc f (fun _ => return X.x₀) ra rc h X.p₀ X.p₁ z₀
  let T ← buildLegs S B Z
  let pick : Pick := fun i p s t => do
    let r ← T.one.read S.src1 B.one i p s t
    return match r with
      | none => (s, s)
      | some v => v.2
  let pick₂ : ℤ → Pick₂ := fun i j q q' => do
    let r ← T.two.read (S.src2 B T.one) B.two i j q q'
    return match r with
      | none => (q, q)
      | some v => v.2
  let W : ℤ → ℤ → Steps ℤ := fun i p => do
    let r ← pick i p X.x₀ X.x₁
    scoreT f (extA ra h L) i p r.1
  return ⟨X, z₀, z₁, pick, fun i => soloBase (pick₂ i) (W i) (extC rc h L) X.p₀ X.p₁ z₀ z₁⟩

end RangeLIS.Curve
