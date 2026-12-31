import RangeLIS.Curve.RBirthDefs

/-!
# The birth of a layer for inputs with clips: the program (definitions only)

**Paper:** `lem:joint`, `lem:layer-solvers`.

Source: H, "H. Statement": inputs `ω_i(x)` for `l_i ≤ x ≤ e`, `X_i = X ∩ [l_i, e]`; R2: "For a restricted search in the finite extensions clip to physical sites first."  Statement: `USClip.lean`.

`legBirthT` (R2, (5)) takes weights whose whole range is less than the slope `L` of the legs.  An input with a clip `l_i` inside the sites is continued below `l_i` with a slope `Λ`, and H, G and T2 ask for `Λ ≥ L`.  So such inputs do not fit there.
Here the two selectors of paper 2 get the clips; then the physical triples are `l_i ≤ x ≤ h(p) ≤ j`.  What the program answers if there is no physical site or pivot:

* **sites** `s … t`: the weight rises below the clip faster than a leg falls, and above the clip a leg falls faster than the weight rises; so the winner is the last site if all are below the clip, otherwise the first one that is not below it.
* **pivots** `q … q'`: those lower than the clip get better upwards, those higher than the terminal get worse upwards; so only the last one of the first kind and the first one of the second kind are compared.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps WaveLIS
open RangeLIS.BelowHalf.Sel (Frame2 Two legSrc buildLegs Tree)
open DynLIS.CubeBlock.K3 (first)

/-- The winner among the sites `s … t` if none of them is physical; `l` is the clip. -/
def clipSite (l s t : ℤ) : ℤ := if t < l then t else max s l

/-- A selector's answer about sites. -/
def sitesT (low : ℤ → Steps ℤ) (i s t : ℤ) (r : Option (ℤ × ℤ × ℤ)) : Steps (ℤ × ℤ) := match r with
  | none => do
    let l ← low i
    return (clipSite l s t, clipSite l s t)
  | some v => return v.2

/-- The better one of the pivots `m-1` and `m` among `q … q'` at the terminal `j`, the lower one at a tie; `w` reads the first maxima, `c` the second leg. -/
def twoPivotsT (w : ℤ → Steps ℤ) (c : Entry) (j q q' m : ℤ) : Steps (ℤ × ℤ) :=
  if m = q then return (q, q)
  else if m = q' + 1 then return (q', q')
  else do
    let u ← w (m - 1)
    let u' ← c (m - 1) j
    let v ← w m
    let v' ← c m j
    return if v + v' ≤ u + u' then (m - 1, m - 1) else (m, m)

/-- A selector's answer about the pivots `q … q'` at the terminal `j`; `h` reads the heights. -/
def pivotsT (low : ℤ → Steps ℤ) (w : ℤ → Steps ℤ) (c : Entry) (h : ℤ → Steps ℤ) (i j q q' : ℤ) (r : Option (ℤ × ℤ × ℤ)) : Steps (ℤ × ℤ) := match r with
  | none => do
    let l ← low i
    let m ← first q q' fun p => do
      let y ← h p
      return decide (l ≤ y)
    twoPivotsT w c j q q' m
  | some v => return v.2

/-- **The birth of a layer** for the weights `f` with the clips `low`; the rest as in `legBirthT`. -/
def clipBirthT (X : Slab) (z₀ z₁ : ℤ) (f : Entry) (low : ℤ → Steps ℤ) (ra rc : Entry) (h : ℤ → Steps ℤ) (L : ℤ) (Z : List Point) : Steps Birth := do
  let B : Frame2 := ⟨X.i₀, X.i₁, X.x₀, X.x₁, X.p₀, X.p₁, z₁⟩
  let S := legSrc f low ra rc h X.p₀ X.p₁ z₀
  let T ← buildLegs S B Z
  let pick : Pick := fun i p s t => do
    let r ← T.one.read S.src1 B.one i p s t
    sitesT low i s t r
  let W : ℤ → ℤ → Steps ℤ := fun i p => do
    let r ← pick i p X.x₀ X.x₁
    scoreT f (extA ra h L) i p r.1
  let pick₂ : ℤ → Pick₂ := fun i j q q' => do
    let r ← T.two.read (S.src2 B T.one) B.two i j q q'
    pivotsT low (W i) (extC rc h L) h i j q q' r
  return ⟨X, z₀, z₁, pick, fun i => soloBase (pick₂ i) (W i) (extC rc h L) X.p₀ X.p₁ z₀ z₁⟩

end RangeLIS.Curve
