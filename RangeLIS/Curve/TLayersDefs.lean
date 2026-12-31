import RangeLIS.Curve.TEndMain

/-!
# T3: all layers of a high cell (definitions only)

**Paper:** `lem:endpoints`.

"For an ordered list of pairs solve each layer separately at `s`. … The maximum over layers is exact by density and concatenation.  Keep the first contact of every attaining layer at each queried pair."

| text | here |
|---|---|
| one layer, its restricted solver at `v` and the screens of its leg differences between `v` and `s` | `EndLayer` (what is stored), `LayerData` (what it means) |
| "differences on the extended parts are zero" (H), "extend below it by the same negative steep penalty at both dates" | the screens are for `clipA`, `clipC`: the leg difference where the pivot is eligible, zero elsewhere, on full rectangles |
| "concatenation" | `EndLayer.Good.offer`: the two legs together are at most the raw value |
| "density" | in `layers_good` only this is used: the raw value is zero, or some layer has a contact.  That most layers have one is used in the screen (`TCell.lean`) |
| "the first contact of every attaining layer" | `Contact`: the first pivot whose legs give the raw value, `none` if there is none |
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)

/-- One layer as it is stored: the solver of the endpoint, and the screens of the two leg differences. -/
structure EndLayer where
  base : Fixed
  QA : Screen
  QC : Screen

/-- What one layer means: the heights of the pivots, the legs at the endpoint `v` (`A, C`) and at the date `s` (`A', C'`), the flags and the price of its screens. -/
structure LayerData where
  ht : ℤ → ℤ
  A : Mat
  C : Mat
  A' : Mat
  C' : Mat
  φ : ℕ
  ρ : ℕ

/-- One layer with its meaning. -/
abbrev Leg := EndLayer × LayerData

/-- The pivot `p` is eligible for the pair `(x, j)`: `x ≤ p₂ ≤ j`. -/
def Leg.May (l : Leg) (x j p : ℤ) : Prop := (l.1.base.p₀ ≤ p ∧ p ≤ l.1.base.p₁) ∧ x ≤ l.2.ht p ∧ l.2.ht p ≤ j

/-- The pivot is a contact of `(x, j)` at the date `s`, for the raw score `T`. -/
def Leg.Hit (l : Leg) (T : Mat) (x j p : ℤ) : Prop := l.May x j p ∧ l.2.A' x p + l.2.C' p j = T x j

/-- The change of the first leg, zero where the pivot is not eligible. -/
def Leg.clipA (l : Leg) : Mat := fun x p => if x ≤ l.2.ht p then l.2.A' x p - l.2.A x p else 0

/-- The change of the second leg, zero where the pivot is not eligible. -/
def Leg.clipC (l : Leg) : Mat := fun p j => if l.2.ht p ≤ j then l.2.C' p j - l.2.C p j else 0

/-- **A layer of the cell `x₀ … x₁` by `z₀ … z₁`** whose raw score at the date `s` is `T`. -/
structure Leg.Good (l : Leg) (x₀ x₁ z₀ z₁ : ℤ) (T : Mat) (κ n : ℕ) : Prop where
  solver : l.1.base.Good l.2.ht x₀ x₁ z₀ z₁ l.2.A l.2.C κ n
  testA : l.1.QA.Good (full x₀ x₁ l.1.base.p₀ l.1.base.p₁) l.clipA κ l.2.φ l.2.ρ
  testC : l.1.QC.Good (full l.1.base.p₀ l.1.base.p₁ z₀ z₁) l.clipC κ l.2.φ l.2.ρ
  risesA : Rising (l.1.base.shapeA x₀ x₁) l.2.A'
  risesC : Rising (l.1.base.shapeC l.2.ht z₀ z₁) l.2.C'
  offer : ∀ x j p, x₀ ≤ x → x ≤ x₁ → z₀ ≤ j → j ≤ z₁ → l.May x j p → l.2.A' x p + l.2.C' p j ≤ T x j

/-! ### The program -/

/-- One layer more for every pair: the greatest value so far, and what each layer said. -/
def tackT : List (Option (ℤ × ℤ)) → List (ℤ × List (Option (ℤ × ℤ))) → Steps (List (ℤ × List (Option (ℤ × ℤ))))
  | o :: A, r :: R => do
    tick
    let R' ← tackT A R
    return (match o with | none => r.1 | some a => max r.1 a.1, o :: r.2) :: R'
  | _, _ => do tick; return []

/-- "solve each layer separately" -/
def stackT (xs : List (ℤ × ℤ)) : List EndLayer → Steps (List (ℤ × List (Option (ℤ × ℤ))))
  | [] => mapL (fun _ => (0, [])) xs
  | e :: E => do
    let R ← stackT xs E
    let A ← atT e.base e.QA e.QC xs
    tackT A R

/-- The pivot, if the layer attained the greatest value. -/
def attained (v : ℤ) (o : Option (ℤ × ℤ)) : Option ℤ := o.bind fun a => if a.1 = v then some a.2 else none

/-- **Values and first contacts of an ordered list of pairs at the date `s`**: "Compare all results", "Keep the first contact of every attaining layer". -/
def layersT (E : List EndLayer) (xs : List (ℤ × ℤ)) : Steps (List (ℤ × List (Option ℤ))) := do
  let R ← stackT xs E
  traverseL (fun r : ℤ × List (Option (ℤ × ℤ)) => do
    let c ← mapL (attained r.1) r.2
    return (r.1, c)) R

/-- What is said about one layer at the pair `(x, j)`. -/
def Contact (l : Leg) (T : Mat) (x j : ℤ) : Option ℤ → Prop
  | none => ∀ p, ¬ l.Hit T x j p
  | some p => IsLeast {p | l.Hit T x j p} p

end RangeLIS.Curve
