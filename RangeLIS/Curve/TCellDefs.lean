import RangeLIS.Curve.TLayers
import RangeLIS.Curve.SMain

/-!
# T3: the raw screen of a high cell from one endpoint of its life (definitions only)

**Paper:** `lem:endpoints`.

"For the screen of the raw difference take just the one factor of S2 with the same cell at both dates.  Use the preceding calculation at the corners at `s`, and the static solvers at `v`.  S2 (6) and (10) give the tests, with no boundary case.  Genuinely nonconstant boxes number at most `2k` by the physical mask property.  Thus S4 gives the promised flag count and price."

The dates: `false` is the endpoint `v` of the life (birth or retirement), `true` the requested date `s`.

| text | here |
|---|---|
| "the preceding calculation at the corners at `s`" | `layersT` on the four ordered lists of corners |
| "the static solvers at `v`" | the same program with screens that always say zero (`EndLayer.still`): the first bisection then ends at once, with one call of the restricted oracle for each pair |
| the tests (6), "Keep layers with all four contacts", "For both dates screen the two differences on `I_d × P_d`, `P_d × J_d`" | `legsT`: for each layer four ordered lists; a box without all four contacts is left out |
| "answer each still surviving box by the two-date values at its feasible corners" | `ruling` |
| all that is assumed about the cell | `HighCell` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)

/-! ### The endpoint itself -/

/-- "With no actual events all leg differences are zero." -/
def calmScreen : Screen := ⟨fun L => mapL (fun _ => 0) L, fun L => mapL (fun _ => some 0) L⟩

/-- The layer at the endpoint of the life. -/
def EndLayer.still (e : EndLayer) : EndLayer := ⟨e.base, calmScreen, calmScreen⟩

/-- The layer at the date `d`. -/
def Leg.on (l : Leg) : Bool → Leg
  | true => l
  | false => (l.1.still, { l.2 with A' := l.2.A, C' := l.2.C, φ := 0, ρ := 0 })

/-! ### The cell -/

/-- **A high cell** `X × Z = [x₀, x₁] × [z₀, z₁]` during a life: its raw score `T false` at the endpoint `v` and `T true` at the date `s`, its layers `E`; at most `g` boxes of an ordered list have a change that is not constant. -/
structure HighCell (E : List Leg) (x₀ x₁ z₀ z₁ : ℤ) (T : Bool → Mat) (g κ n : ℕ) : Prop where
  one : 1 ≤ κ
  some : 0 < E.length
  layer : ∀ l ∈ E, l.Good x₀ x₁ z₀ z₁ (T true) κ n
  /-- increasing differences of the legs at the endpoint -/
  risesA : ∀ l ∈ E, Rising (l.1.base.shapeA x₀ x₁) l.2.A
  risesC : ∀ l ∈ E, Rising (l.1.base.shapeC l.2.ht z₀ z₁) l.2.C
  /-- concatenation at the endpoint -/
  offer : ∀ l ∈ E, ∀ x j p, x₀ ≤ x → x ≤ x₁ → z₀ ≤ j → j ≤ z₁ → l.May x j p → l.2.A x p + l.2.C p j ≤ T false x j
  rises : ∀ d, Rising (full x₀ x₁ z₀ z₁) (T d)
  pos : ∀ d x j, x₀ ≤ x → x ≤ x₁ → z₀ ≤ j → j ≤ z₁ → 0 ≤ T d x j
  /-- "coverage of every pair at each date on a fraction at least `1-η`, `η ≤ 1/100`" -/
  cover : ∀ d x j, x₀ ≤ x → x ≤ x₁ → z₀ ≤ j → j ≤ z₁ → 100 * Nat.card {γ : Fin E.length // ¬ ∃ p, ((E.get γ).on d).Hit (T d) x j p} ≤ E.length
  /-- "Genuinely nonconstant boxes number at most `2k` by the physical mask property." -/
  few : ∀ L : List Box, (∀ b ∈ L, b.In (full x₀ x₁ z₀ z₁) ∧ ¬ Flat (fun x j => T true x j - T false x j) b) → Ordered L → L.length ≤ g

/-! ### The program -/

variable {α β : Type}

/-- Two lists member by member. -/
def pairT : List α → List β → Steps (List (α × β))
  | a :: L, b :: R => do
    tick
    let r ← pairT L R
    return (a, b) :: r
  | _, _ => do tick; return []

/-- Both, member by member. -/
def andT : List Bool → List Bool → Steps (List Bool)
  | a :: L, b :: R => do
    tick
    let r ← andT L R
    return (a && b) :: r
  | _, _ => do tick; return []

/-- The boxes that are there. -/
def presentT : List (Option α) → Steps (List α)
  | [] => do tick; return []
  | o :: L => do
    tick
    let r ← presentT L
    match o with
    | none => return r
    | some a => return a :: r

/-- The answers put back; a box that was left out has passed. -/
def spreadT : List (Option α) → List (Option β) → Steps (List Bool)
  | none :: L, R => do
    tick
    let r ← spreadT L R
    return true :: r
  | some _ :: L, a :: R => do
    tick
    let r ← spreadT L R
    return a.isSome :: r
  | _, _ => do tick; return []

/-- A screen on the boxes that are there. -/
def someT (Q : Screen) (L : List (Option Box)) : Steps (List Bool) := do
  let F ← presentT L
  let R ← Q.test F
  spreadT L R

/-- A box and what is left of the lists of contacts of its lower (`p`) and upper (`q`) corner at both dates, one entry for each layer. -/
structure Probe where
  b : Box
  p₀ : List (Option ℤ)
  p₁ : List (Option ℤ)
  q₀ : List (Option ℤ)
  q₁ : List (Option ℤ)

/-- "layers with all four contacts": the intervals `P_0`, `P_1` between the two contacts of each date. -/
def Probe.spans (p : Probe) : Option ((ℤ × ℤ) × ℤ × ℤ) :=
  match p.p₀.headD none, p.p₁.headD none, p.q₀.headD none, p.q₁.headD none with
  | some a, some b, some c, some d => some ((a, c), b, d)
  | _, _, _, _ => none

/-- `I × P_d` -/
def Probe.boxA (d : Bool) (p : Probe) : Option Box := p.spans.map fun s => let i := if d then s.2 else s.1; ⟨p.b.r₁, p.b.r₂, i.1, i.2⟩

/-- `P_d × J` -/
def Probe.boxC (d : Bool) (p : Probe) : Option Box := p.spans.map fun s => let i := if d then s.2 else s.1; ⟨i.1, i.2, p.b.c₁, p.b.c₂⟩

def Probe.next (p : Probe) : Probe := ⟨p.b, p.p₀.tail, p.p₁.tail, p.q₀.tail, p.q₁.tail⟩

/-- **The tests (6)** of all layers. -/
def legsT : List EndLayer → List Probe → List Bool → Steps (List Bool)
  | [], _, ok => do tick; return ok
  | e :: E, K, ok => do
    let a₀ ← mapL (Probe.boxA false) K
    let a₁ ← mapL (Probe.boxA true) K
    let c₀ ← mapL (Probe.boxC false) K
    let c₁ ← mapL (Probe.boxC true) K
    let s ← someT e.QA a₀
    let t ← someT e.QA a₁
    let u ← someT e.QC c₀
    let v ← someT e.QC c₁
    let k₁ ← andT ok s
    let k₂ ← andT k₁ t
    let k₃ ← andT k₂ u
    let k₄ ← andT k₃ v
    let K' ← mapL Probe.next K
    legsT E K' k₄

/-- Values and contacts at both dates. -/
abbrev Two := (ℤ × List (Option ℤ)) × ℤ × List (Option ℤ)

def Two.gain (r : Two) : ℤ := r.2.1 - r.1.1

def twoT (E : List EndLayer) (L : List (ℤ × ℤ)) : Steps (List Two) := do
  let E₀ ← mapL EndLayer.still E
  let a ← layersT E₀ L
  let b ← layersT E L
  pairT a b

/-- The constant, if the box has passed and its four corners agree. -/
def ruling (ok : Bool) (p q u v : ℤ) : Option ℤ := if ok ∧ q = p ∧ u = p ∧ v = p then some p else none

/-- **T3, the raw screen**: for an ordered list of boxes inside the cell the change of the raw score between the endpoint of the life and the date `s`. -/
def cellT (E : List EndLayer) (L : List Box) : Steps (List (Option ℤ)) := do
  let LP ← mapL (fun b : Box => (b.r₁, b.c₁)) L
  let LQ ← mapL (fun b : Box => (b.r₂, b.c₂)) L
  let LU ← mapL (fun b : Box => (b.r₁, b.c₂)) L
  let LV ← mapL (fun b : Box => (b.r₂, b.c₁)) L
  let P ← twoT E LP
  let Q ← twoT E LQ
  let U ← twoT E LU
  let V ← twoT E LV
  let PQ ← pairT P Q
  let UV ← pairT U V
  let R ← pairT PQ UV
  let B ← pairT L PQ
  let K ← mapL (fun x : Box × Two × Two => (⟨x.1, x.2.1.1.2, x.2.1.2.2, x.2.2.1.2, x.2.2.2.2⟩ : Probe)) B
  let ok₀ ← mapL (fun _ => true) L
  let ok ← legsT E K ok₀
  let Z ← pairT ok R
  mapL (fun z : Bool × (Two × Two) × Two × Two => ruling z.1 z.2.1.1.gain z.2.1.2.gain z.2.2.1.gain z.2.2.2.gain) Z

end RangeLIS.Curve
