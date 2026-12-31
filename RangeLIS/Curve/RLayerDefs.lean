import RangeLIS.Curve.RJointDefs
import RangeLIS.Curve.RIndexDefs

/-!
# R5, one layer: the programs (definitions only)

**Paper:** `lem:layer-solvers`.

Source: R5 "Charges on one layer".  Statements: `RLayerStatements.lean`.

A layer has names `i` with weights `f_i(x)`, the first leg `A(x, p)` and the second leg `C(p, j)` at one reference.  Its state (`LayerSolver`) has the restricted solver of `f_i(x) + A(x, p)` for all names (R2), and for each name the live maximum of `W_i(p) + C(p, j)`, `W_i(p) = max_x (f_i(x) + A(x, p))`.

* `refitT`: **a leg adoption**.  "Install R1 separately on these two differences"; "For each name keep the weights frozen while first calculating the change in `W_i`. Use R3 with the implicit switch tree from R2 on the old restricted oracle"; "it supplies `O(c)` unit weight changes in R4 on the second product. Use R4 with the second leg and these weights. The first joint selector is then updated by R2 on the supplied per-pivot changes, using the final first matrix".
* `reweighT`: **a new exterior input family**.  "On each affected name use a temporary implicit tree from R2 … to obtain the signed intervals of the `W_i` change. Use the existing second live maximum for these shifts. Use R2 on the whole settled family to repair the first solver, retaining both dates."

**Differences against the text.**  (1) In `reweighT` the change of `W_i` for all unit intervals of one name is found in one call of R3 (the matrix change is a stripe for each interval), not interval by interval.  (2) The normalization of the weights ("subtracting the value at the first usable site") is left to the caller: `f` may be any family with the same differences.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Store (Cold Vec Table)
open RangeLIS.BelowHalf.Dual (Base Roots)

/-- What is fixed at the birth of a layer: names, sites, pivots, terminals, the initial restricted oracle, and for each name the initial functions of its live maximum. -/
structure Birth where
  X : Slab
  z₀ : ℤ
  z₁ : ℤ
  pick : Pick
  base : ℤ → Base

/-- One version of the solvers of a layer. -/
structure LayerSolver where
  J : Sw
  L : Table Roots

/-- **The unit intervals of a function given by runs**: a scalar and the jumps, each on the rest of the order. `u`: the value before. -/
def unitsT (hi : ℤ) : ℤ → List Piece → Steps (List (Bool × ℤ × ℤ))
  | _, [] => do tick; return []
  | u, p :: P => do
    tick
    let r ← unitsT hi p.2.2 P
    copiesT (decide (u < p.2.2), p.1, hi) (p.2.2 - u).natAbs r
where
  /-- `k` copies in front of a list -/
  copiesT (w : Bool × ℤ × ℤ) : ℕ → List (Bool × ℤ × ℤ) → Steps (List (Bool × ℤ × ℤ))
    | 0, r => do tick; return r
    | k + 1, r => do
      tick
      let r' ← copiesT w k r
      return w :: r'

/-- The axes of the first product: sites × pivots. -/
def Birth.axes (K : Birth) : Axes := ⟨K.X.x₀, K.X.x₁, K.X.p₀, K.X.p₁, K.X.d⟩

/-- **One name at a change of its first product and of `C`**: `Q₁` is the screen of the change of `f_i(x) + A(x, p)`, `Q₂` that of `C`. -/
def nameT (K : Birth) (s : LayerSolver) (f a c : Entry) (Q₁ Q₂ : Screen) (L : Table Roots) (i : ℤ) : Steps (Table Roots) := do
  let R ← s.L.get i
  match R with
  | none => return L
  | some R => do
    let w ← lineStart K.X.x₀ K.X.x₁
    let g ← runsT (lineSolver K.pick K.X f a s.J i K.X.x₀ K.X.x₁ K.X.p₀ K.X.p₁) Q₁ K.axes w
    let ws ← unitsT K.X.p₁ 0 g
    let r ← swapT (K.base i) c Q₂ R ws
    L.put i r.1

/-- The names `i, i+1, …`, `k` of them. -/
def namesT (K : Birth) (s : LayerSolver) (f a c : Entry) (Q₁ Q₂ : Screen) : ℕ → ℤ → Table Roots → Steps (Table Roots)
  | 0, _, L => do tick; return L
  | k + 1, i, L => do
    tick
    let L' ← nameT K s f a c Q₁ Q₂ L i
    namesT K s f a c Q₁ Q₂ k (i + 1) L'

/-- **A leg adoption.**  `f`, `a`, `c`: the weights and the old legs; `a'`: the new first leg; `VA`, `VC`: for the pivots the intervals of the change of both legs, in the vertical argument.  Returned: the new version, and the R1 indices of the changes of `A` and of `C`. -/
def refitT (K : Birth) (s : LayerSolver) (f a a' c : Entry) (VA VC : List Shift) : Steps (LayerSolver × RectIndex × RectIndex) := do
  let RA ← mapL (fun v : Shift => ((⟨v.2.1, v.2.2.1, v.1, v.1⟩, v.2.2.2) : Rect)) VA
  let IA ← rectsT K.X.x₀ K.X.x₁ K.X.p₀ K.X.p₁ RA
  let RC ← mapL (fun v : Shift => ((⟨v.1, v.1, v.2.1, v.2.2.1⟩, v.2.2.2) : Rect)) VC
  let IC ← rectsT K.X.p₀ K.X.p₁ K.z₀ K.z₁ RC
  let L ← namesT K s f a c (sumScreen [IA.testT]) (sumScreen [IC.testT]) (K.X.i₁ + 1 - K.X.i₀).toNat K.X.i₀ s.L
  let J ← jointSetT K.pick K.X f a' s.J [] VA
  return (⟨J, L⟩, IA, IC)

/-- The screen of the difference zero. -/
def zeroScreen : Screen where
  points L := mapL (fun _ => 0) L
  test L := mapL (fun _ => some 0) L

/-- The unit intervals of the names, one list for all. -/
def unitShiftsT : List (ℤ × List (Bool × ℤ × ℤ)) → Steps (List Shift)
  | [] => do tick; return []
  | u :: U => do
    tick
    let r ← unitShiftsT U
    let v ← mapL (fun w : Bool × ℤ × ℤ => ((u.1, w.2.1, w.2.2, BelowHalf.Dual.sign w.1) : Shift)) u.2
    appendL v r

/-- The live maxima of the affected names, each with the stripes of its own changes. -/
def reweighNamesT (K : Birth) (s : LayerSolver) (f a c : Entry) : List (ℤ × List (Bool × ℤ × ℤ)) → Table Roots → Steps (Table Roots)
  | [], L => do tick; return L
  | u :: U, L => do
    tick
    let W₀ ← Stripe.zeroT K.X.x₀ K.X.x₁
    let P ← mapL (fun x : Bool × ℤ × ℤ => ((x.2.1, x.2.2, BelowHalf.Dual.sign x.1) : Piece)) u.2
    let W ← W₀.addAllT 1 P
    let L' ← nameT K s f a c (zeroScreen.plusRows W) zeroScreen L u.1
    reweighNamesT K s f a c U L'

/-- **A new input family.**  `U`: the affected names, each with the signed unit intervals of the change of its weights; `f'` reads the new weights. -/
def reweighT (K : Birth) (s : LayerSolver) (f f' a c : Entry) (U : List (ℤ × List (Bool × ℤ × ℤ))) : Steps LayerSolver := do
  let L ← reweighNamesT K s f a c U s.L
  let V ← unitShiftsT U
  let J ← jointSetT K.pick K.X f' a s.J V []
  return ⟨J, L⟩

/-- **The first version**: "with (5) and R4 initialize a live maximum of `W_i + C⁰` for each nonempty input". -/
def birthT (K : Birth) : Steps LayerSolver := do
  let L₀ ← Table.start K.X.i₀ K.X.i₁
  let L ← go (K.X.i₁ + 1 - K.X.i₀).toNat K.X.i₀ L₀
  return ⟨.nil, L⟩
where
  go : ℕ → ℤ → Table Roots → Steps (Table Roots)
    | 0, _, L => do tick; return L
    | k + 1, i, L => do
      tick
      let R ← BelowHalf.Dual.start (K.base i)
      let L' ← L.put i R
      go k (i + 1) L'

end RangeLIS.Curve
