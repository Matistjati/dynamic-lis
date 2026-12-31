import RangeLIS.Curve.RSwapDefs

/-!
# R2, the restricted solver of many inputs: the programs (definitions only)

**Paper:** `lem:joint`.

Source: R2, from "We need to **keep** the first restricted oracle" to the end, with full matrices.  Statements: `RJointStatements.lean`.

Inputs (names) `i`, sites `x`, pivots `p`; score `f_i(x) + A(x, p)`.  A question is `(i, p)` and an interval of sites.

* `Pick`: "the cold interval oracle": the least and the greatest winner of a question **at the initial date**.  It returns no score: "that oracle gives its actual winner, whose score is evaluated at the current date".
* `Sw`: "a binary tree over the physical `X`"; "store in a tree on names the first pivot `F(i)` choosing right, allowing the sentinel one past the end. Use both tie rules." Two stores: `lo` for the least winner (right only if it is better), `hi` for the greatest one (right also if it is as good).
  `nil`: "the whole node has never been affected internally"; "until touched the initial threshold is given by bisection using the cold interval oracle" (`coldTh`).
* `repairT`: "Every interval change marks the ancestors straddling a boundary … Process bottom up"; `clampT`: a marked pivot; `rowT`: a marked name, afterwards.
* `lineSolver`: one name with private changes, on a part of the sites and pivots, as a `Solver` for R3.

**Differences against the text.**  (1) All matrices are full (extended); so no node is restricted to "inputs and pivots … admitting all of `I`".  (2) The marks go down the tree with the recursion, instead of a list for each node.  (3) `lineSolver` repairs a private tree after every unit shift.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Store (Cold Vec)
open DynLIS.CubeBlock.K3 (first)

/-- Names `i₀ … i₁`, sites `x₀ … x₁`, pivots `p₀ … p₁`; `d` halvings are enough for the sites. -/
structure Slab where
  i₀ : ℤ
  i₁ : ℤ
  x₀ : ℤ
  x₁ : ℤ
  p₀ : ℤ
  p₁ : ℤ
  d : ℕ

/-- The least and the greatest winner for the name `i` and the pivot `p` among the sites `s … t`. -/
abbrev Pick := (i p s t : ℤ) → Steps (ℤ × ℤ)

/-- A reader of a matrix. -/
abbrev Entry := ℤ → ℤ → Steps ℤ

/-- The tree of choice switches. -/
inductive Sw where
  | nil : Sw
  | node (lo hi : Vec) (l r : Sw) : Sw

/-- The initial thresholds of the node `x … y`: the first pivot for which the winner of the node lies in the right half. -/
def coldTh (C : Pick) (X : Slab) (tie : Bool) (x y : ℤ) : Cold :=
  ⟨fun i => first X.p₀ X.p₁ fun p => do
    let r ← C i p x y
    return decide ((x + y) / 2 < if tie then r.2 else r.1), fun _ _ => return 0⟩

/-- The winner of the whole node `x … y`. -/
def winT (C : Pick) (X : Slab) (tie : Bool) (i p : ℤ) : Sw → ℤ → ℤ → Steps ℤ
  | .nil, x, y => do
    tick
    let r ← C i p x y
    return if tie then r.2 else r.1
  | .node lo hi l r, x, y => do
    tick
    let F ← (if tie then hi else lo).get (coldTh C X tie x y) i
    if F ≤ p then winT C X tie i p r ((x + y) / 2 + 1) y else winT C X tie i p l x ((x + y) / 2)

/-- The score of a site at the present date. -/
def scoreT (f a : Entry) (i p x : ℤ) : Steps ℤ := do
  let u ← f i x
  let v ← a x p
  return u + v

/-- The better of two offers `(score, site)`, the first from the left. -/
def better (tie : Bool) : Option (ℤ × ℤ) → Option (ℤ × ℤ) → Option (ℤ × ℤ)
  | none, b => b
  | a, none => a
  | some a, some b => if a.1 < b.1 ∨ tie = true ∧ a.1 = b.1 then some b else some a

/-- The winner among the sites `s … t` of the node `x … y`, with its score. -/
def rPickT (C : Pick) (X : Slab) (f a : Entry) (tie : Bool) (i p s t : ℤ) : Sw → ℤ → ℤ → Steps (Option (ℤ × ℤ))
  | T, x, y => do
    tick
    if y < s ∨ t < x then return none
    else if s ≤ x ∧ y ≤ t then
      let w ← winT C X tie i p T x y
      let v ← scoreT f a i p w
      return some (v, w)
    else match T with
      | .nil => do
        let r ← C i p (max x s) (min y t)
        let w := if tie then r.2 else r.1
        let v ← scoreT f a i p w
        return some (v, w)
      | .node _ _ l r => do
        let u ← rPickT C X f a tie i p s t l x ((x + y) / 2)
        let v ← rPickT C X f a tie i p s t r ((x + y) / 2 + 1) y
        return better tie u v
termination_by T => T

/-- **A question**: the maximum over the sites `s … t`, its least and its greatest winner. -/
def jointAskT (C : Pick) (X : Slab) (f a : Entry) (J : Sw) (i p s t : ℤ) : Steps (ℤ × ℤ × ℤ) := do
  let u ← rPickT C X f a false i p s t J X.x₀ X.x₁
  let v ← rPickT C X f a true i p s t J X.x₀ X.x₁
  return ((u.getD (0, 0)).1, (u.getD (0, 0)).2, (v.getD (0, 0)).2)

/-! ### Repair -/

/-- "One gets the winner of the right half": the present decision at the name `i` and the pivot `p`, from the finished halves. -/
def rightT (C : Pick) (X : Slab) (f a : Entry) (tie : Bool) (l r : Sw) (x y i p : ℤ) : Steps Bool := do
  let u ← winT C X tie i p l x ((x + y) / 2)
  let v ← winT C X tie i p r ((x + y) / 2 + 1) y
  let u' ← scoreT f a i p u
  let v' ← scoreT f a i p v
  return decide (u' < v' ∨ tie = true ∧ u' = v')

/-- **A marked pivot `p`.**  "Find the first name `i₀` choosing right there … `F(i) ≥ p + 1` for `i < i₀`, `F(i) ≤ p` for `i ≥ i₀`. Each clamp … needs at most one constant overwrite on each side found by bisection." -/
def clampT (C₀ : Cold) (X : Slab) (t : ℤ → ℤ → Steps Bool) (F : Vec) (p : ℤ) : Steps Vec := do
  let i₀ ← first X.i₀ X.i₁ fun i => t i p
  let e ← first X.i₀ X.i₁ fun i => do
    let v ← F.get C₀ i
    return decide (v ≤ p)
  let F' ← F.set C₀ e (i₀ - 1) (p + 1)
  F'.set C₀ i₀ (e - 1) p

/-- **A marked name `i`**: "find the final `F(i)` by bisection"; "overwrite the marked rows … without further order tests". -/
def rowT (C₀ : Cold) (X : Slab) (t : ℤ → ℤ → Steps Bool) (F : Vec) (i : ℤ) : Steps Vec := do
  let v ← first X.p₀ X.p₁ fun p => t i p
  F.set C₀ i i v

/-- A change of one line (a name, or a pivot): `(line, s, t, c)` adds `c` at the sites `s … t`. -/
abbrev Shift := ℤ × Piece

/-- "The ancestors straddling a boundary": `s` or `t` cuts the node `x … y`. -/
def cuts (x y : ℤ) (u : Shift) : Bool := decide ((x < u.2.1 ∧ u.2.1 ≤ y) ∨ (x ≤ u.2.2.1 ∧ u.2.2.1 < y))

def clampsT (C₀ : Cold) (X : Slab) (t : ℤ → ℤ → Steps Bool) : Vec → List Shift → Steps Vec
  | F, [] => do tick; return F
  | F, u :: V => do
    tick
    let F' ← clampT C₀ X t F u.1
    clampsT C₀ X t F' V

def rowsOverT (C₀ : Cold) (X : Slab) (t : ℤ → ℤ → Steps Bool) : Vec → List Shift → Steps Vec
  | F, [] => do tick; return F
  | F, u :: U => do
    tick
    let F' ← rowT C₀ X t F u.1
    rowsOverT C₀ X t F' U

/-- The four parts of a node; a node without changes gets its initial thresholds, which nobody computes. -/
def openT (X : Slab) : Sw → Steps (Vec × Vec × Sw × Sw)
  | .nil => do
    let a ← Vec.start X.i₀ X.i₁
    let b ← Vec.start X.i₀ X.i₁
    return (a, b, .nil, .nil)
  | .node lo hi l r => return (lo, hi, l, r)

/-- **The repair**: `f`, `a` are the entries at the new date, `U` the changes of names, `V` those of pivots.  The old tree stays. -/
def repairT (C : Pick) (X : Slab) (f a : Entry) : ℕ → ℤ → ℤ → Sw → List Shift → List Shift → Steps Sw
  | 0, _, _, T, _, _ => do tick; return T
  | d + 1, x, y, T, U, V => do
    tick
    let U' ← filterL (cuts x y) U
    let V' ← filterL (cuts x y) V
    if U'.isEmpty && V'.isEmpty then return T
    else
      let n ← openT X T
      let l ← repairT C X f a d x ((x + y) / 2) n.2.2.1 U' V'
      let r ← repairT C X f a d ((x + y) / 2 + 1) y n.2.2.2 U' V'
      let lo ← clampsT (coldTh C X false x y) X (rightT C X f a false l r x y) n.1 V'
      let lo ← rowsOverT (coldTh C X false x y) X (rightT C X f a false l r x y) lo U'
      let hi ← clampsT (coldTh C X true x y) X (rightT C X f a true l r x y) n.2.1 V'
      let hi ← rowsOverT (coldTh C X true x y) X (rightT C X f a true l r x y) hi U'
      return .node lo hi l r

/-- **A joint change of both matrices.** -/
def jointSetT (C : Pick) (X : Slab) (f a : Entry) (J : Sw) (U V : List Shift) : Steps Sw := repairT C X f a X.d X.x₀ X.x₁ J U V

/-! ### One name with private changes -/

/-- The name `i` alone, on the sites `s … t` and the pivots `q … q'`. -/
def Slab.line (X : Slab) (i s t q q' : ℤ) : Slab := ⟨i, i, s, t, q, q', X.d⟩

/-- The joint solver as the initial oracle of a private tree. -/
def jointPick (C : Pick) (X : Slab) (f a : Entry) (J : Sw) : Pick := fun i p s t => do
  let r ← jointAskT C X f a J i p s t
  return r.2

/-- "Use R3 with the implicit switch tree from R2 on the old restricted oracle": the versions of one name with private unit shifts; `Vec` has the shifts, `Sw` the switches. -/
def lineSolver (C : Pick) (X : Slab) (f a : Entry) (J : Sw) (i s t q q' : ℤ) : Solver (Vec × Sw) where
  ask W p := jointAskT (jointPick C X f a J) (X.line i s t q q') (fun _ x => do let u ← f i x; let v ← W.1.get zeroCold x; return u + v) a W.2 i p s t
  shift W up v v' := do
    let w ← W.1.add zeroCold v v' (if up then 1 else -1)
    let J' ← jointSetT (jointPick C X f a J) (X.line i s t q q') (fun _ x => do let u ← f i x; let v ← w.get zeroCold x; return u + v) a W.2 [(i, v, v', if up then 1 else -1)] []
    return (w, J')

/-- The version without private changes. -/
def lineStart (s t : ℤ) : Steps (Vec × Sw) := do
  let w ← Vec.start s t
  return (w, .nil)

end RangeLIS.Curve
