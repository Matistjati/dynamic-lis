import RangeLIS.Curve.RJointDefs
import RangeLIS.Curve.RStatements

/-!
# R2, the restricted solver of many inputs: the statements

**Paper:** `lem:joint`.

| text | here |
|---|---|
| "Suppose in total `u` interval changes to the site weights of individual inputs and `v` interval changes in `x` to individual columns are given. Domains stay fixed. Only the two settled weight families have to be ordered. Direct reads of both endpoints are supplied. Then repair costs `≲ 1 + u + v`" | `JointGood`, last line |
| "Queries in the real domain use canonical nodes as before", "both tie rules" | `JointGood`, `asks` |
| "The initial oracle of every untouched entry is always the **cold** oracle, even after many repairs" | `Joint.Is … J f A` speaks of the initial `f₀`, `A₀` only; the price does not depend on the number of repairs before |
| R3 "with the implicit switch tree from R2 on the old restricted oracle" (R5; H3, step 1) | `LineGood`: a `Solver` as R3 asks for |

**Differences.**  (1) A change adds any integer constant on an interval, not only a unit.  (2) `Path` or masks are not needed here.  (3) The changed lines have to exist; their intervals may stick out of the sites.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top)
open RangeLIS.BelowHalf.Store (Cold Vec)
open DynLIS.CubeOuter (Price lg)

/-- Names × sites. -/
def Slab.left (X : Slab) : Shape := full X.i₀ X.i₁ X.x₀ X.x₁

/-- Sites × pivots. -/
def Slab.right (X : Slab) : Shape := full X.x₀ X.x₁ X.p₀ X.p₁

structure Slab.Good (X : Slab) (n : ℕ) : Prop where
  names : X.i₀ ≤ X.i₁ ∧ X.i₁ - X.i₀ ≤ n
  sites : X.x₀ ≤ X.x₁ ∧ X.x₁ - X.x₀ ≤ n ∧ X.x₁ - X.x₀ < 2 ^ X.d
  pivots : X.p₀ ≤ X.p₁ ∧ X.p₁ - X.p₀ ≤ n
  depth : X.d ≤ lg n + 1

/-- The places of the maximum of `g` on `s … t`. -/
def Winners (s t : ℤ) (g : ℤ → ℤ) : Set ℤ := {x | (s ≤ x ∧ x ≤ t) ∧ ∀ y, s ≤ y → y ≤ t → g y ≤ g x}

/-- The question `(i, p)` on the sites `s … t` can be asked. -/
def Slab.Asks (X : Slab) (i p s t : ℤ) : Prop := (X.i₀ ≤ i ∧ i ≤ X.i₁) ∧ (X.p₀ ≤ p ∧ p ≤ X.p₁) ∧ X.x₀ ≤ s ∧ s ≤ t ∧ t ≤ X.x₁

/-- **A restricted oracle** for the scores `f_i(x) + A(x, p)`. -/
def Pick.Good (C : Pick) (X : Slab) (f A : Mat) (κ : ℕ) : Prop := ∀ i p s t, X.Asks i p s t →
  IsLeast (Winners s t fun x => f i x + A x p) (C i p s t).val.1 ∧ IsGreatest (Winners s t fun x => f i x + A x p) (C i p s t).val.2 ∧ (C i p s t).cost ≤ κ

/-- `r` reads the matrix `M`. -/
def Entry.Reads (r : Entry) (S : Shape) (M : Mat) (κ : ℕ) : Prop := ∀ z x, S.Feas z x → (r z x).val = M z x ∧ (r z x).cost ≤ κ

/-- `v` is the threshold of the name `i` at the node `x … y`: the right half wins exactly at the pivots from `v` on. -/
def IsTh (X : Slab) (f A : Mat) (tie : Bool) (x y i v : ℤ) : Prop := (X.p₀ ≤ v ∧ v ≤ X.p₁ + 1) ∧ ∀ p, X.p₀ ≤ p → p ≤ X.p₁ →
  (v ≤ p ↔ ∃ w, ((x + y) / 2 < w ∧ w ≤ y) ∧ ∀ u, x ≤ u → u ≤ (x + y) / 2 → f i u + A u p < f i w + A w p ∨ tie = true ∧ f i u + A u p = f i w + A w p)

/-- **The tree is right for `f`, `A`** at the node `x … y`; `C` is the oracle for the initial `f₀`, `A₀`.  Without a node nothing changed inside: all differences of two sites are the initial ones. -/
def Sw.Is (C : Pick) (X : Slab) (f₀ A₀ f A : Mat) : Sw → ℤ → ℤ → Prop
  | .nil, x, y => ∀ u v, x ≤ u → u ≤ y → x ≤ v → v ≤ y →
      (∀ i, X.i₀ ≤ i → i ≤ X.i₁ → f i u - f i v = f₀ i u - f₀ i v) ∧ ∀ p, X.p₀ ≤ p → p ≤ X.p₁ → A u p - A v p = A₀ u p - A₀ v p
  | .node lo hi l r, x, y => x < y ∧ l.Is C X f₀ A₀ f A x ((x + y) / 2) ∧ r.Is C X f₀ A₀ f A ((x + y) / 2 + 1) y ∧
      (∃ F, Vec.Is False (fun i => ((coldTh C X false x y).1 i).val) X.i₀ X.i₁ lo F ∧ ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → IsTh X f A false x y i (F i)) ∧
      ∃ F, Vec.Is False (fun i => ((coldTh C X true x y).1 i).val) X.i₀ X.i₁ hi F ∧ ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → IsTh X f A true x y i (F i)

/-- The sum of the changes of the line `i` at the site `x`. -/
def nameLine (U : List Shift) (i x : ℤ) : ℤ := (U.map fun u => if u.1 = i ∧ u.2.1 ≤ x ∧ x ≤ u.2.2.1 then u.2.2.2 else 0).sum

/-- **R2, two changing families with one restricted solver.** -/
def JointGood (P : Price) : Prop := ∀ (n κ : ℕ) (X : Slab) (C : Pick) (f₀ A₀ : Mat), X.Good n → C.Good X f₀ A₀ κ → Rising X.left f₀ → Rising X.right A₀ →
  Sw.Is C X f₀ A₀ f₀ A₀ .nil X.x₀ X.x₁ ∧
  ∀ (J : Sw) (f A : Mat) (rf ra : Entry), J.Is C X f₀ A₀ f A X.x₀ X.x₁ → Rising X.left f → Rising X.right A → rf.Reads X.left f κ → ra.Reads X.right A κ →
    (∀ i p s t, X.Asks i p s t → let r := jointAskT C X rf ra J i p s t
      IsLeast (Winners s t fun x => f i x + A x p) r.val.2.1 ∧ IsGreatest (Winners s t fun x => f i x + A x p) r.val.2.2 ∧ r.val.1 = f i r.val.2.1 + A r.val.2.1 p ∧ r.cost ≤ P.unit n κ) ∧
    ∀ (f' A' : Mat) (rf' ra' : Entry) (U V : List Shift), (∀ u ∈ U, X.i₀ ≤ u.1 ∧ u.1 ≤ X.i₁) → (∀ v ∈ V, X.p₀ ≤ v.1 ∧ v.1 ≤ X.p₁) → Rising X.left f' → Rising X.right A' → rf'.Reads X.left f' κ → ra'.Reads X.right A' κ →
      (∀ i x, X.left.Feas i x → f' i x = f i x + nameLine U i x) → (∀ x p, X.right.Feas x p → A' x p = A x p + nameLine V p x) → let r := jointSetT C X rf' ra' J U V
      r.val.Is C X f₀ A₀ f' A' X.x₀ X.x₁ ∧ r.cost ≤ P.unit n κ * (U.length + V.length + 1)

/-- **One name with private changes is a solver for R3**, on any part of the sites and of the pivots.  `I W b`: the version `W` belongs to the weights `b`; the first version belongs to `f_i`.  "The increasing-differences condition is vacuous in that case." -/
def LineGood (P : Price) : Prop := ∀ (n κ : ℕ) (X : Slab) (C : Pick) (f₀ A₀ f A : Mat) (rf ra : Entry) (J : Sw), X.Good n → C.Good X f₀ A₀ κ → Rising X.left f₀ → Rising X.right A₀ →
  J.Is C X f₀ A₀ f A X.x₀ X.x₁ → Rising X.left f → Rising X.right A → rf.Reads X.left f κ → ra.Reads X.right A κ →
  ∀ i s t q q', X.Asks i q s t → X.p₀ ≤ q → q ≤ q' → q' ≤ X.p₁ →
    ∃ I : Vec × Sw → (ℤ → ℤ) → Prop, (lineSolver C X rf ra J i s t q q').Good (full s t q q') A (P.unit n κ) I ∧ I (lineStart s t).val (f i) ∧ (lineStart s t).cost ≤ P.unit n κ

end RangeLIS.Curve
