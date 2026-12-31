import RangeLIS.Curve.OTermDefs
import RangeLIS.Curve.RJointStatements
import RangeLIS.Curve.HBasic
import RangeLIS.PaperText.ASwitch

/-!
# O3, step 1: the searches of one term, the statements

**Paper:** `lem:opening`.

| text | here |
|---|---|
| "For an ordinary term use R2 on its sites with the fixed raw scores" | `PlainGood`: start, shift and offer cost `≲ 1` |
| "For each nonempty high layer use R2 on its sites with the first legs, and a second switch tree on **all** its pivots … explicitly over the pivots, `≲ 1 + r`" | `LayerGood`: start `≲ 1 + r`, shift and offer `≲ 1` |
| "All old restricted first and unrestricted second queries then cost `≲ 1`" | `OneReads`, `TwoReads`, at **every** version, with both ties |
| "At settled names a feasible site always wins against an artificial one by the steep bound" | the condition `W` in `TermOps.Good.offer`, and the fields `far` |

**What a term offers.**  `cand x j a`: the term has a physical offer from the site `x` to the terminal `j` with the score `a`.  For an ordinary term `a` is the entry; for a layer `a = A(x,p) + C(p,j)` for an eligible pivot `p`, `x ≤ h(p) ≤ j`.

**Hypotheses and who supplies them.**  `JointGood` (R2) is `jointGood`; the switch tree of paper 2 is proved (`lem_switch_*`).  The entries: "assume direct entries in every ordinary term and on both legs of every high layer" (`Reads`).  Increasing differences and the order in the site ("inclusion"): paper 2 (`leg_rising`, `slab_rising`).
`far`: the slope `L` of the extension is large against `W` and the number of points; whoever chooses the slope supplies it (H: "greater than `100` times the sum of the ranges").
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top)
open RangeLIS.BelowHalf.Store (Vec)
open DynLIS.CubeOuter (Price lg)

variable {σ : Type}

/-- **The searches of one term are right**: `I s w` says that the version `s` has the weights `w`; `r` pivots; offers are asked for weights that differ by at most `W` on the sites. -/
structure TermOps.Good (O : TermOps σ) (I : σ → (ℤ → ℤ) → Prop) (cand : ℤ → ℤ → ℤ → Prop) (κ r : ℕ) (W : ℤ) : Prop where
  box : O.x₀ ≤ O.x₁ ∧ O.x₀ ≤ O.z₀ ∧ O.z₀ ≤ O.z₁
  congr : ∀ s w w', I s w → (∀ x, O.x₀ ≤ x → x ≤ O.x₁ → w x = w' x) → I s w'
  start : I O.start.val (fun _ => 0) ∧ O.start.cost ≤ κ * (r + 1)
  bump : ∀ s w x, I s w → O.x₀ < x → x ≤ O.x₁ → I (O.bump s x).val (fun y => w y + if x ≤ y then 1 else 0) ∧ (O.bump s x).cost ≤ κ
  /-- the best physical offer -/
  offer : ∀ s w j, I s w → (∀ x y, O.x₀ ≤ x → x ≤ O.x₁ → O.x₀ ≤ y → y ≤ O.x₁ → w x - w y ≤ W) → O.z₀ ≤ j → j ≤ O.z₁ → (O.offer s j).cost ≤ κ ∧
    (∀ v, (O.offer s j).val = some v → ∃ x a, (O.x₀ ≤ x ∧ x ≤ O.x₁) ∧ cand x j a ∧ v = w x + a) ∧
      ∀ x a, O.x₀ ≤ x → x ≤ O.x₁ → cand x j a → ∃ v, (O.offer s j).val = some v ∧ w x + a ≤ v

/-! ### The first tree -/

/-- The version `s` of the tree of one name has the weights `w` for the matrix `A`. -/
structure OneIs (a : Entry) (X : Slab) (A : Mat) (s : Vec × Sw) (w : ℤ → ℤ) : Prop where
  shifts : Vec.Is False (fun _ => 0) X.x₀ X.x₁ s.1 w
  tree : s.2.Is (zeroPick a) X (fun _ _ => 0) A (fun _ => w) A X.x₀ X.x₁

/-- A matrix on sites and columns as R2 needs it for zero weights. -/
structure Drops (a : Entry) (X : Slab) (A : Mat) (κ : ℕ) : Prop where
  one : X.i₀ = 0 ∧ X.i₁ = 0
  reads : a.Reads X.right A κ
  rising : Rising X.right A
  /-- "inclusion": a later site gives less -/
  anti : ∀ x y p, X.right.Feas x p → X.right.Feas y p → x ≤ y → A y p ≤ A x p

/-- **All restricted questions to the first tree, with both ties, at every version**; and it takes unit shifts. -/
def OneReads (P : Price) : Prop := ∀ (n κ : ℕ) (a : Entry) (X : Slab) (A : Mat), X.Good n → Drops a X A κ →
  OneIs a X A (lineStart X.x₀ X.x₁).val (fun _ => 0) ∧ (lineStart X.x₀ X.x₁).cost ≤ P.unit n κ ∧
  ∀ s w, OneIs a X A s w →
    (∀ p s₀ s₁, X.Asks 0 p s₀ s₁ → let r := oneAskT a X s p s₀ s₁
      IsLeast (Winners s₀ s₁ fun x => w x + A x p) r.val.2.1 ∧ IsGreatest (Winners s₀ s₁ fun x => w x + A x p) r.val.2.2 ∧ r.val.1 = w r.val.2.1 + A r.val.2.1 p ∧ r.cost ≤ P.unit n κ) ∧
    ∀ up v v', let r := (oneSolver a X).shift s up v v'
      OneIs a X A r.val (fun x => if v ≤ x ∧ x ≤ v' then w x + BelowHalf.Dual.sign up else w x) ∧ r.cost ≤ P.unit n κ

/-! ### Ordinary terms -/

/-- The offers of an ordinary term. -/
def Plain.Cand (T : Plain) (A : Mat) (x j a : ℤ) : Prop := (T.x₀ ≤ x ∧ x ≤ T.x₁) ∧ (T.z₀ ≤ j ∧ j ≤ T.z₁) ∧ x ≤ j ∧ a = A x j

/-- What is given of an ordinary term; `A` is its matrix with the steep extension. -/
structure Plain.Fits (T : Plain) (A : Mat) (n κ : ℕ) (W : ℤ) : Prop where
  slab : T.slab.Good n
  first : T.x₀ ≤ T.z₀
  drops : Drops T.a T.slab A κ
  /-- a site behind the terminal loses against the first site -/
  far : ∀ x j, T.slab.right.Feas x j → j < x → A x j + W < A T.x₀ j

/-- **An ordinary term.** -/
def PlainGood (P : Price) : Prop := ∀ (n κ : ℕ) (T : Plain) (A : Mat) (W : ℤ), T.Fits A n κ W → T.ops.Good (fun s w => OneIs T.a T.slab A s.one w) (T.Cand A) (P.unit n κ) 0 W

/-! ### Layers -/

/-- Pivots × terminals. -/
def Layered.right (T : Layered) : Shape := full T.p₀ T.p₁ T.z₀ T.z₁

/-- The offers of a layer: an eligible pivot, `x ≤ h(p) ≤ j`. -/
def Layered.Cand (T : Layered) (A C : Mat) (h : ℤ → ℤ) (x j a : ℤ) : Prop := (T.x₀ ≤ x ∧ x ≤ T.x₁) ∧ (T.z₀ ≤ j ∧ j ≤ T.z₁) ∧ ∃ p, (T.p₀ ≤ p ∧ p ≤ T.p₁) ∧ (x ≤ h p ∧ h p ≤ j) ∧ a = A x p + C p j

/-- What is given of a layer; `A`, `C` are its legs with the steep extensions, `h` the heights of the pivots. -/
structure Layered.Fits (T : Layered) (A C : Mat) (h : ℤ → ℤ) (n κ : ℕ) (W : ℤ) : Prop where
  slab : T.slab.Good n
  ends : T.x₀ ≤ T.z₀ ∧ T.z₀ ≤ T.z₁ ∧ T.z₁ - T.z₀ ≤ n
  drops : Drops T.a T.slab A κ
  reads : T.c.Reads T.right C κ
  rising : Rising T.right C
  heights : ∀ p, T.p₀ ≤ p → p ≤ T.p₁ → (T.h p).val = h p ∧ (T.h p).cost ≤ κ
  order : ∀ p q, T.p₀ ≤ p → p ≤ q → q ≤ T.p₁ → h p ≤ h q
  /-- "On the first product every pivot admits the first site" -/
  low : ∀ p, T.p₀ ≤ p → p ≤ T.p₁ → T.x₀ ≤ h p
  far : ∀ x p, T.slab.right.Feas x p → h p < x → A x p + W < A T.x₀ p
  far' : ∀ p q j, T.right.Feas p j → T.right.Feas q j → h p ≤ j → j < h q → A T.x₀ q + W + C q j < A T.x₀ p + C p j

/-- `W(p) = max_x (w(x) + A(x, p))`. -/
def Layered.first (T : Layered) (A : Mat) (w : ℤ → ℤ) (p : ℤ) : ℤ := High.mx T.x₀ T.x₁ fun x => w x + A x p

/-- The version `t` of the second tree belongs to the weights `b` of the pivots. -/
def Layered.SecondIs (T : Layered) (C : Mat) (t : Option RangeLIS.PaperText.Switch.SwT) (b : ℤ → ℤ) : Prop := ∃ t', t = some t' ∧
  RangeLIS.PaperText.Switch.IsTree T.marks T.ends (fun _ => 0) (fun i j => C (T.p₀ + i) (T.z₀ + j)) (fun i => b (T.p₀ + i)) (lg T.ends + lg T.marks + 1) t'

/-- **The version `s` of a layer has the weights `w`**: both trees. -/
structure Layered.Is (T : Layered) (A C : Mat) (s : Ver) (w : ℤ → ℤ) : Prop where
  one : OneIs T.a T.slab A s.one w
  two : T.SecondIs C s.two (T.first A w)

/-- **A layer** with `r = marks` pivots. -/
def LayerGood (P : Price) : Prop := ∀ (n κ : ℕ) (T : Layered) (A C : Mat) (h : ℤ → ℤ) (W : ℤ), T.Fits A C h n κ W → T.ops.Good (T.Is A C) (T.Cand A C h) (P.unit n κ) T.marks W

/-- **The second product as the old optimizer of H**: unrestricted questions with both ties and unit shifts, from every settled version. -/
def TwoReads (P : Price) : Prop := ∀ (n κ : ℕ) (T : Layered) (A C : Mat) (h : ℤ → ℤ) (W : ℤ), T.Fits A C h n κ W → ∃ I : Layered.Two → (ℤ → ℤ) → Prop, T.twoSolver.Good T.right C (P.unit n κ) I ∧
  ∀ s w, T.Is A C s w → I (T.twoStart s).val (T.first A w) ∧ (T.twoStart s).cost ≤ P.unit n κ

end RangeLIS.Curve.Low
