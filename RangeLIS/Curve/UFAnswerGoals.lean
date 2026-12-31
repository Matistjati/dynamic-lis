import RangeLIS.Curve.UFAnswerFlat
import RangeLIS.Curve.UFAnswerRead
import RangeLIS.Curve.UFAnswerView
import RangeLIS.Curve.USReady
import RangeLIS.Curve.OTwo

/-!
# One term at a question: the statements of the four cases

**Paper:** `lem:regions`.

`Asked`: a question at the date `t` of the period `π` to the state after `k` commands, with all that is known then.  `Room`: the allowance `κ`; `ansP` is one price above all programs that a question to a single term uses.

| | own version | version of the opening at `π` |
|---|---|---|
| a layer of a high cell | `OwnLayerIs` | `LentLayerIs` |
| another term | `OwnFlatIs` | `LentFlatIs` |

Own: under real names, or if the generation is born after `π`.  Lent: under artificial names, if it is born until `π`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.BelowHalf.Store (Vec tableGood)
open RangeLIS.Curve.Little (Log)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (compose sense composeMake meaning)
open DynLIS.CubeOuter (Price)
open DynLIS.CubeBlock.K3 (Cheap)

/-! ### Prices -/

noncomputable def ownSideP : {P // OwnSideGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun n κ => jointGood.1.unit n κ + RangeLIS.Curve.lineGood.1.unit n κ := by cheap
  exact ⟨P, ownSide_of jointGood.2 RangeLIS.Curve.lineGood.2 hP⟩

noncomputable def ownLayerP : {P // OwnLayerTGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun n κ => ownSideP.1.unit n κ + BelowHalf.Dual.liveGood.1.unit n κ + tableGood.1.unit n 0 + κ := by cheap
  obtain ⟨Q, hQ⟩ : Cheap fun n κ => ownSideP.1.unit n κ + BelowHalf.Dual.liveGood.1.unit n κ + BelowHalf.Dual.liveGood.1.unit n 0 + P.unit n κ + κ := by cheap
  exact ⟨Q, ownLayerT_of ownSideP.2 BelowHalf.Dual.liveGood.2 (ownLayer_of ownSideP.2 BelowHalf.Dual.liveGood.2 tableGood.2 hP) hQ⟩

noncomputable def lentSideP : {P // LentSideGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun n κ => Low.oneReads.1.unit n κ + 2 * κ + RangeLIS.Curve.lineGood.1.unit n (Low.oneReads.1.unit n κ + 2 * κ) := by cheap
  exact ⟨P, lentSide_of Low.oneReads.2 RangeLIS.Curve.lineGood.2 hP⟩

noncomputable def lentLayerP : {P // LentLayerGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun n κ => lentSideP.1.unit n κ + Low.twoReads.1.unit n κ + 2 * κ := by cheap
  exact ⟨P, lentLayer_of lentSideP.2 Low.twoReads.2 hP⟩

/-- One price above all. -/
noncomputable def ansP : Cheap fun n κ => ownLayerP.1.unit n κ + lentSideP.1.unit n κ + lentLayerP.1.unit n κ + flatSidePrf.1.unit n κ + acrossGood.1.unit n κ + κ := by cheap

/-- The price of a birth: the price in `labOf`. -/
noncomputable def birthP : Cheap fun n κ => clipBirthGood.1.unit n κ + flatPickPrf.1.unit n κ := by cheap

/-- The price of a read through the restricted oracles (`labOf … .κ'`). -/
noncomputable def readK (n K κ₀ : ℕ) : ℕ := K + 4 * κ₀ + birthP.1.unit n (K + 4 * κ₀)

/-- **The allowance** `κ` of a question to one term; `B`: the exponent of the file. -/
def Room (B n K κ₀ κ : ℕ) : Prop := ansP.1.unit n (readK n K κ₀) + 2 * Log.price.1.unit (2 * n ^ B + 2) 0 + 2 * K + 4 ≤ κ

/-! ### The question -/

variable {T₀ : Tools} {B : ℕ} {N : Ind.Num} {A A' : Maker}

/-- **A question at the date `t` of the period `π`** to the state after `k` commands at the present date `D`. -/
structure Asked (Z : Spec A) (Z' : Spec A') (W : Ind.Truth) (r : Script (composeMake (withNames T₀ B) B N A A')) (κ₀ K k D π t : ℕ) : Prop where
  body : Body (sense (withNames T₀ B) B) N K Z Z' W r
  capture : CaptureGoal (sense (withNames T₀ B) B) N K Z Z' W r
  right : r.Right ((sense (withNames T₀ B) B).of N Z Z') W N.S κ₀
  truth : W.Ok B
  calls : Calls W r
  upto : r.Upto k D
  start : π ∈ r.starts k
  dates : r.I.D₀ ≤ π ∧ π ≤ t ∧ t ≤ D
  key : keyOf π t ≤ keyAt r k D ∧ perOf (r.starts k) (keyOf π t) = π
  searched : Searched Z Z' W r κ₀ K birthP.1 k D k D

section
variable (Z : Spec A) (Z' : Spec A') (W : Ind.Truth) (r : Script (composeMake (withNames T₀ B) B N A A')) (κ₀ K k π t κ κ' : ℕ)

/-- The meaning, the heights and the programs of the terms after `k` commands. -/
noncomputable abbrev mg : Meaning := (sense (withNames T₀ B) B).m N Z Z' W r
noncomputable abbrev dp : Ind.Depth := (sense (withNames T₀ B) B).depth N Z Z' W r k
abbrev kt : TermKit := Script.kit (Φ := compose (withNames T₀ B) B) r W k

/-- The allowance of a term. -/
noncomputable abbrev wt (C : Term) : ℕ := wtOf (κ * (K + 3)) W r.I (mg Z Z' W r) π t C

/-- The searches that the state has. -/
abbrev bk : Bank := bankOf (Comp.GroupSt.searches (r.play W.seed k)) (Comp.GroupSt.opened (r.play W.seed k))

/-- **An own version of a layer.** -/
def OwnLayerIs : Prop := ∀ g ∈ (mg Z Z' W r).G.V (r.I.loc W t), (r.φ.real = true ∨ π < r.I.date W g.birth) → ∀ C ∈ g.terms, (kt W r k).high C = true → ∀ (γ : ℕ) (l : StandLayer), ((kt W r k).stand C)[γ]? = some l →
  let R := layerT (kt W r k) (bk W r k) (r.Q k) (kt W r k).steep π t none g C γ l
  LayOk (dp Z Z' W r k) (kt W r k) C γ l r.φ.Name (r.φ.steep (dp Z Z' W r k) π) (dp Z Z' W r k).steep t κ' (wt Z Z' W r K π t κ C) W.es.length R.val ∧ R.cost ≤ κ

/-- **A layer in the version of the opening** at `π`. -/
def LentLayerIs : Prop := ∀ m < k, ∀ E V, r.cs[m]? = some (π, .open_ E V) → ∀ g ∈ (mg Z Z' W r).G.V (r.I.loc W t), r.I.date W g.birth ≤ π → ∀ C ∈ g.terms, (kt W r k).high C = true → ∀ (γ : ℕ) (l : StandLayer), ((kt W r k).stand C)[γ]? = some l → ∀ Bk : Bank,
  let R := layerT (kt W r k) Bk (r.Q k) (kt W r k).steep π t (some ⟨slotT E, seatT E, V⟩) g C γ l
  LayOk (dp Z Z' W r k) (kt W r k) C γ l r.φ.Name (r.φ.steep (dp Z Z' W r k) π) (dp Z Z' W r k).steep t κ' (wt Z Z' W r K π t κ C) W.es.length R.val ∧ R.cost ≤ κ

/-- A flat term is right. -/
def LowIs (C : Term) (R : Steps (One.LowS (Vec × Sw))) : Prop := (R.val.name = C.name ∧ R.val.box = C.dom ∧
  ∃ M₀, R.val.side.Good (One.half C.dom) r.φ.Name (r.φ.steep (dp Z Z' W r k) π) M₀ (r.I.score W t) κ' (wt Z Z' W r K π t κ C) W.es.length) ∧ R.cost ≤ κ

/-- **An own version of another term.** -/
def OwnFlatIs : Prop := ∀ g ∈ (mg Z Z' W r).G.V (r.I.loc W t), (r.φ.real = true ∨ π < r.I.date W g.birth) → ∀ C ∈ g.terms, (kt W r k).high C = false →
  LowIs Z Z' W r K k π t κ κ' C (flatT (kt W r k) (bk W r k) (r.Q k) (kt W r k).steep π t none g C)

/-- **Another term in the version of the opening** at `π`. -/
def LentFlatIs : Prop := ∀ m < k, ∀ E V, r.cs[m]? = some (π, .open_ E V) → ∀ g ∈ (mg Z Z' W r).G.V (r.I.loc W t), r.I.date W g.birth ≤ π → ∀ C ∈ g.terms, (kt W r k).high C = false → ∀ Bk : Bank,
  LowIs Z Z' W r K k π t κ κ' C (flatT (kt W r k) Bk (r.Q k) (kt W r k).steep π t (some ⟨slotT E, seatT E, V⟩) g C)

end

end RangeLIS.Curve.Quest
