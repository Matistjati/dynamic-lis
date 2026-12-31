import RangeLIS.Curve.ACutOk
import RangeLIS.Curve.ALogOk
import RangeLIS.Curve.QHCall
import RangeLIS.Curve.UFAnswerMain
import RangeLIS.Curve.WELentFlat
import RangeLIS.Curve.DoorSmallOk
import RangeLIS.Curve.HonestKeeps
import RangeLIS.Curve.ETopCells
import RangeLIS.Curve.KAboveMain
import RangeLIS.Curve.PCellHighMain
import RangeLIS.Curve.OLowOk

/-!
# The theorem of the paper from what is still owed

**Paper:** `thm:levels`.  `curve_of` belongs to a statement of the longer text (`thm:main`) and `cor:third`.

`theTools B`: **the explicit list of the programs**, for the exponent `B` of the sample: logs and cuts, small triangles with the programs of paper 2, high cells, low cells, searches (they depend on `B`), doors.
`theStep b = compose (theTools b) b`.  The tools depend on `b`, which `ThmCurve` allows: its `Φ` is any function of `b`.
**`curve_of`**: `LentLayers (theTools b) b` for every `b` gives the four statements of the paper; `WECurve.lean` proves it.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open RangeLIS.Curve.Little (smallTool siteAt)
open RangeLIS.PaperText.Below (innerT)

/-- **All programs of the step.** -/
def theTools (B : ℕ) : Tools where
  log := Logs.logTool
  small := smallTool innerT
  cut := Logs.cutT
  high := Tall.highTool
  low := Low.lowTool
  name := Quest.names B
  door := doorTool

/-- The small tool answers E2 with `nearT`. -/
def theNears (B : ℕ) : Nears (theTools B).small innerT where
  site := siteAt
  kept x := ⟨x.q, x.c, x.E⟩
  near _ _ _ _ _ _ := rfl
  stand _ := List.length_mapIdx

/-- **The step of the induction**, for the exponent `b` of the sample. -/
def theStep (b : ℕ) : Step := compose (theTools b) b

/-- A layer of a high cell answers by the version of the opening (O3): the last open statement about the searches. -/
def LentLayers (T₀ : Tools) (B : ℕ) : Prop := ∀ {N : Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Truth} {r : Script (composeMake (Quest.withNames T₀ B) B N A A')} {κ₀ K k D π t κ κ' : ℕ},
  Quest.Asked Z Z' W r κ₀ K k D π t → Quest.Room B W.n K κ₀ κ → κ ≤ κ' → Quest.LentLayerIs Z Z' W r K k π t κ κ'

/-- `SmallOk` for the small tool with the programs of paper 2. -/
theorem smallOk (b : ℕ) : SmallOk b (theTools b).small := by
  obtain ⟨V, PL, PS, hK⟩ := Little.quick_text
  exact Little.small_ok hK b

theorem owed {b : ℕ} (h : LentLayers (theTools b) b) : Owed b (theTools b) (theNears b) where
  logOk := Logs.log_ok b
  cutOk := Logs.cut_ok b
  smallOk := smallOk b
  highOk := Tall.highOk b
  lowOk := Low.lowOk b
  answers := Quest.answers_of (T₀ := theTools b) (calls_from (log_part (Logs.log_ok b) (Logs.cut_ok b) (smallOk b))) h Quest.lent_flat_is
  calls := Quest.calls_part (theTools b) b (Logs.log_ok b) (Logs.cut_ok b) (smallOk b)
  keeps := Little.inner_keeps _ (fun _ => rfl) fun _ => rfl
  told := Little.tri_told b (theNears b) fun _ => rfl

/-- **The step has its parts**, from what is open. -/
theorem the_parts {b : ℕ} (h : LentLayers (theTools b) b) : Parts b (theStep b) (sense (theTools b) b) := by
  obtain ⟨V, PL, PS, hQ⟩ := Little.quick_text
  exact parts_of hQ rfl (owed h)

/-- **The four theorems of the paper about the whole curve**, for one step `Φ` of the induction:
* `CurveText`: for `0 < a ≤ 1` the first `m` assignments in `n^(1+ε) + m n^a` together and each query in `n^(max(1-2a, (1-a)/2)+ε)`;
* `CurveThird`: the case `a = 1/3`;
* `CurveCells`: the same as `CurveText` for arrays with empty cells;
* `AboveText`: above one third only powers of the logarithm are lost. -/
structure Curve (Φ : ℕ → Step) : Prop where
  text : Top.CurveText Φ
  third : Top.CurveThird Φ
  cells : Top.CurveCells Φ
  above : Above.AboveText Φ

/-- All four, from `LentLayers`. -/
theorem curve_of (h : ∀ b, LentLayers (theTools b) b) : Curve theStep :=
  have parts : ∀ b, 0 ≤ b → Parts b (theStep b) (sense (theTools b) b) := fun b _ => the_parts (h b)
  have top := Top.thm_curve theStep (fun b => sense (theTools b) b) 0 parts
  ⟨top.1, top.2.1, top.2.2, Above.above_text_of theStep (fun b => sense (theTools b) b) 0 parts⟩

end RangeLIS.Curve.Ind.Comp
