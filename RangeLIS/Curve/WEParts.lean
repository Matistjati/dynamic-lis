import RangeLIS.Curve.WECapt
import RangeLIS.Curve.ALogsPart
import RangeLIS.Curve.HonestFrom
import RangeLIS.Curve.UFFrPart
import RangeLIS.Curve.WDFinal
import RangeLIS.Curve.KFrom
import RangeLIS.Curve.KSmall
import RangeLIS.Curve.UFNames
import RangeLIS.Curve.DoorSmall
import RangeLIS.Curve.TKitPart

/-!
# All parts of the step for the composition

**Paper:** `thm:levels`.

**`parts_of`**: `Parts B (compose T B) (sense T B)` for every list `T` of tools, from the list `Owed B T K` of the statements about the single tools.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.Curve.Little (Kit Quick)
open DynLIS.CubeOuter (Price)
open RangeLIS.PaperText.Below (Ev bits)

variable {B : ℕ} {T : Tools}

/-! ### Lives of the small generations, as the door reads them -/

theorem lives_small (h : LivesPart B T) : Lives T B := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun p st κ₀ K K' A A' Z Z' W r hB hs _ k D hu t h1 h2 g hg hS => ?_⟩
  obtain ⟨P, u, v, shut, G⟩ := (hb p st κ₀ K K' A A' Z Z' W r hB hs trivial).at_ k D hu (r.I.loc W t) (Place.loc_mono h1 h2) g hg
  obtain ⟨-, a2, a3⟩ := G.small (G.dom ▸ hS)
  refine ⟨_, v, shut, G.living, G.dom, a2, fun i C hC => ?_⟩
  obtain ⟨c, c1, c2⟩ := a3 i C hC
  exact c2.trans (by rw [c1]; rfl)

/-! ### The searches -/

/-- **R2, R5, B5, O4 for the composition**: every lent family finds its searches. -/
def AnswersPart (B : ℕ) (T : Tools) : Prop := FromFacts B (compose T B) (sense T B) (fun N K _ _ Z Z' W r => Body (sense T B) N K Z Z' W r ∧ CaptureGoal (sense T B) N K Z Z' W r) fun N K _ _ Z Z' W r => SearchGoal (sense T B) N K Z Z' W r

/-- **The prices of the calls** of the search programs in a true life. -/
def CallsPart (B : ℕ) (T : Tools) : Prop := FromFacts B (compose T B) (sense T B) (fun N K _ _ Z Z' W r => Body (sense T B) N K Z Z' W r ∧ CaptureGoal (sense T B) N K Z Z' W r) fun _ K _ _ _ _ W r => CallCosts W r K

theorem search_part (hl : LivesPart B T) (hs : AnswersPart B T) (hc : CallsPart B T) : SearchPart B (compose T B) (sense T B) := by
  obtain ⟨b₁, h1⟩ := hl
  obtain ⟨b₂, h2⟩ := hs
  obtain ⟨b₃, h3⟩ := hc
  obtain ⟨b₄, h4⟩ := name_dues_of (T := T) (B := B) (f := fun n K => (2 * bits n) ^ b₃ * K ^ b₃) ⟨b₃, fun _ _ _ => le_rfl⟩
  refine ⟨b₁ + b₂ + b₃ + b₄, fun p st κ₀ K K' A A' Z Z' W r hB hs h => ⟨?_, ?_⟩⟩
  · exact h2 p st κ₀ K K' A A' Z Z' W r (hB.less (by omega)) hs h
  · have g := hB.less (show b₃ ≤ b₁ + b₂ + b₃ + b₄ by omega)
    exact h4 _ (by omega) p st κ₀ K K' A A' Z Z' W r hB hs h.1 (h1 p st κ₀ K K' A A' Z Z' W r (hB.less (by omega)) hs trivial)
      (h3 p st κ₀ K _ A A' Z Z' W r ⟨g.par, g.deep, g.place, g.read, le_rfl⟩ hs h)

/-! ### The list -/

variable {σs σl : Type}

/-- **What is still owed** for the tools `T`; `K`: the programs of paper 2 for the small triangles, `U`: how the small tool uses them. -/
structure Owed (B : ℕ) (T : Tools) {K : Kit σs σl} (U : Nears T.small K) : Prop where
  /-- D2, T4: the logs alone; B2 -/
  logOk : LogOk B T.log
  cutOk : CutOk B T.cut
  /-- B4, B5 -/
  smallOk : SmallOk B T.small
  /-- D4 -/
  highOk : HighOk B T.high
  /-- D5 -/
  lowOk : LowOk B T.low
  /-- R2, R5, B5, O4 -/
  answers : AnswersPart B T
  calls : CallsPart B T
  /-- E2 at the small triangles -/
  keeps : Ind.Keeps T.small U
  told : TriTold B U

/-- **All parts of the step.** -/
theorem parts_of {K : Kit σs σl} {U : Nears T.small K} {V : BelowHalf.Piece.Keep σs σl} {PL PS : Price} (hQ : Quick K V PL PS) (hT : T.door = doorTool) (h : Owed B T U) : Parts B (compose T B) (sense T B) :=
  let lives := lives_part h.logOk h.cutOk h.smallOk
  { frame := frame_part (logs_part h.logOk h.cutOk h.smallOk) h.logOk h.cutOk h.smallOk h.highOk h.lowOk
    small := small_from B T lives h.smallOk
    high := high_from B T lives h.highOk
    low := low_from B T lives h.lowOk
    test := testPart B _ _ fun _ _ _ _ => rfl
    capture := capture_part B _ _ (captures_compose T B)
    search := search_part lives h.answers h.calls
    desk := desk_part B _ _ (desks_compose T B)
    door := door_part_compose T B hT U hQ h.keeps h.told (lives_small lives)
    honest := honest_of h.logOk h.cutOk h.smallOk
    work := work_part B _ _ }

end RangeLIS.Curve.Ind.Comp
