import RangeLIS.Curve.WERoot
import RangeLIS.Curve.USLentIs

/-!
# Paper, §13 and §14: the regions of the program keep the contracts of the lemmas

**Paper:** `lem:adoptions`.

`lem_adoptions`, `lem_edges`, `lem_dates`, `lem_group_points`, `lem_frozen`, `tab_desk` have contracts as hypotheses ("let … be prepared"). Here: the program `theStep b`, the one of the theorem `curve`, keeps them, without a hypothesis.

| contract | kept by | theorem |
|---|---|---|
| `Adopted.Good`, `Standing` (lem:adoptions, lem:edges) | every high cell (`HighTerm`) of a large or small region | `keep_standing`, `regions_keep` |
| `Services.Good` (lem:dates) | every group whose terms are kept so (`Scene`) | `keep_services` |
| the tests of lem:dates for a group | the group program | `regions_keep`, `Parts.test` |
| `Kit.Ready` (lem:group-points, lem:frozen, tab:desk) | the desk of a group; the conclusion is `DeskGoal` | `regions_keep`, `Parts.desk` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.MText

open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Comp
open RangeLIS.PaperText.Below (bits)

/-- **The regions keep their contracts**: the high cells of large regions (`HighOk`), their low cells (`LowOk`), small triangles (`SmallOk`), each for every history and every date, and all parts of the step (`Parts`: the tests of a group, its desk, …) for the program `theStep b`. -/
theorem regions_keep (b : ℕ) : HighOk b (theTools b).high ∧ LowOk b (theTools b).low ∧ SmallOk b (theTools b).small ∧ Ind.Parts b (theStep b) (sense (theTools b) b) :=
  ⟨Tall.highOk b, Low.lowOk b, smallOk b, the_parts Quest.lent_layer_is⟩

variable {N : Ind.Num} {K : ℕ} {W : Truth} {I : Ind.Place} {M : Meaning} {Y : Ind.Depth} {T : TermKit} {D : ℕ} {g : Gen} {C : Term}

/-- The contract of `lem_edges`, and of `lem_adoptions` for both legs of every layer, for a high cell of `HighOk` or `SmallOk`: with the price `P = M.PC C + 1` for the screens inside a period, and `φ = K`. -/
theorem keep_standing (h : HighTerm N K W I M Y T D g C) : ∃ H,
    Standing C.dom (T.stand C) (I.score W) (Y.A C) (Y.C C) (Y.ht C) (I.seen W C.dom) (Y.at_ C) (I.date W g.birth) (I.until_ W M.G g D) W.n K K (M.PC C + 1) H (bits W.n ^ 3) Y.steep ∧
    ∀ l ∈ T.stand C, l.A.Good (full C.dom.r₁ C.dom.r₂ l.p₀ l.p₁) (Y.A C l) (I.seen W C.dom) (Y.at_ C l) (I.until_ W M.G g D) K K (M.PC C + 1) H ∧
      l.C.Good (full l.p₀ l.p₁ C.dom.c₁ C.dom.c₂) (Y.C C l) (I.seen W C.dom) (Y.at_ C l) (I.until_ W M.G g D) K K (M.PC C + 1) H := by
  obtain ⟨H, st⟩ := h.stand
  exact ⟨H, st, fun l hl => (st.legs l hl).2⟩

/-- The contract `Services.Good` of `lem_dates`, for a group whose log is right and whose terms are `HighTerm` or `FlatTerm` at every date (`Scene`). -/
theorem keep_services : ∃ P : DynLIS.CubeOuter.Price, ∀ {B : ℕ} {N : Ind.Num} {K : ℕ} {W : Truth} {I : Ind.Place} {M : Meaning} {Y : Ind.Depth} {L : LogKit} {T : TermKit} {D now w n : ℕ},
    Scene B N K W I M Y L T D now w → W.n ≤ n → (kitServices L T).Good (M.G.stop (I.loc W D)) n (sideK P W.n n K) (sideF K) M.PC :=
  ⟨acrossGood.1, fun h hn => kit_services acrossGood.2 h hn⟩

end RangeLIS.Curve.MText
