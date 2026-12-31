/-! **The programs of the theorem `curve`** (WECurve.lean).  `Filled.text`: the numbers are inputs; that it is the program of the four statements is proved by `rfl` below, and small `n` have `scratch`.  Its complaints must be the known ones. -/
namespace Charges
open Lean Meta Elab Command
elab "#complaints " x:ident : command => liftTermElabM do
  let (r, seen) ← checkAll [x.getId]
  let bad := r.bad.filter fun b => (b.splitOn "WRAPS").length == 1 && (b.splitOn "CARRIES").length == 1
  logInfo s!"FILLED {x.getId}: {seen.toList.length} definitions read\n{"\n".intercalate (bad.qsort (· < ·)).toList}"
end Charges
namespace Filled
open RangeLIS RangeLIS.Curve RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Comp RangeLIS.Curve.Top RangeLIS.PaperText.Below RangeLIS.PaperText.XGap
def text (b : ℕ) (p : Par) (st : Stage) (cap : Caps) : RangeLIS.BelowHalf.Service (List Bool) := curveService (rootMaker (theStep b) p noMaker st) b cap
def cells (b : ℕ) (p : Par) (st : Stage) (cap : Caps) (z : ℤ) := RangeLIS.PaperText.XGap.botV (RangeLIS.PaperText.XGap.ofService (text b p st cap)) z
-- the theorem, without a hypothesis, is about these programs
example : CurveText theStep ∧ CurveThird theStep ∧ CurveCells theStep ∧ Above.AboveText theStep := ⟨curve_text, curve_third, curve_cells, curve_above⟩
example (P : Rates.Plan) (b c k : ℕ) (C a ε : ℝ) (n₀ n : ℕ) : (wholeText theStep P b c k C a ε n₀ n).S = if n < n₀ then scratch else text b (P.par n) (P.stage n b) (capsOf P c k C a ε n) := by
  unfold wholeText; split <;> rfl
example (N : Above.Nums) (n S : ℕ) : Above.aboveText theStep N n S = if n < N.n₀ then scratch else if S ^ 2 ≤ n then
    text N.b (Above.abovePar N.e n S) (Stage.right (Above.abovePar N.e n S) (Above.aboveJs n S) N.b) (Above.aboveCaps N.C N.k n S) else Trade.tradeText N.K N.x N.a N.a S := by
  unfold Above.aboveText; split <;> [rfl; (split <;> rfl)]
-- cor:lists and cor:growth (AGrowCurve.lean): the programs for lists around any family of these
def lists (b : ℕ) (p : ℕ → Par) (st : ℕ → Stage) (cap : ℕ → Caps) (n : ℕ) (z : ℤ) := listOf (fun N => text b (p N) (st N) (cap N)) n z
def grows (b : ℕ) (p : ℕ → Par) (st : ℕ → Stage) (cap : ℕ → Caps) (c n : ℕ) (z : ℤ) := growOf (fun N => text b (p N) (st N) (cap N)) c n z
example : CurveLists theStep ∧ ThirdLists theStep ∧ Above.AboveLists theStep ∧ CurveGrow theStep := ⟨curve_lists, third_lists, above_lists, curve_grow⟩
end Filled
#complaints Filled.text
#complaints Filled.cells
#complaints Filled.lists
#complaints Filled.grows
#complaints RangeLIS.Curve.Top.scratch
#complaints RangeLIS.PaperText.Below.Trade.tradeText
