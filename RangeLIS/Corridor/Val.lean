module

public import RangeLIS.Corridor.ValAnswer
public import RangeLIS.Corridor.ValAssembly
public import RangeLIS.Corridor.ValBisect
public import RangeLIS.Corridor.ValCerts
public import RangeLIS.Corridor.ValConv
public import RangeLIS.Corridor.ValJob
public import RangeLIS.Corridor.ValLeaf
public import RangeLIS.Corridor.ValScreen
public import RangeLIS.Corridor.ValSweep
public import RangeLIS.Corridor.ValTreeAsk

/-!
# Deterministic range-LIS by corridors: every answer is exact

The files `Val*.lean` (`AlgSpec.lean`) put together, without hypotheses. No steps here; those are in `Good.lean`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

/-- The procedures of every height keep their contract. -/
theorem opsStmt : OpsStmt :=
  have hV := convStmt runsAlgStmt jobStmt
  have hA := agreeStmt factsStmt
  opsStmt_of (leafStmt factsStmt runsAlgStmt jobStmt) (bisectStmt factsStmt) (sweepStmt factsStmt kidsStmt jobStmt)
    (nodeCertsStmt factsStmt kidsStmt) (screenStmt factsStmt canonOptStmt hA)
    (answerStmt factsStmt canonOptStmt runsAlgStmt jobStmt hV hA)

/-- **Every query of the corridor structure is exact**: for every array, every list of changed cells and all `l`, `r`. -/
theorem corridor_exact (a : Arr) (ch : List (ℕ × Option ℤ)) (h : (ch.map Prod.fst).Nodup) (h' : ∀ c ∈ ch, c.1 < a.length) (l r : ℕ) :
    (corridor.ask (corridor.build a).val ch l r).val = rangeLis (opsApply a ch) l r :=
  corridor_exact_of opsStmt (askStmt (sweepStmt factsStmt kidsStmt jobStmt)) a ch h h' l r

end RangeLIS.Corridor.Alg
