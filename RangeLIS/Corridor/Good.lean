module

public import RangeLIS.Corridor.CostAnswer
public import RangeLIS.Corridor.CostAsk
public import RangeLIS.Corridor.CostBisect
public import RangeLIS.Corridor.CostBuild
public import RangeLIS.Corridor.CostJob
public import RangeLIS.Corridor.CostLeaf
public import RangeLIS.Corridor.CostNode
public import RangeLIS.Corridor.CostScreen
public import RangeLIS.Corridor.GoodAssembly

/-!
# Deterministic range-LIS by corridors: the snapshot structure keeps its contract

The files `Val*.lean` (values, `Val.lean`) and W1 to W8 (steps, `CostSpec.lean`) put together, without hypotheses. `corridor_good` is what
`Headline/Corridor.lean` uses.
-/

@[expose] public section

namespace RangeLIS.Corridor

open Alg

theorem Alg.opsCostStmt : OpsCostStmt :=
  opsCostStmt_of (leafStmt factsStmt runsAlgStmt jobStmt) (bisectStmt factsStmt) (sweepStmt factsStmt kidsStmt jobStmt)
    (nodeCertsStmt factsStmt kidsStmt) (screenStmt factsStmt canonOptStmt (agreeStmt factsStmt)) opsStmt (leafCostStmt jobCostStmt)
    (nodeCostStmt jobCostStmt) bisectCostStmt screenCostStmt (answerCostStmt jobCostStmt)

/-- **The corridor structure is exact; it is made in `(n + 1) Φ` steps and answers a query with `e` changed cells in `(1 + e) Φ` steps**,
`Φ = 2 ^ (149 ⌊√(lg n · lg (lg n))⌋)`, for every array, every list of changed cells and all `l`, `r`. -/
theorem corridor_good : corridor.Good (Phi 149) :=
  goodStmt_of
    (rootPathsStmt_of (bisectStmt factsStmt) (sweepStmt factsStmt kidsStmt jobStmt) (nodeCertsStmt factsStmt kidsStmt) opsStmt opsCostStmt
      (nodeCostStmt jobCostStmt) bisectCostStmt)
    (askCostStmt editedStmt fanStmt) buildCostStmt heightStmt fanoutStmt

end RangeLIS.Corridor
