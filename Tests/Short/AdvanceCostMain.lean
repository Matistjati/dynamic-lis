import Tests.Short.AdvanceCostTest
import Tests.Short.SweepCostTest

/-!
# The native runs of AdvanceCostTest.lean and SweepCostTest.lean

Arguments: `right h n p` (`h = 1`: with high terms; heights, names) or `marks h n p n' p'` or `sites h n p n' p'`.  For the sweep: `sweep n t seed` (heights, groups) or `units | raises | ends n t n' t' seed`.  The exit code is not 0 if the right program is refused, a run is vacuous, a mutant is accepted, or its excess does not grow.
-/

open RangeLIS.Short.AdvanceTest.CostTest in
def main (args : List String) : IO Unit := do
  let a := (args.drop 1).map String.toNat!
  let g (i : ℕ) := a.getD i 0
  match args.head? with
  | some "right" => accept (g 0 = 1) (g 1) (g 2)
  | some "marks" => refuse (g 0 = 1) "marks" allMarked (g 1) (g 2) (g 3) (g 4)
  | some "sites" => refuse (g 0 = 1) "sites" allSites (g 1) (g 2) (g 3) (g 4)
  | some "sweep" => RangeLIS.Short.SweepTest.CostTest.accept (g 0) (g 1) (g 2)
  | some "units" => RangeLIS.Short.SweepTest.CostTest.refuse "units" RangeLIS.Short.SweepTest.CostTest.units (g 0) (g 1) (g 2) (g 3) (g 4)
  | some "raises" => RangeLIS.Short.SweepTest.CostTest.refuse "raises" RangeLIS.Short.SweepTest.CostTest.raises (g 0) (g 1) (g 2) (g 3) (g 4)
  | some "ends" => RangeLIS.Short.SweepTest.CostTest.refuse "ends" RangeLIS.Short.SweepTest.CostTest.ends (g 0) (g 1) (g 2) (g 3) (g 4)
  | _ => throw (IO.userError "see the first lines of AdvanceCostMain.lean")
