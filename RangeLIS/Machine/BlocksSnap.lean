import RangeLIS.Machine.BlocksStrip
import RangeLIS.CubeBlock.SnapDefs

/-!
# Shared translation (5): static scores

See `BlocksTree.lean`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false

/-! `RangeLIS.CubeBlock.SnapDefs` -/
auto DynLIS.CubeBlock.K4.ask DynLIS.CubeBlock.K4.best DynLIS.CubeBlock.K4.build DynLIS.CubeBlock.K4.climb DynLIS.CubeBlock.K4.find DynLIS.CubeBlock.K4.fromWest DynLIS.CubeBlock.K4.gather
auto DynLIS.CubeBlock.K4.halve DynLIS.CubeBlock.K4.hiAt DynLIS.CubeBlock.K4.instInhabitedCell DynLIS.CubeBlock.K4.instInhabitedSpot DynLIS.CubeBlock.K4.link DynLIS.CubeBlock.K4.links
auto DynLIS.CubeBlock.K4.loAt DynLIS.CubeBlock.K4.pass DynLIS.CubeBlock.K4.probe DynLIS.CubeBlock.K4.read DynLIS.CubeBlock.K4.row DynLIS.CubeBlock.K4.spotLe DynLIS.CubeBlock.K4.terminals
auto DynLIS.CubeBlock.K4.valAt DynLIS.CubeBlock.snapOps
