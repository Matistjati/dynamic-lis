import RangeLIS.Machine.BlocksWave
import RangeLIS.CubeBlock.LegsProg

/-!
# Shared translation (7): the legs on one side of a layer

See `BlocksTree.lean`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false

high_field DynLIS.CubeBlock.K8.Parts.sel DynLIS.CubeBlock.K8.Parts.wave
own_group DynLIS.CubeBlock.legsOps.S DynLIS.CubeBlock.legsOps.W

/-! `RangeLIS.CubeBlock.LegsDefs` -/
auto DynLIS.CubeBlock.K8.Stage.eyes DynLIS.CubeBlock.K8.Stage.probe DynLIS.CubeBlock.K8.boxS DynLIS.CubeBlock.K8.carryS DynLIS.CubeBlock.K8.clip DynLIS.CubeBlock.K8.crossS
auto DynLIS.CubeBlock.K8.cutS DynLIS.CubeBlock.K8.eachS DynLIS.CubeBlock.K8.editS DynLIS.CubeBlock.K8.enterS DynLIS.CubeBlock.K8.eyes DynLIS.CubeBlock.K8.glue DynLIS.CubeBlock.K8.headS
auto DynLIS.CubeBlock.K8.liftS DynLIS.CubeBlock.K8.passesS DynLIS.CubeBlock.K8.scoreS DynLIS.CubeBlock.K8.swap DynLIS.CubeBlock.K8.sweepS
/-! `RangeLIS.CubeBlock.LegsProg` -/
auto DynLIS.CubeBlock.K8.buildS DynLIS.CubeBlock.K8.cornersS DynLIS.CubeBlock.K8.fillS DynLIS.CubeBlock.K8.isNewS DynLIS.CubeBlock.K8.layerS DynLIS.CubeBlock.K8.liveS
auto DynLIS.CubeBlock.K8.piecesS DynLIS.CubeBlock.K8.readS DynLIS.CubeBlock.K8.stagesS DynLIS.CubeBlock.K8.stripsS DynLIS.CubeBlock.K8.toKeys DynLIS.CubeBlock.K8.toggleS
auto DynLIS.CubeBlock.K8.topS DynLIS.CubeBlock.legsOps
