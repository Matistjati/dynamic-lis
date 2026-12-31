import RangeLIS.Machine.BlocksTree
import RangeLIS.CubeBlock.StoreDefs

/-!
# Shared translation (2): the stores of a block

See `BlocksTree.lean`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false

/-! `RangeLIS.CubeBlock.StoreDefs` -/
auto DynLIS.CubeBlock.CellSum.add DynLIS.CubeBlock.CellSum.empty DynLIS.CubeBlock.CellSum.sum DynLIS.CubeBlock.K3.Seg.left DynLIS.CubeBlock.K3.Seg.right DynLIS.CubeBlock.K3.Tr.left
auto DynLIS.CubeBlock.K3.Tr.right DynLIS.CubeBlock.K3.Tr.top DynLIS.CubeBlock.K3.ask DynLIS.CubeBlock.K3.look DynLIS.CubeBlock.K3.mid DynLIS.CubeBlock.K3.paint DynLIS.CubeBlock.K3.put
auto DynLIS.CubeBlock.K3.wide DynLIS.CubeBlock.SegMap.const DynLIS.CubeBlock.SegMap.get DynLIS.CubeBlock.SegMap.set DynLIS.CubeBlock.domOps DynLIS.CubeBlock.mapOps
