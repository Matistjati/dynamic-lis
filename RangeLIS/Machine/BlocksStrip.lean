import RangeLIS.Machine.BlocksSel
import RangeLIS.Machine.StripBits

/-!
# Shared translation (4): the kernels of a strip

See `BlocksTree.lean`.
-/

-- `StripBits` has to come before `auto … stripOps`: it gives the conditions after `bits n` the fact `Paid σ (bits n)`.

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false

/-! `RangeLIS.CubeBlock.StripDefs` -/
auto DynLIS.CubeBlock.K6.Tree.bq DynLIS.CubeBlock.K6.Tree.bt DynLIS.CubeBlock.K6.Tree.kers DynLIS.CubeBlock.K6.Tree.pq DynLIS.CubeBlock.K6.Tree.pt DynLIS.CubeBlock.K6.beatCols
auto DynLIS.CubeBlock.K6.botE DynLIS.CubeBlock.K6.clampE DynLIS.CubeBlock.K6.climb DynLIS.CubeBlock.K6.firstRow DynLIS.CubeBlock.K6.inBox DynLIS.CubeBlock.K6.kread DynLIS.CubeBlock.K6.leftE
auto DynLIS.CubeBlock.K6.newKer DynLIS.CubeBlock.K6.newKers DynLIS.CubeBlock.K6.nodeE DynLIS.CubeBlock.K6.open' DynLIS.CubeBlock.K6.patch DynLIS.CubeBlock.K6.rightE DynLIS.CubeBlock.K6.rowsIn
auto DynLIS.CubeBlock.K6.shift DynLIS.CubeBlock.K6.sideB DynLIS.CubeBlock.K6.sideQ DynLIS.CubeBlock.K6.strand DynLIS.CubeBlock.K6.togT DynLIS.CubeBlock.K6.topE
/-! `RangeLIS.CubeBlock.StripStat` -/
auto DynLIS.CubeBlock.K6.bits DynLIS.CubeBlock.K6.buildT DynLIS.CubeBlock.K6.edgeX DynLIS.CubeBlock.K6.edgeY DynLIS.CubeBlock.K6.fill DynLIS.CubeBlock.K6.glue DynLIS.CubeBlock.K6.ids
auto DynLIS.CubeBlock.K6.kerB DynLIS.CubeBlock.K6.oneCells DynLIS.CubeBlock.K6.oneE DynLIS.CubeBlock.K6.stat DynLIS.CubeBlock.K6.twin DynLIS.CubeBlock.stripOps
