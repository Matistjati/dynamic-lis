import RangeLIS.Machine.BlocksStore
import RangeLIS.CubeBlock.SelProg

/-!
# Shared translation (3): the selector of a strip

See `BlocksTree.lean`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false

/-! `RangeLIS.CubeBlock.SelDefs` -/
auto DynLIS.CubeBlock.K5.Base.point DynLIS.CubeBlock.K5.anew DynLIS.CubeBlock.K5.ask DynLIS.CubeBlock.K5.colsOf DynLIS.CubeBlock.K5.corner DynLIS.CubeBlock.K5.env DynLIS.CubeBlock.K5.flatAt
auto DynLIS.CubeBlock.K5.optMax DynLIS.CubeBlock.K5.patch DynLIS.CubeBlock.K5.probeS DynLIS.CubeBlock.K5.srcsOf DynLIS.CubeBlock.K5.sweep DynLIS.CubeBlock.K5.wins
/-! `RangeLIS.CubeBlock.SelProg` -/
auto DynLIS.CubeBlock.K5.bld DynLIS.CubeBlock.K5.buildS DynLIS.CubeBlock.K5.byCol DynLIS.CubeBlock.K5.fix DynLIS.CubeBlock.K5.hot DynLIS.CubeBlock.K5.kids DynLIS.CubeBlock.K5.locate
auto DynLIS.CubeBlock.K5.selOps DynLIS.CubeBlock.K5.shift DynLIS.CubeBlock.K5.sourceS DynLIS.CubeBlock.K5.stripS
