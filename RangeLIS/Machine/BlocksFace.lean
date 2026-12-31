import RangeLIS.Machine.BlocksLegs
import RangeLIS.CubeOuter.Algorithm

/-!
# Shared translation (8): the leg index and the short index in the coordinates of the array, and the two indices of a block

See `BlocksTree.lean`. **`half_domains`**: a strip keeps its two cuts as programs. The certificates of `sideOps` and `legsAt` say that these may be asked at all numbers of at most half a word (`Setting.Half`, `CubeHalf.lean`).
Without this line the translator takes ALL integers, and then no machine satisfies the condition of a build. `shortsAt` leaves the choice to the one who calls it.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false

high_field DynLIS.CubeBlock.K8.Parts.sel DynLIS.CubeBlock.K8.Parts.wave
own_group DynLIS.CubeBlock.legsOps.S DynLIS.CubeBlock.legsOps.W

half_domains DynLIS.CubeOuter.sideOps DynLIS.CubeOuter.legsAt

/-! `RangeLIS.CubeBlock.Contracts` -/
auto DynLIS.CubeBlock.codePivot DynLIS.CubeBlock.codePoint DynLIS.CubeBlock.codeValue DynLIS.CubeBlock.slot
/-! `RangeLIS.CubeBlock.FaceDefs` -/
auto DynLIS.CubeBlock.K9.Frame.X DynLIS.CubeBlock.K9.Frame.Y DynLIS.CubeBlock.K9.Frame.back DynLIS.CubeBlock.K9.Frame.band DynLIS.CubeBlock.K9.Frame.ceil DynLIS.CubeBlock.K9.Frame.clamp
auto DynLIS.CubeBlock.K9.Frame.jump DynLIS.CubeBlock.K9.Frame.key DynLIS.CubeBlock.K9.Frame.pivot DynLIS.CubeBlock.K9.Frame.point DynLIS.CubeBlock.K9.Frame.strip
auto DynLIS.CubeBlock.K9.Frame.turn DynLIS.CubeBlock.K9.backS DynLIS.CubeBlock.K9.bandsS DynLIS.CubeBlock.K9.cutS DynLIS.CubeBlock.K9.frame DynLIS.CubeBlock.K9.highS
auto DynLIS.CubeBlock.K9.legBackS DynLIS.CubeBlock.K9.legBuildS DynLIS.CubeBlock.K9.legEventS DynLIS.CubeBlock.K9.legFrontS DynLIS.CubeBlock.K9.lowS DynLIS.CubeBlock.K9.nextU
auto DynLIS.CubeBlock.K9.nextV DynLIS.CubeBlock.K9.pairS DynLIS.CubeBlock.K9.roofS DynLIS.CubeBlock.K9.shortBuildS DynLIS.CubeBlock.K9.shortEventS DynLIS.CubeBlock.K9.shortReadS
auto DynLIS.CubeBlock.K9.sideS DynLIS.CubeBlock.K9.size DynLIS.CubeBlock.K9.splitS DynLIS.CubeBlock.K9.sweepS DynLIS.CubeBlock.K9.turnS DynLIS.CubeBlock.legOps DynLIS.CubeBlock.shortOps
/-! `RangeLIS.CubeOuter.Algorithm` -/
auto DynLIS.CubeOuter.legsAt DynLIS.CubeOuter.shortsAt DynLIS.CubeOuter.sideOps
