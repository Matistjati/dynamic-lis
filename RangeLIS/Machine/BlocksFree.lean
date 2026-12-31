import RangeLIS.Machine.FreeSafe
import RangeLIS.Machine.Blocks

/-!
# The conditions of the shared functions where every number fits

For each function `f` of `Blocks*.lean` that has a condition: `C.f.free` (see `FreeSafe.lean`). It has no hypothesis on sizes. This is not a statement about a machine.

* `K6.glue`, `K6.stat`, `K6.kerB`, `K6.buildT` have the hypothesis `Tiny σ (2 ^ B)`, `B` the depth of their products.
* `shortsAt` and `legsAt` are not here. Their builds call `stat` with `B = bits n`, for every `n`; see `StripBits.lean`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace RangeLIS.Machine

open Hand

theorem PBuildOk.free {σ : Setting} {Ls Ds : List ℕ} (h : σ.Free) : PBuildOk σ Ls Ds := fun _ _ => Or.inr h

theorem PQueryOk.free {σ : Setting} {I : KP.PIdx} {a b : ℕ} (h : σ.Free) : PQueryOk σ I a b := by
  unfold PQueryOk
  repeat' apply And.intro
  all_goals exact Or.inr h

theorem AntOk.free {σ : Setting} {d lo : ℕ} {A B : View} (h : σ.Free) (t : Tiny σ (lo + 2 ^ d)) : AntOk σ d lo A B := ⟨t, fun _ _ => Or.inr h, fun _ _ => Or.inr h⟩

end RangeLIS.Machine

/-! `BlocksTree.lean` -/
free_safe Bool.and Ordnode.balanceL Ordnode.balanceR Ordnode.delta Ordnode.ratio Ordnode.singleton Ordnode.size RangeLIS.SqrtAlg.eraseS RangeLIS.SqrtAlg.glueS RangeLIS.SqrtAlg.insertS
free_safe RangeLIS.SqrtAlg.rankS RangeLIS.SqrtAlg.splitMaxS RangeLIS.SqrtAlg.splitMinS RangeLIS.SqrtAlg.succS RangeLIS.TreeAlg.searchS DynLIS.CubeOuter.O2.byKey DynLIS.CubeOuter.O2.byKeyR
free_safe DynLIS.CubeOuter.O2.oneLayer DynLIS.CubeOuter.O2.push DynLIS.CubeOuter.O2.ranks DynLIS.CubeBlock.K3.first DynLIS.CubeBlock.K3.last
/-! `BlocksStore.lean` -/
free_safe DynLIS.CubeBlock.CellSum.add DynLIS.CubeBlock.CellSum.empty DynLIS.CubeBlock.CellSum.sum DynLIS.CubeBlock.K3.Seg.left DynLIS.CubeBlock.K3.Seg.right DynLIS.CubeBlock.K3.Tr.left
free_safe DynLIS.CubeBlock.K3.Tr.right DynLIS.CubeBlock.K3.Tr.top DynLIS.CubeBlock.K3.ask DynLIS.CubeBlock.K3.look DynLIS.CubeBlock.K3.mid DynLIS.CubeBlock.K3.paint DynLIS.CubeBlock.K3.put
free_safe DynLIS.CubeBlock.K3.wide DynLIS.CubeBlock.SegMap.const DynLIS.CubeBlock.SegMap.get DynLIS.CubeBlock.SegMap.set DynLIS.CubeBlock.domOps DynLIS.CubeBlock.mapOps
/-! `BlocksSel.lean` -/
free_safe DynLIS.CubeBlock.K5.Base.point DynLIS.CubeBlock.K5.anew DynLIS.CubeBlock.K5.ask DynLIS.CubeBlock.K5.colsOf DynLIS.CubeBlock.K5.corner DynLIS.CubeBlock.K5.env
free_safe DynLIS.CubeBlock.K5.flatAt DynLIS.CubeBlock.K5.optMax DynLIS.CubeBlock.K5.patch DynLIS.CubeBlock.K5.probeS DynLIS.CubeBlock.K5.srcsOf DynLIS.CubeBlock.K5.sweep
free_safe DynLIS.CubeBlock.K5.wins DynLIS.CubeBlock.K5.bld DynLIS.CubeBlock.K5.buildS DynLIS.CubeBlock.K5.byCol DynLIS.CubeBlock.K5.fix DynLIS.CubeBlock.K5.hot DynLIS.CubeBlock.K5.kids
free_safe DynLIS.CubeBlock.K5.locate DynLIS.CubeBlock.K5.selOps DynLIS.CubeBlock.K5.shift DynLIS.CubeBlock.K5.sourceS DynLIS.CubeBlock.K5.stripS
/-! `BlocksStrip.lean` -/
free_safe_tiny B in DynLIS.CubeBlock.K6.glue DynLIS.CubeBlock.K6.stat DynLIS.CubeBlock.K6.kerB DynLIS.CubeBlock.K6.buildT
free_safe DynLIS.CubeBlock.K6.Tree.bq DynLIS.CubeBlock.K6.Tree.bt DynLIS.CubeBlock.K6.Tree.kers DynLIS.CubeBlock.K6.Tree.pq DynLIS.CubeBlock.K6.Tree.pt DynLIS.CubeBlock.K6.beatCols
free_safe DynLIS.CubeBlock.K6.botE DynLIS.CubeBlock.K6.clampE DynLIS.CubeBlock.K6.climb DynLIS.CubeBlock.K6.firstRow DynLIS.CubeBlock.K6.inBox DynLIS.CubeBlock.K6.kread
free_safe DynLIS.CubeBlock.K6.leftE DynLIS.CubeBlock.K6.newKer DynLIS.CubeBlock.K6.newKers DynLIS.CubeBlock.K6.nodeE DynLIS.CubeBlock.K6.open' DynLIS.CubeBlock.K6.patch
free_safe DynLIS.CubeBlock.K6.rightE DynLIS.CubeBlock.K6.rowsIn DynLIS.CubeBlock.K6.shift DynLIS.CubeBlock.K6.sideB DynLIS.CubeBlock.K6.sideQ DynLIS.CubeBlock.K6.strand
free_safe DynLIS.CubeBlock.K6.togT DynLIS.CubeBlock.K6.topE DynLIS.CubeBlock.K6.bits DynLIS.CubeBlock.K6.edgeX DynLIS.CubeBlock.K6.edgeY DynLIS.CubeBlock.K6.fill DynLIS.CubeBlock.K6.ids
free_safe DynLIS.CubeBlock.K6.oneCells DynLIS.CubeBlock.K6.oneE DynLIS.CubeBlock.K6.twin DynLIS.CubeBlock.stripOps
/-! `BlocksSnap.lean` -/
free_safe DynLIS.CubeBlock.K4.ask DynLIS.CubeBlock.K4.best DynLIS.CubeBlock.K4.build DynLIS.CubeBlock.K4.climb DynLIS.CubeBlock.K4.find DynLIS.CubeBlock.K4.fromWest DynLIS.CubeBlock.K4.gather
free_safe DynLIS.CubeBlock.K4.halve DynLIS.CubeBlock.K4.hiAt DynLIS.CubeBlock.K4.instInhabitedCell DynLIS.CubeBlock.K4.instInhabitedSpot DynLIS.CubeBlock.K4.link DynLIS.CubeBlock.K4.links
free_safe DynLIS.CubeBlock.K4.loAt DynLIS.CubeBlock.K4.pass DynLIS.CubeBlock.K4.probe DynLIS.CubeBlock.K4.read DynLIS.CubeBlock.K4.row DynLIS.CubeBlock.K4.spotLe DynLIS.CubeBlock.K4.terminals
free_safe DynLIS.CubeBlock.K4.valAt DynLIS.CubeBlock.snapOps
/-! `BlocksWave.lean` -/
free_safe DynLIS.CubeBlock.K7.bothS DynLIS.CubeBlock.K7.eachS DynLIS.CubeBlock.K7.editS DynLIS.CubeBlock.K7.firstS DynLIS.CubeBlock.K7.less DynLIS.CubeBlock.K7.locateS
free_safe DynLIS.CubeBlock.K7.lookS DynLIS.CubeBlock.K7.passS DynLIS.CubeBlock.K7.runsS DynLIS.CubeBlock.K7.seekS DynLIS.CubeBlock.K7.testS DynLIS.CubeBlock.waveOps
/-! `BlocksLegs.lean` -/
free_safe DynLIS.CubeBlock.K8.Stage.eyes DynLIS.CubeBlock.K8.Stage.probe DynLIS.CubeBlock.K8.boxS DynLIS.CubeBlock.K8.carryS DynLIS.CubeBlock.K8.clip DynLIS.CubeBlock.K8.crossS
free_safe DynLIS.CubeBlock.K8.cutS DynLIS.CubeBlock.K8.eachS DynLIS.CubeBlock.K8.editS DynLIS.CubeBlock.K8.enterS DynLIS.CubeBlock.K8.eyes DynLIS.CubeBlock.K8.glue DynLIS.CubeBlock.K8.headS
free_safe DynLIS.CubeBlock.K8.liftS DynLIS.CubeBlock.K8.passesS DynLIS.CubeBlock.K8.scoreS DynLIS.CubeBlock.K8.swap DynLIS.CubeBlock.K8.sweepS DynLIS.CubeBlock.K8.buildS
free_safe DynLIS.CubeBlock.K8.cornersS DynLIS.CubeBlock.K8.fillS DynLIS.CubeBlock.K8.isNewS DynLIS.CubeBlock.K8.layerS DynLIS.CubeBlock.K8.liveS DynLIS.CubeBlock.K8.piecesS
free_safe DynLIS.CubeBlock.K8.readS DynLIS.CubeBlock.K8.stagesS DynLIS.CubeBlock.K8.stripsS DynLIS.CubeBlock.K8.toKeys DynLIS.CubeBlock.K8.toggleS DynLIS.CubeBlock.K8.topS
free_safe DynLIS.CubeBlock.legsOps
/-! `BlocksFace.lean` -/
free_safe DynLIS.CubeBlock.codePivot DynLIS.CubeBlock.codePoint DynLIS.CubeBlock.codeValue DynLIS.CubeBlock.slot DynLIS.CubeBlock.K9.Frame.X DynLIS.CubeBlock.K9.Frame.Y
free_safe DynLIS.CubeBlock.K9.Frame.back DynLIS.CubeBlock.K9.Frame.band DynLIS.CubeBlock.K9.Frame.ceil DynLIS.CubeBlock.K9.Frame.clamp DynLIS.CubeBlock.K9.Frame.jump
free_safe DynLIS.CubeBlock.K9.Frame.key DynLIS.CubeBlock.K9.Frame.pivot DynLIS.CubeBlock.K9.Frame.point DynLIS.CubeBlock.K9.Frame.strip DynLIS.CubeBlock.K9.Frame.turn
free_safe DynLIS.CubeBlock.K9.backS DynLIS.CubeBlock.K9.bandsS DynLIS.CubeBlock.K9.cutS DynLIS.CubeBlock.K9.frame DynLIS.CubeBlock.K9.highS DynLIS.CubeBlock.K9.legBackS
free_safe DynLIS.CubeBlock.K9.legBuildS DynLIS.CubeBlock.K9.legEventS DynLIS.CubeBlock.K9.legFrontS DynLIS.CubeBlock.K9.lowS DynLIS.CubeBlock.K9.nextU DynLIS.CubeBlock.K9.nextV
free_safe DynLIS.CubeBlock.K9.pairS DynLIS.CubeBlock.K9.roofS DynLIS.CubeBlock.K9.shortBuildS DynLIS.CubeBlock.K9.shortEventS DynLIS.CubeBlock.K9.shortReadS DynLIS.CubeBlock.K9.sideS
free_safe DynLIS.CubeBlock.K9.size DynLIS.CubeBlock.K9.splitS DynLIS.CubeBlock.K9.sweepS DynLIS.CubeBlock.K9.turnS DynLIS.CubeBlock.legOps DynLIS.CubeBlock.shortOps DynLIS.CubeOuter.sideOps
