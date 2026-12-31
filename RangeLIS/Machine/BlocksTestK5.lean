import RangeLIS.Machine.BlocksSafeK5c
import RangeLIS.Machine.BlocksSafeK6h
import RangeLIS.Machine.BlocksTestK6

/-!
# An example for the selectors

On the machine `testMachine` (words of 1024 bits, `test_matches`): the strip of `BlocksTestK6.lean`, its two cuts, the scores of the oracle of `BlocksTestK4.lean`, three sources. `TestK5.safe`: the hypotheses of `sel_build`,
`sel_probe`, `sel_strip`, `sel_source` hold (`Sees` with `V = 7 Far σ`), so all four operations are safe there; the second and later ones on the states that the programs return. It says nothing about other inputs.
By evaluation, not by a theorem: both probes return 1, the root of the selector is a node, and the strip reports three moves and three cells.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS.Steps

namespace TestK5

abbrev SelT := DynLIS.CubeBlock.K5.Sel SegMap

/-- What the selector sees, for a given strip. -/
def eyes (S : TestK6.StripT) : Eyes := ⟨TestK6.low, TestK6.high, fun i w => do let x ← TestK6.low w; DynLIS.CubeBlock.K4.read TestK4.snap i (x, x + w), (stripOps domOps).read S⟩

/-- The changes that the strip reports. -/
def change : DynLIS.CubeBlock.K6.Moves × Cells := ((stripOps domOps).toggle TestK6.strip0 TestK6.new).val.2

def cells : Cells := ((stripOps domOps).build 12 6 6 TestK6.low TestK6.high TestK6.pts).val.2

def sel0 : SelT := (DynLIS.CubeBlock.K5.buildS mapOps 6 6 (eyes TestK6.strip0) TestK4.srcs cells).val
def sel1 : SelT := (DynLIS.CubeBlock.K5.stripS mapOps (eyes TestK6.strip1) sel0 TestK6.new change.1 change.2).val
def sel2 : SelT := (DynLIS.CubeBlock.K5.sourceS mapOps (eyes TestK6.strip1) sel1 1 (-2) 3).val

theorem held0 : DynLIS.CubeBlock.K5.Held 40 sel0 := DynLIS.CubeBlock.K5.build_held _ _ _ (by decide) (by decide) (by decide) fun p hp => (by
  have := TestK4.srcs_in p hp; unfold Nums.pt at *; omega)
theorem held1 : DynLIS.CubeBlock.K5.Held 40 sel1 := DynLIS.CubeBlock.K5.strip_held held0 _ _ _ _
theorem held2 : DynLIS.CubeBlock.K5.Held 40 sel2 := DynLIS.CubeBlock.K5.source_held held1 _ _ _ _

theorem sees {S : TestK6.StripT} (h : DynLIS.CubeBlock.K6.Held 40 348 S) : Sees testSetting (7 * Far testSetting) (eyes S) := by
  have b := far_big testSetting
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun i w _ _ => ?_, fun w t hw ht => ?_, by omega⟩
  · have := eye_near (by norm_num) TestK6.low_eye s; norm_num at this; exact this.trans (by omega)
  · have := eye_near (by norm_num) TestK6.high_eye s; norm_num at this; exact this.trans (by omega)
  · simp only [eyes, val_bind]
    have := snap_read_near (by norm_num) TestK4.snap_in i ((TestK6.low w).val, (TestK6.low w).val + w); norm_num at this; exact this.trans (by omega)
  · have := strip_read_near (by norm_num) (by norm_num) h w t; norm_num at this; exact this.trans (by omega)

theorem sees0 : Sees testSetting (7 * Far testSetting) (eyes TestK6.strip0) := sees (TestK6.held0.mono le_rfl (by norm_num))
theorem sees1 : Sees testSetting (7 * Far testSetting) (eyes TestK6.strip1) := sees (TestK6.held1.mono le_rfl (by norm_num))

theorem room : Room testSetting 40 0 := TestK6.room le_rfl (by norm_num)

/-- **Build, reading, the change of a point and the change of a source are safe in the example.** -/
theorem safe : Sim.Matches testSetting testMachine ∧ Own.selBuild testSetting 12 6 6 (eyes TestK6.strip0) TestK4.srcs cells ∧ Own.selProbe testSetting (eyes TestK6.strip0) sel0 1 1 (-6) 6 ∧
    Own.selStrip testSetting (eyes TestK6.strip1) sel0 TestK6.new change.1 change.2 ∧ Own.selSource testSetting (eyes TestK6.strip1) sel1 1 (-2) 3 ∧ Own.selProbe testSetting (eyes TestK6.strip1) sel2 1 1 (-6) 6 := by
  have b := far_big testSetting
  have t := far_top testSetting
  have near : ∀ z : ℤ, |z| ≤ 40 → |z| ≤ Far testSetting := fun z h => by omega
  have c0 : (cells.length : ℤ) ≤ Top testSetting := by
    have : cells.length ≤ 2 * TestK6.pts.length := build_few ..
    have e : TestK6.pts.length = 4 := rfl
    omega
  have c1 : (change.2.length : ℤ) ≤ Top testSetting := (toggle_few TestK6.held0 TestK6.new).2.trans (by omega)
  exact ⟨test_matches, sel_build room sees0 12 (by decide) (by decide) (by decide) (fun p hp => by have := TestK4.srcs_in p hp; unfold Nums.pt at *; omega) c0,
    sel_probe room sees0 held0 (by push_cast; omega) (near _ (by decide)) (near _ (by decide)) (near _ (by decide)), sel_strip room sees1 held0 _ _ c1,
    sel_source room sees1 held1 (by push_cast; omega) (near _ (by decide)) _, sel_probe room sees1 held2 (by push_cast; omega) (near _ (by decide)) (near _ (by decide)) (near _ (by decide))⟩

end TestK5

end RangeLIS.Machine.BlocksSafe
