import RangeLIS.Machine.CubeSafeEvent
import RangeLIS.Machine.CubeSafeSpot

/-!
# An example for the local event of a block

On the machine `testMachine` (words of 1024 bits, `test_matches`): a block with three points of `(0, 4]`, windows of height 4, two repetitions, `n = 9`; then a fourth point appears. `event_example`: the hypotheses of `block_make` and
`block_event` hold there (`event_real` in `CubeSafeSpot.lean`), so both conditions hold; and the block has a room. It says nothing about other inputs.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open Words (BlockT)

theorem event_example : ∃ (m : Final.Machine) (d : ℤ → Run ℤ) (s : BlockT), Sim.Matches testSetting m ∧ (∃ S ∈ s, O5.rooms S ≠ []) ∧
    C.DynLIS.CubeOuter.blockAt.Safe testSetting 4 2 4 1 9 0 4 (fun _ _ => True) testSetting.Half testSetting.Half ∧ Own.blockEvent testSetting 4 2 4 1 9 0 4 s (O7.findS 3) d (2, -1) true := by
  obtain ⟨d, s, H, hd, hf, hk, hz, st, h, ne⟩ := event_real
  exact ⟨testMachine, d, s, test_matches, ne, block_make H (show 4 ≤ 2 ^ 100 by norm_num), block_event H hd hf hk hz st h⟩

end RangeLIS.Machine.CubeSafe
