import RangeLIS.Machine.CubeSafeSpot

/-!
# Why `block_make` needs `M ≤ σ.lim`

`blockAt.Safe` contains `M ≤ σ.lim`: `O6.fuelOf` computes a logarithm of `2 M`, and this takes counted steps. `Spot` bounds `M` by the length of a word, but says nothing about `lim`, the greatest number of counted steps of the setting.
`make_never`: a setting that matches a machine with words of 1024 bits, with `lim = 1`, and a block of four cells: `Spot` holds and the condition of `blockAt` is false. So `block_make` (`CubeSafeEvent.lean`) has the hypothesis `M ≤ σ.lim`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps

/-- As `testSetting`, but with at most one counted step. -/
def shortSetting : Setting := Sim.ofMachine testMachine 1024 1 le_rfl (by norm_num) le_rfl Nat.one_le_two_pow

theorem short_matches : Sim.Matches shortSetting testMachine := Sim.ofMachine_matches ..

theorem spot_short : Spot shortSetting 4 4 2 9 3 0 4 20 := ⟨spot_real.site, spot_real.strip, spot_real.low, ⟨spot_real.room.real, spot_real.room.one, spot_real.room.sums, spot_real.room.far⟩, spot_real.walk⟩

theorem make_never : ∃ (σ : Setting) (m : Final.Machine), Sim.Matches σ m ∧ Spot σ 4 4 2 9 3 0 4 20 ∧ ¬ C.DynLIS.CubeOuter.blockAt.Safe σ 4 2 4 1 9 0 4 (fun _ _ => True) σ.Half σ.Half := by
  refine ⟨shortSetting, testMachine, short_matches, spot_short, fun h => ?_⟩
  have h1 : 4 ≤ shortSetting.lim := h.2.1.2.1
  exact absurd (show 4 ≤ 1 from h1) (by norm_num)

end RangeLIS.Machine.CubeSafe
