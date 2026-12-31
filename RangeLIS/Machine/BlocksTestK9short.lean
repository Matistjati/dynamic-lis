import RangeLIS.Machine.BlocksSafeK9short
import RangeLIS.Machine.BlocksTestK4

/-!
# An example for the short index of a strip

On the machine `testMachine` (words of 1024 bits, `test_matches`): a strip with `n = 6`, positions `1 … 6`, five points, a window that begins at `-5`; then the point `(1, 0)` comes, `(6, 0)` comes, and `(5, 2)` goes. `P = 7`, `m = 5`.

* `TestK9short.hyps`: **all hypotheses** of the five theorems hold together, for the new index and after each event. The states are those that the programs return.
* `TestK9short.safe`: so a build, readings (also with thresholds far outside of the grid) and three events are safe there.
* The `#guard` lines are evaluated, they are not theorems: what the events return.

It says nothing about other inputs.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS.Steps

namespace TestK9short

def pts : List WaveLIS.Point := [(2, 1), (3, 3), (4, -1), (5, 2), (6, 4)]
def new : WaveLIS.Point := (1, 0)
def new' : WaveLIS.Point := (6, 0)
def old : WaveLIS.Point := (5, 2)
def win : Win := ⟨some (-5), none, 1⟩

def short0 : ShortT := ((shortsAt 6 0 6).build win pts).val
def short1 : ShortT := ((shortsAt 6 0 6).event short0 new true).val.2.1
def short2 : ShortT := ((shortsAt 6 0 6).event short1 new' true).val.2.1
def short3 : ShortT := ((shortsAt 6 0 6).event short2 old false).val.2.1

/-- The bands of an event, and a reading of the state. -/
def bands (s : ShortT) (z : WaveLIS.Point) (add : Bool) : List (ℤ × Option ℤ × Option ℤ × ℤ) := ((shortsAt 6 0 6).event s z add).val.2.2.map fun b => (b.c0, b.c1, b.r0, b.r1)
def reading (s : ShortT) (i j : ℤ) : ℤ := ((shortsAt 6 0 6).read s i j).val

#guard bands short0 new true == [(0, some 0, some (-1), -1), (1, none, some (-5), -1)]
#guard bands short1 new' true == [(0, some 0, some (-5), -2)]
#guard bands short2 old false == [(2, some 2, some (-5), 1)]
#guard [reading short0 (-2) 3, reading short3 (-2) 3, reading short0 (-1000) 1000] == [2, 3, 3]

theorem pts_in : ∀ z ∈ pts, Nums.pt 7 z := by unfold pts Nums.pt; decide
theorem new_in : Nums.pt 7 new ∧ Nums.pt 7 new' ∧ Nums.pt 7 old := by unfold Nums.pt new new' old; decide
theorem strip : DynLIS.CubeBlock.K9.Room 7 6 0 6 := ⟨by norm_num, by norm_num, by norm_num⟩

theorem room {k : ℕ} (hk : k ≤ 3) : Room testSetting (DynLIS.CubeBlock.K9.cap 7 5) (DynLIS.CubeBlock.K9.grown 7 5 k) := by
  have R : Room testSetting (DynLIS.CubeBlock.K9.cap 7 5) (DynLIS.CubeBlock.K9.grown 7 5 3) := by
    refine testRoom ?_ ?_ ?_ <;> norm_num [DynLIS.CubeBlock.K9.grown, DynLIS.CubeBlock.K9.cap, DynLIS.CubeBlock.K8.step]
  exact R.mono R.one le_rfl DynLIS.CubeBlock.K9.grown_pos (DynLIS.CubeBlock.K9.grown_mono hk)

theorem room0 : Room testSetting (DynLIS.CubeBlock.K9.cap 7 5) (4 * (5 : ℕ)) := by
  refine testRoom ?_ ?_ ?_ <;> norm_num [DynLIS.CubeBlock.K9.cap]

/-- **The hypotheses hold together.** -/
theorem hyps : Room testSetting (DynLIS.CubeBlock.K9.cap 7 5) (4 * (5 : ℕ)) ∧ Room testSetting (DynLIS.CubeBlock.K9.cap 7 5) (DynLIS.CubeBlock.K9.grown 7 5 3) ∧ DynLIS.CubeBlock.K9.Room 7 6 0 6 ∧
    DynLIS.CubeBlock.K9.Short 7 5 0 short0 ∧ DynLIS.CubeBlock.K9.Short 7 5 1 short1 ∧ DynLIS.CubeBlock.K9.Short 7 5 2 short2 ∧ DynLIS.CubeBlock.K9.Short 7 5 3 short3 := by
  have s0 : DynLIS.CubeBlock.K9.Short 7 5 0 short0 := DynLIS.CubeBlock.K9.short_new strip (fun x e => by obtain rfl := Option.some.inj e; norm_num) (by decide)
  have s1 : DynLIS.CubeBlock.K9.Short 7 5 1 short1 := (DynLIS.CubeBlock.K9.short_change s0 new true).2
  have s2 : DynLIS.CubeBlock.K9.Short 7 5 2 short2 := (DynLIS.CubeBlock.K9.short_change s1 new' true).2
  exact ⟨room0, room le_rfl, strip, s0, s1, s2, (DynLIS.CubeBlock.K9.short_change s2 old false).2⟩

/-- **The operations are safe in the example.** -/
theorem safe : Sim.Matches testSetting testMachine ∧ Own.shortBuild testSetting 6 0 6 win pts ∧ Own.shortRead testSetting 6 0 6 short0 (-1000) 1000 ∧ Own.shortRead testSetting 6 0 6 short3 (-2) 3 ∧
    Own.shortEvent testSetting 6 0 6 short0 new true ∧ Own.shortEvent testSetting 6 0 6 short1 new' true ∧ Own.shortEvent testSetting 6 0 6 short2 old false := by
  obtain ⟨-, -, -, s0, s1, s2, s3⟩ := hyps
  exact ⟨test_matches, short_build room0 strip win pts_in (by decide), short_read (room (by norm_num)) strip s0 _ _, short_read (room le_rfl) strip s3 _ _, short_event (room (by norm_num)) strip s0 new_in.1 true, short_event (room (by norm_num)) strip s1 new_in.2.1 true, short_event (room le_rfl) strip s2 new_in.2.2 false⟩

end TestK9short

end RangeLIS.Machine.BlocksSafe

section
open RangeLIS.Machine.BlocksSafe
end
