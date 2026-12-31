import RangeLIS.Machine.BlocksTest
import RangeLIS.Machine.BlocksClaims

/-!
# One example for the statements about K8 and K9

On the machine `testMachine` (words of 1024 bits, `test_matches`), a strip with `n = 6`, positions `1 … 6`, five points, three marks, `T = 1`; then the points `(4, 3)` and `(3, -3)` come. `P = 7`, `m = 5`.

* `Test.hyps`: **all hypotheses** of `leg_build`, `leg_front`, `leg_back`, `leg_event`, `short_build`, `short_read`, `short_event` hold together, for the built index and after both events. The states are those that the programs return.
* `Test.safe`: so the seven operations are safe there.
* `Test.legs_hyps`, `Test.legs_safe`: the same for `Legs*.lean` alone.

It says nothing about other inputs. That something happens in the example was checked by evaluation, not by a theorem: the first event returns three intervals and the second two bands; the lower half of the leg index and the
index of `Legs*.lean` have one and two later stages; the events of `Legs*.lean` return spans.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS C.DynLIS.CubeBlock

theorem test_room {A B : ℤ} (h1 : 1 ≤ B) (h2 : 0 ≤ A) (h : 2 ^ 20 * (B + 1) ^ 4 * (A + 1) ≤ 2 ^ 200) : Room testSetting B A :=
  ⟨by
    by_contra c
    exact test_top fun z => by
      by_contra h
      exact c ⟨z, by simpa using h⟩, h1, h2, h.trans (pow_le_pow_right₀ (by norm_num) (by decide))⟩

namespace Test

def pts : List WaveLIS.Point := [(2, 1), (3, 3), (4, -1), (5, 2), (6, 4)]
def marks : List WaveLIS.Point := [(1, 2), (3, 0), (5, -2)]
def new : WaveLIS.Point := (4, 3)
def new' : WaveLIS.Point := (3, -3)
def win : Win := ⟨none, none, 1⟩

/-- The leg index: new, after one event, after two. -/
def leg0 : LegT := ((legsAt 1 6 0 6).build win pts marks).val
def leg1 : LegT := ((legsAt 1 6 0 6).event leg0 new true).val.2.1
def leg2 : LegT := ((legsAt 1 6 0 6).event leg1 new' true).val.2.1

def short0 : ShortT := ((shortsAt 6 0 6).build win pts).val
def short1 : ShortT := ((shortsAt 6 0 6).event short0 new true).val.2.1
def short2 : ShortT := ((shortsAt 6 0 6).event short1 new' true).val.2.1

theorem pts_in : ∀ z ∈ pts, Nums.pt 7 z := by unfold pts Nums.pt; decide
theorem marks_in : ∀ z ∈ marks, Nums.pt 7 z := by unfold marks Nums.pt; decide

theorem strip : DynLIS.CubeBlock.K9.Room 7 6 0 6 := ⟨by norm_num, by norm_num, by norm_num⟩

/-- **The hypotheses hold together.** -/
theorem hyps : Room testSetting (DynLIS.CubeBlock.K9.cap 7 5) (4 * (5 : ℕ)) ∧ Room testSetting (DynLIS.CubeBlock.K9.cap 7 5) (DynLIS.CubeBlock.K9.grown 7 5 3) ∧ DynLIS.CubeBlock.K9.Room 7 6 0 6 ∧ ((1 : ℕ) : ℤ) ≤ DynLIS.CubeBlock.K9.cap 7 5 ∧ Nums.pt 7 new ∧ Nums.pt 7 new' ∧
    DynLIS.CubeBlock.K9.Leg 7 5 0 leg0 ∧ DynLIS.CubeBlock.K9.Leg 7 5 1 leg1 ∧ DynLIS.CubeBlock.K9.Leg 7 5 2 leg2 ∧ DynLIS.CubeBlock.K9.Short 7 5 0 short0 ∧ DynLIS.CubeBlock.K9.Short 7 5 1 short1 ∧ DynLIS.CubeBlock.K9.Short 7 5 2 short2 := by
  have l0 : DynLIS.CubeBlock.K9.Leg 7 5 0 leg0 := DynLIS.CubeBlock.K9.leg_new 1 strip win pts_in marks_in (by decide) (by decide)
  have l1 : DynLIS.CubeBlock.K9.Leg 7 5 1 leg1 := (DynLIS.CubeBlock.K9.leg_change l0 new true).2
  have s0 : DynLIS.CubeBlock.K9.Short 7 5 0 short0 := DynLIS.CubeBlock.K9.short_new strip (by unfold win; simp) (by decide)
  have s1 : DynLIS.CubeBlock.K9.Short 7 5 1 short1 := (DynLIS.CubeBlock.K9.short_change s0 new true).2
  refine ⟨test_room ?_ ?_ ?_, test_room ?_ ?_ ?_, strip, ?_, ?_, ?_, l0, l1, (DynLIS.CubeBlock.K9.leg_change l1 new' true).2, s0, s1, (DynLIS.CubeBlock.K9.short_change s1 new' true).2⟩
  all_goals first | (unfold Nums.pt new; decide) | (unfold Nums.pt new'; decide) | (norm_num [DynLIS.CubeBlock.K9.grown, DynLIS.CubeBlock.K9.cap, DynLIS.CubeBlock.K8.step])

/-- **The seven operations are safe in the example.** -/
theorem safe : Sim.Matches testSetting testMachine ∧
    Own.legBuild testSetting 1 6 0 6 win pts marks ∧ Own.legFront testSetting 1 6 0 6 leg1 1 0 ∧ Own.legBack testSetting 1 6 0 6 leg1 1 3 ∧ Own.legEvent testSetting 1 6 0 6 leg0 new true ∧ Own.legEvent testSetting 1 6 0 6 leg1 new' true ∧
    Own.shortBuild testSetting 6 0 6 win pts ∧ Own.shortRead testSetting 6 0 6 short1 (-2) 3 ∧ Own.shortEvent testSetting 6 0 6 short0 new true ∧ Own.shortEvent testSetting 6 0 6 short1 new' true := by
  obtain ⟨R0, R, h, hT, hz, hz', l0, l1, -, s0, s1, -⟩ := hyps
  have up : ∀ k ≤ 3, Room testSetting (DynLIS.CubeBlock.K9.cap 7 5) (DynLIS.CubeBlock.K9.grown 7 5 k) := fun k hk => R.mono R.one le_rfl DynLIS.CubeBlock.K9.grown_pos (DynLIS.CubeBlock.K9.grown_mono hk)
  exact ⟨test_matches, leg_build R0 h win pts_in marks_in (by decide) (by decide) hT, leg_front (up 1 (by norm_num)) h l1 1 0,
    leg_back (up 1 (by norm_num)) h l1 (by exact_mod_cast far_pos) 3, leg_event (up 1 (by norm_num)) h l0 hz true, leg_event (up 2 (by norm_num)) h l1 hz' true,
    short_build R0 h win pts_in (by decide), short_read (up 1 (by norm_num)) h s1 _ _, short_event (up 1 (by norm_num)) h s0 hz true, short_event (up 2 (by norm_num)) h s1 hz' true⟩

/-! ### K8 alone -/

def beyond : List WaveLIS.Point := [(3, 3), (5, 5), (7, 7), (7, 3), (3, 7)]
def srcs : List WaveLIS.Point := [(2, 6), (4, 4), (6, 2)]

def side0 : Nums.LegS := (DynLIS.CubeBlock.K8.buildS DynLIS.CubeBlock.K8.real 20 1 8 10 (fun _ => pure 0) srcs beyond).val
def side1 : Nums.LegS := (DynLIS.CubeBlock.K8.toggleS DynLIS.CubeBlock.K8.real side0 (1, 5)).val.1

theorem legs_hyps : Room testSetting 1000 (4 * (5 : ℕ)) ∧ Room testSetting 1000 (4 * (5 : ℕ) + DynLIS.CubeBlock.K8.step 1000 5 + DynLIS.CubeBlock.K8.step 1000 5) ∧ DynLIS.CubeBlock.K8.Held 1000 (4 * (5 : ℕ)) 5 side0 ∧
    DynLIS.CubeBlock.K8.Held 1000 (4 * (5 : ℕ) + DynLIS.CubeBlock.K8.step 1000 5) 5 side1 := by
  have h : DynLIS.CubeBlock.K8.Held 1000 (4 * (5 : ℕ)) 5 side0 :=
    DynLIS.CubeBlock.K8.build_held (C := 20) 1 _ (by norm_num) (by norm_num) (by norm_num) (by unfold srcs beyond Nums.pt; decide) (by decide) (by decide) (by norm_num) (by norm_num)
  refine ⟨test_room ?_ ?_ ?_, test_room ?_ ?_ ?_, h, DynLIS.CubeBlock.K8.toggle_held (by norm_num) (by norm_num) h _⟩ <;> norm_num [DynLIS.CubeBlock.K8.step]

theorem legs_safe : Own.K8.buildS testSetting 20 1 8 10 (fun _ => pure 0) srcs beyond ∧ Own.K8.readS testSetting side1 1 9 ∧ Own.K8.toggleS testSetting side0 (1, 5) ∧ Own.K8.toggleS testSetting side1 (5, 1) := by
  obtain ⟨R0, R, h0, h1⟩ := legs_hyps
  have s0 : (0 : ℤ) ≤ DynLIS.CubeBlock.K8.step 1000 5 := by norm_num [DynLIS.CubeBlock.K8.step]
  have R1 := R.mono (A := 4 * (5 : ℕ) + DynLIS.CubeBlock.K8.step 1000 5) R.one le_rfl (by positivity) (by omega)
  exact ⟨legs_build (C := 20) R0 _ (by norm_num) (by norm_num) (by norm_num) (by unfold srcs beyond Nums.pt; decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num),
    legs_read R1 h1 (by exact_mod_cast far_pos) (by have : (9 : ℤ) ≤ Far testSetting := le_trans (by norm_num) (pow_le_pow_right₀ (a := (2 : ℤ)) (by norm_num) (show 4 ≤ testSetting.L / 2 by decide)); simpa using this),
    legs_toggle R1 (by norm_num) (by norm_num) h0 (by unfold Nums.pt; decide), legs_toggle R (by positivity) (by norm_num) h1 (by unfold Nums.pt; decide)⟩

end Test

end RangeLIS.Machine.BlocksSafe
