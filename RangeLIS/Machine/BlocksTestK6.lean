import RangeLIS.Machine.BlocksSafeK6g
import RangeLIS.Machine.BlocksTestK4

/-!
# An example for the kernels of a strip

On the machine `testMachine` (words of 1024 bits, `test_matches`): the grid `X = Y = 6`, `n = 12`, the cuts `lowS` and `cutS` with one captured point, four points, `B = 40`; then one point comes and another one goes. `TestK6.safe`: the hypotheses of
`strip_build`, `strip_toggle` and `strip_read` hold, so all these operations are safe there, also on a strip that has been changed; and the tree is not empty. It says nothing about other inputs.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS.Steps

namespace TestK6

def low : ℤ → Run ℤ := DynLIS.CubeBlock.K9.lowS
def high : ℤ → Run ℤ := DynLIS.CubeBlock.K8.cutS 6 6 #[(5, 4)]
def pts : List WaveLIS.Point := [(1, 1), (2, 3), (4, 5), (5, 4)]
def new : WaveLIS.Point := (3, 2)
def new' : WaveLIS.Point := (2, 3)

abbrev StripT := DynLIS.CubeBlock.K6.Strip CellSum

def strip0 : StripT := ((stripOps domOps).build 12 6 6 low high pts).val.1
def strip1 : StripT := ((stripOps domOps).toggle strip0 new).val.1
def strip2 : StripT := ((stripOps domOps).toggle strip1 new').val.1

theorem low_eye : Nums.eye 40 low := .inl rfl
theorem high_eye : Nums.eye 40 high := .inr (.inr ⟨6, 6, #[(5, 4)], by decide, by decide, ⟨by simp, by unfold Nums.pt; decide⟩, rfl⟩)

theorem held0 : DynLIS.CubeBlock.K6.Held 40 20 strip0 := DynLIS.CubeBlock.K6.build_held (m := 5) (by norm_num) (Nums.wide_of (by norm_num)) (by decide) (by decide) low_eye high_eye (by decide)
theorem held1 : DynLIS.CubeBlock.K6.Held 40 184 strip1 := DynLIS.CubeBlock.K6.toggle_held (by norm_num) held0 new
theorem held2 : DynLIS.CubeBlock.K6.Held 40 348 strip2 := DynLIS.CubeBlock.K6.toggle_held (by norm_num) held1 new'

theorem room {A : ℤ} (h : 0 ≤ A) (h' : A ≤ 348) : Room testSetting 40 A := testRoom (by norm_num) h (by norm_num; omega)

/-- With a point the tree is a node. -/
theorem node (n : ℕ) (X Y : ℤ) (p q : ℤ → Run ℤ) (z : WaveLIS.Point) (Z : List WaveLIS.Point) : ((stripOps domOps).build n X Y p q (z :: Z)).val.1.tree ≠ .nil := by
  simp only [stripOps, val_bind, val_pure]
  rw [DynLIS.CubeBlock.K6.buildT]
  simp only [val_bind, val_ite, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  split <;> simp

theorem busy : strip0.tree ≠ .nil := node 12 6 6 low high (1, 1) [(2, 3), (4, 5), (5, 4)]

/-- **Build, two changes and a reading are safe in the example.** -/
theorem safe : Sim.Matches testSetting testMachine ∧ Own.stripBuild testSetting 12 6 6 low high pts ∧ Own.stripToggle testSetting strip0 new ∧ Own.stripToggle testSetting strip1 new' ∧ Own.stripRead testSetting strip2 (-3) 4 ∧ strip0.tree ≠ .nil :=
  ⟨test_matches, strip_build (room le_rfl (by norm_num)) (by norm_num) (by decide) (by decide) low_eye high_eye (by decide), strip_toggle (room (by norm_num) (by norm_num)) held0 new (by decide),
    strip_toggle (room (by norm_num) (by norm_num)) held1 new' (by decide), strip_read (room (by norm_num) le_rfl) held2 (by have := far_big testSetting; norm_num at this ⊢; omega) (by have := far_big testSetting; norm_num at this ⊢; omega), busy⟩

end TestK6

end RangeLIS.Machine.BlocksSafe
