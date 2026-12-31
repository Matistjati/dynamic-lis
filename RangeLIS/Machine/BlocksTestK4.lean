import RangeLIS.Machine.BlocksSafeK4
import RangeLIS.Machine.BlocksTest

/-!
# An example for the static scores

On the machine `testMachine` (words of 1024 bits, `test_matches`): grid size 6, three sources, five points, `B = 104`. `TestK4.safe`: the hypotheses of `snap_build` and `snap_read` hold, so building and reading are safe; and the
tree is not empty. It says nothing about other inputs. By evaluation, not by a theorem: the oracle has 37 vertices, and the reading returns 3.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS.Steps

theorem testRoom {A B : ℤ} (h1 : 1 ≤ B) (h2 : 0 ≤ A) (h : 2 ^ 20 * (B + 1) ^ 4 * (A + 1) ≤ 2 ^ 200) : Room testSetting B A :=
  ⟨by
    by_contra c
    exact test_top fun z => by
      by_contra h
      exact c ⟨z, by simpa using h⟩, h1, h2, h.trans (pow_le_pow_right₀ (by norm_num) (by decide))⟩

namespace TestK4

def srcs : List WaveLIS.Point := [(1, 2), (3, 0), (5, -2)]
def pts : List WaveLIS.Point := [(2, 1), (3, 3), (4, -1), (5, 2), (6, 4)]
def snap : DynLIS.CubeBlock.K4.Snap := (DynLIS.CubeBlock.K4.build 6 srcs pts).val

theorem room : Room testSetting 104 0 := testRoom (by norm_num) le_rfl (by norm_num)

theorem srcs_in : ∀ p ∈ srcs, Nums.pt 7 p := by unfold srcs Nums.pt; decide
theorem pts_in : ∀ p ∈ pts, Nums.pt 7 p := by unfold pts Nums.pt; decide

theorem snap_in : Nums.snap 104 snap := DynLIS.CubeBlock.K4.build_nums (C := 7) (by norm_num) (fun p hp => (List.mem_append.1 hp).elim (srcs_in p) (pts_in p)) (by norm_num) (by decide)

/-- With a source the tree is a node. -/
theorem node (n : ℕ) (p : WaveLIS.Point) (ps Z : List WaveLIS.Point) : (DynLIS.CubeBlock.K4.build n (p :: ps) Z).val.tree ≠ .nil := by
  simp only [DynLIS.CubeBlock.K4.build, val_bind, val_pure, val_toArrayL, val_mapL]
  generalize (DynLIS.CubeBlock.K4.links _ _ _ _).val = es
  rw [DynLIS.CubeBlock.K4.halve]
  simp

theorem busy : snap.tree ≠ .nil := node 6 (1, 2) [(3, 0), (5, -2)] pts

/-- **Building and reading are safe in the example.** -/
theorem safe : Sim.Matches testSetting testMachine ∧ Own.snapBuild testSetting 6 srcs pts ∧ Own.snapRead testSetting snap 0 (6, 6) ∧ snap.tree ≠ .nil :=
  ⟨test_matches, snap_build room (C := 7) (s := 3) (m := 5) (by norm_num) (by norm_num) srcs_in pts_in (by decide) (by decide) (by norm_num) (by norm_num),
    snap_read room snap_in 0 (by have := far_pos (σ := testSetting); simp; omega) (by have := far_pos (σ := testSetting); simp; omega), busy⟩

end TestK4

end RangeLIS.Machine.BlocksSafe
