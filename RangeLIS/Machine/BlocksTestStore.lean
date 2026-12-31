import RangeLIS.Machine.BlocksTestClaims

/-!
# One example for the statements about the stores and the waves (`Store*.lean` and `Wave*.lean`)

On the machine `testMachine` (words of 1024 bits, `test_matches`).

* `Test.store_hyps`: the states that the programs return for the coordinates `-8 … 8`: a table with one interval changed, and sums after two additions. They satisfy **the hypotheses** of `get_safe`, `set_safe`, `add_safe`, `sum_safe`.
* `Test.store_safe`: so these operations, and the two that make a new store, are safe there.
* `Test.wave_safe`: one wave over the columns `-8 … 10`, and all sources after three cells have moved. Here the cut and the probe are two simple functions; with the real ones the waves run in `Test.legs_safe`.

It says nothing about other inputs. By evaluation, not by a theorem: the reads return 5 and 3, the sum 4, and the waves return spans.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe.Test

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS C.DynLIS.CubeBlock RangeLIS.Steps

def map0 : DynLIS.CubeBlock.SegMap := (DynLIS.CubeBlock.SegMap.const 8 5).val
def map1 : DynLIS.CubeBlock.SegMap := (map0.set (-3) 4 3).val
def sum0 : DynLIS.CubeBlock.CellSum := (DynLIS.CubeBlock.CellSum.empty 8).val
def sum1 : DynLIS.CubeBlock.CellSum := (sum0.add 2 (-1) 6).val
def sum2 : DynLIS.CubeBlock.CellSum := (sum1.add (-4) 3 (-2)).val

theorem wide8 : Nums.Wide 19 8 := Nums.wide_of (by norm_num)

theorem top_test {z : ℤ} (h : z ≤ 2 ^ 20) : z ≤ Top testSetting := h.trans ((pow_le_pow_right₀ (by norm_num) (by norm_num)).trans (top_big _))

theorem store_hyps : Sim.Matches testSetting testMachine ∧ 2 * (19 : ℤ) + 1 ≤ Top testSetting ∧ Nums.segMap 19 map0 ∧ Nums.segMap 19 map1 ∧ Nums.cellSum 19 0 sum0 ∧ Nums.cellSum 19 6 sum1 ∧ Nums.cellSum 19 8 sum2 ∧
    ((19 : ℤ) + 1) ^ 2 * 8 ≤ Top testSetting := by
  have m0 : Nums.segMap 19 map0 := Nums.const_map wide8 (by norm_num)
  have s0 : Nums.cellSum 19 0 sum0 := Nums.empty_cells wide8
  have s1 : Nums.cellSum 19 6 sum1 := by
    have h : Nums.cellSum 19 (0 + |6|) sum1 := Nums.add_cells le_rfl s0 2 (-1) 6
    rwa [show (0 : ℤ) + |6| = 6 by decide] at h
  have s2 : Nums.cellSum 19 8 sum2 := by
    have h : Nums.cellSum 19 (6 + |-2|) sum2 := Nums.add_cells (by norm_num) s1 (-4) 3 (-2)
    rwa [show (6 : ℤ) + |-2| = 8 by decide] at h
  exact ⟨test_matches, top_test (by norm_num), m0, Nums.set_map m0 _ _ (by norm_num), s0, s1, s2, top_test (by norm_num)⟩

/-- **The stores are safe in the example.** -/
theorem store_safe : SegMap.const.Safe testSetting 8 5 ∧ SegMap.set.Safe testSetting map0 (-3) 4 3 ∧ SegMap.get.Safe testSetting map1 6 ∧ SegMap.get.Safe testSetting map1 0 ∧
    CellSum.empty.Safe testSetting 8 ∧ CellSum.add.Safe testSetting sum0 2 (-1) 6 ∧ CellSum.add.Safe testSetting sum1 (-4) 3 (-2) ∧ CellSum.sum.Safe testSetting sum2 7 7 := by
  obtain ⟨-, hB, m0, m1, s0, s1, s2, hS⟩ := store_hyps
  exact ⟨const_safe (top_test (by norm_num)), set_safe hB m0 _ _ (by norm_num), get_safe hB m1 _, get_safe hB m1 _,
    empty_safe (top_test (by norm_num)), add_safe le_rfl hB s0 _ _ (top_test (by norm_num)), add_safe (by norm_num) hB s1 _ _ (top_test (by norm_num)), sum_safe (by norm_num) hB hS s2 _ _⟩

/-! ### Waves -/

/-- A cut, and a probe that finds the end 3. -/
def cut (s : ℤ) : Steps ℤ := pure (4 - s)
def probe (_ a b : ℤ) : Steps (Option ℤ) := pure (if a ≤ 3 ∧ 3 ≤ b then some 3 else none)
def moved : List (ℤ × ℤ × ℤ) := [(2, 6, 1), (5, 1, 3), (3, 3, 7)]
def sources : List Point := [(1, 2), (2, 0)]

theorem far_test {z : ℤ} (h : z ≤ 2 ^ 20) : z ≤ Far testSetting := h.trans (pow_le_pow_right₀ (by norm_num) (by decide))

theorem cut_calm_test : Calm testSetting (10 + 1) cut := fun s hs => by
  have := abs_le.1 hs
  have := far_test (z := 15) (by norm_num)
  change |4 - s| ≤ _
  rw [abs_le]; omega

/-- **The waves are safe in the example.** -/
theorem wave_safe : Own.wavePass testSetting 8 8 10 probe (1, 2) cut 2 5 ∧ Own.waveEdit testSetting 8 8 10 (fun _ => probe) sources cut moved :=
  ⟨wave_pass (U := 10) 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (far_test (by norm_num)) cut_calm_test,
    wave_edit (U := 10) 8 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by unfold moved Three; decide) (far_test (by norm_num)) cut_calm_test⟩

end RangeLIS.Machine.BlocksSafe.Test
