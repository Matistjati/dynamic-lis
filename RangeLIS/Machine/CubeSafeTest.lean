import RangeLIS.Machine.CubeSafeCut
import RangeLIS.Machine.CubeSafeRows
import RangeLIS.Machine.BlocksTest

/-!
# The conditions of the cutter and of the row trees hold on a machine, for small inputs that are not empty

`cut_test`: the cutter with `κ = 1` on six points; at its first scale it makes the cuts 1, …, 5. `cut_test'`: the cutter of the algorithm (`κ = 400`) on the same points; it makes no cut.
(Computed with `#eval`, not proved: eight windows for `κ = 1` over three scales, with layers that are not empty; three windows for `κ = 400`.) `tree_test`: a tree with three rows is built over two arrays, one of them empty as in a new short window, asked at EVERY column of at most half a word, and repaired.

The setting `testSetting` is one for a machine with words of 1024 bits (`Sim.Matches`); in it not every number fits (`test_top`), so these conditions are not true for a trivial reason.

NOT said here: anything about other inputs; for these see `CubeSafeCut.lean`, `CubeSafeRows.lean`. And nothing about the entries of the layers: the entry here is a small function of its own.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1100

namespace RangeLIS.Machine.CubeSafe

open DynLIS.CubeOuter WaveLIS DirectLIS Steps
open C.DynLIS.CubeOuter

theorem test_upto : testSetting.Upto (2 ^ 1000) := Nat.pow_le_pow_right (by norm_num) (show 1000 ≤ 1024 - 1 by norm_num)

/-- The tape: the sampled ranks are 1 and 2. -/
def testTape : Tape (Shared.Scale 4) 2 := fun _ i => i.val + 1

def testPoints : List Point := [(0, 3), (1, 1), (2, 2), (3, 5), (4, 4), (5, 6)]

theorem test_values : ∀ p ∈ testPoints, testSetting.fits (p.2 - 1) = true := fun p hp => test_fits (by
  have : ∀ p ∈ testPoints, (p.2 - 1).natAbs ≤ 5 := by decide
  exact (this p hp).trans ((show 5 ≤ 2 ^ 3 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))))

theorem test_room {a : ℕ} (h : a ≤ 2 ^ 20) : a ≤ 2 ^ 1000 := h.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))

/-- The points sorted by key, as the cutter does it first. -/
def testKeys : List Point := [(1, 1), (2, 2), (0, 3), (4, 4), (3, 5), (5, 6)]

theorem test_keys : (RangeLIS.msort DynLIS.CubeOuter.O2.byKey testPoints.length testPoints).1 = testKeys := by
  simp [RangeLIS.msort, testPoints, testKeys, DynLIS.CubeOuter.O2.byKey]

/-- **The cutter with cuts, on a machine.** The last part: the cuts at the first scale, where the cap is 1. -/
theorem cut_test : ∃ (σ : Setting) (Mc : Final.Machine), Sim.Matches σ Mc ∧ O2.cutterWith.Safe σ 4 2 1 1 2 testTape testPoints (fun _ _ => True) ∧
    (DynLIS.CubeOuter.O2.cuts 1 .nil none (DynLIS.CubeOuter.O2.tops (RangeLIS.msort DynLIS.CubeOuter.O2.byKey testPoints.length testPoints).1).val.1).val = [1, 2, 3, 4, 5] :=
  ⟨testSetting, testMachine, test_matches,
    cutterWith_safe test_upto (test_room (by decide)) (test_room (by decide)) (test_room (by decide)) (test_room (by decide)) (test_room (by decide)) (test_room (by decide)) (test_room (by decide)) test_values
      fun _ _ => trivial,
    by rw [test_keys]; decide +kernel⟩

/-- **The cutter of the algorithm, on a machine.** -/
theorem cut_test' : ∃ (σ : Setting) (Mc : Final.Machine), Sim.Matches σ Mc ∧ C.DynLIS.CubeOuter.cutter.Safe σ 4 2 1 2 testTape testPoints (fun _ _ => True) :=
  ⟨testSetting, testMachine, test_matches,
    cutter_safe test_upto (test_room (by decide)) (test_room (by decide)) (test_room (by decide)) (test_room (by decide)) (test_room (by decide)) (test_room (by decide)) test_values fun _ _ => trivial⟩

/-! ### Trees -/

/-- A small entry function: no chain if the column is below the row. -/
def testEntry (v j : ℤ) : Steps (Option ℤ) := do
  tick
  if v ≤ j then return some (j - 2 * v) else return none

def testCols : List (Array ℤ) := [#[1, 2, 5], #[]]

/-- The tree over the rows 1, 2, 5. -/
def testTree : RowTree := (DynLIS.CubeOuter.O1.build testEntry testCols [1, 2, 5]).val

theorem half_small {z : ℤ} (h : z.natAbs ≤ 100) : testSetting.Half z := .of_le (h.trans ((show 100 ≤ 2 ^ 7 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (show 7 ≤ 1024 / 2 by norm_num))))

theorem test_inner : ∀ v ∈ [(1 : ℤ), 2, 5], testSetting.Inner v := fun v hv => by
  have : ∀ v ∈ [(1 : ℤ), 2, 5], v.natAbs ≤ 100 ∧ (v - 1).natAbs ≤ 100 := by decide
  exact ⟨half_small (this v hv).1, half_small (this v hv).2⟩

theorem test_cols : (∀ a ∈ testCols, 2 * a.size + 2 ≤ 2 ^ 1000) ∧ ∀ j ∈ colsOf testCols, testSetting.Half j := by
  have h1 : ∀ a ∈ testCols, 2 * a.size + 2 ≤ 2 ^ 20 := by decide
  have h2 : ∀ a ∈ testCols, ∀ j ∈ a.toList, j.natAbs ≤ 100 := by decide
  exact ⟨fun a ha => test_room (h1 a ha), fun j ⟨a, ha, hj⟩ => half_small (h2 a ha j hj)⟩

/-- **Build, all questions, and repair, on a machine**, with the domain `σ.At` that the translation gives the entries. -/
theorem tree_test : ∃ (σ : Setting) (Mc : Final.Machine), Sim.Matches σ Mc ∧
    O1.build.Safe σ testEntry testCols [1, 2, 5] σ.At ∧
    (∀ tie j, σ.Half j → O1.ask.Safe σ testEntry tie testTree j σ.At) ∧
    O1.repair.Safe σ testEntry testCols [2] testTree σ.At ∧
    testTree.rows = [1, 2, 5] ∧ (DynLIS.CubeOuter.O1.ask testEntry true testTree 5).val = some (3, 1) := by
  have e : testTree.rows = [1, 2, 5] := by decide +kernel
  have hD : ∀ v ∈ testTree.rows, testSetting.Inner v := fun v hv => test_inner v (e ▸ hv)
  exact ⟨testSetting, testMachine, test_matches, build_safe test_upto test_cols.1 (test_room (by decide)) fun v hv j hj => And.intro (test_inner v hv) (test_cols.2 j hj),
    fun tie j hj => ask_safe fun v hv => And.intro (hD v hv) hj, repair_safe test_upto test_cols.1 fun v hv j hj => And.intro (hD v hv) (test_cols.2 j hj), e, by decide +kernel⟩

end RangeLIS.Machine.CubeSafe
