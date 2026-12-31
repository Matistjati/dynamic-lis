import RangeLIS.Machine.Blocks
import RangeLIS.Machine.HeapMatch

/-!
# A real machine for the tests of the conditions in `Blocks*.lean`

`testSetting` is a setting for a machine with words of 1024 bits and an empty tape (`test_matches`). In it a largest number exists (`test_top`), so a condition that asks that all numbers fit is false in it.
The files `BlocksTest*.lean` show for each group of conditions `Safe` that they hold in this setting for a small input. They say nothing about other inputs; for that see `BlocksSafe*.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

/-- On a machine `Setting.Half` is the inequality: its second case does not occur. -/
theorem Sim.Matches.half_iff {σ : Setting} {M : Final.Machine} (m : Sim.Matches σ M) {z : ℤ} : σ.Half z ↔ z.natAbs ≤ 2 ^ (σ.L / 2) := by
  refine Setting.half_iff (y := ((2 ^ M.L : ℕ) : ℤ)) (Bool.eq_false_iff.2 fun h => ?_)
  have := m.fits _ h
  rw [Int.natAbs_natCast] at this
  exact lt_irrefl _ this

def testMachine : Final.Machine := ⟨1024, []⟩

theorem test_lim : 2 ^ 100 ≤ 2 ^ (testMachine.L - 1) := Nat.pow_le_pow_right (by norm_num) (by decide)

/-- Time 1024 for a counted step, and at most `2 ^ 100` counted steps. -/
def testSetting : Setting := Sim.ofMachine testMachine 1024 (2 ^ 100) le_rfl (by norm_num) Nat.one_le_two_pow test_lim

theorem test_matches : Sim.Matches testSetting testMachine := Sim.ofMachine_matches ..

theorem test_top : ¬ ∀ z : ℤ, testSetting.fits z := fun h => by
  have := test_matches.fits _ (h ((2 ^ testMachine.L : ℕ) : ℤ))
  rw [Int.natAbs_natCast] at this
  exact lt_irrefl _ this

/-- All numbers up to `2 ^ 1023` fit. -/
theorem test_fits {z : ℤ} (h : z.natAbs ≤ 2 ^ 1023) : testSetting.fits z = true := testSetting.small z h

end RangeLIS.Machine
