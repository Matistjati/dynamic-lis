module

public import RangeLIS.LowerRand.Asm

/-!
# Vacuity checks for the definitions of `Defs.lean`

A part of a larger file of the development: only what the theorems and tests of this project use, `ex_const`.
-/

@[expose] public section

namespace RangeLIS.Lower.Rand

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer Finset

theorem ex_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) : ex (fun _ : Ω => c) = c := by
  unfold ex
  rw [sum_const, card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  field_simp

end RangeLIS.Lower.Rand
