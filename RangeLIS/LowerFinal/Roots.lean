module

public import RangeLIS.LowerFinal.Defs

/-!
# The computable block sizes are the floors used in `ChainDefs.lean`

A part of a larger file of the development: only what the theorems and tests of this project use, `iroot_eq_floor`.
-/

@[expose] public section

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer

theorem iroot_eq_floor (q m : ℕ) (hq : 1 ≤ q) (x : ℝ) (hx0 : 0 ≤ x) (hxq : x ^ q = m) :
    iroot q m = ⌊x⌋₊ := by
  have hq0 : q ≠ 0 := by omega
  have key : ∀ k : ℕ, k ^ q ≤ m ↔ (k : ℝ) ≤ x := by
    intro k
    rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg k) hx0 hq0, hxq]
    exact_mod_cast Iff.rfl
  have hle : ∀ k : ℕ, k ^ q ≤ m → k ≤ m := fun k hk => (Nat.le_self_pow hq0 k).trans hk
  have h0 : (0 : ℕ) ^ q ≤ m := by rw [zero_pow hq0]; exact Nat.zero_le _
  apply le_antisymm
  · exact Nat.le_floor ((key _).1 (Nat.findGreatest_spec (P := fun k => k ^ q ≤ m)
      (Nat.zero_le m) h0))
  · have hp : ⌊x⌋₊ ^ q ≤ m := (key _).2 (Nat.floor_le hx0)
    exact Nat.le_findGreatest (hle _ hp) hp

end RangeLIS.Lower.Final
