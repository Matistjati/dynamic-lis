import RangeLIS.Curve.TMild

/-!
# The text word for word: `L` and "`≲`"

**Paper:** `sec:formal`.

"`L = ⌈log₂(64(n+2))⌉`, and `≲` for "at most, up to a factor `O(L^κ)` with a constant `κ`"."  Here every bound has the form `L n ^ b * (1 + …)` with one `b` for all inputs.  "Read directly" and "price 1" are `≤ L n ^ a` for a given `a`, and `b` depends on `a` only.  All results have `n` as a bound for the lengths of the axes and for the number of given pieces.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open DynLIS.CubeOuter (Price lg)

/-- `L = ⌈log₂(64(n+2))⌉`. -/
def L (n : ℕ) : ℕ := Nat.clog 2 (64 * (n + 2))

theorem lt_L (n : ℕ) : 64 * (n + 2) ≤ 2 ^ L n := Nat.le_pow_clog (by norm_num) _

theorem six_le (n : ℕ) : 6 ≤ L n := by
  by_contra h
  have h1 := lt_L n
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show L n ≤ 5 by omega)
  omega

theorem lg_le_L (n : ℕ) : lg n ≤ L n := DynLIS.CubeBlock.K3.lg_le_of_lt (by have := lt_L n; omega)

theorem lg_two_le_L (n : ℕ) : lg (2 * n) ≤ L n := DynLIS.CubeBlock.K3.lg_le_of_lt (by have := lt_L n; omega)

theorem one_le_pow (n b : ℕ) : 1 ≤ L n ^ b := Nat.one_le_pow _ _ (by have := six_le n; omega)

theorem pow_mono (n : ℕ) {b b' : ℕ} (h : b ≤ b') : L n ^ b ≤ L n ^ b' := Nat.pow_le_pow_right (by have := six_le n; omega) h

/-- A constant is at most a power of `L`. -/
theorem const_le (n c : ℕ) : c ≤ L n ^ c := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by have := six_le n; omega) c)

/-- **The prices of the library are `≲ 1`**, if the readers are. -/
theorem unit_le (P : Price) {n m a κ : ℕ} (hm : lg m ≤ L n) (h : κ ≤ L n ^ a) : P.unit m κ ≤ L n ^ (P.c + P.e + a + 1) := by
  have h1 := const_le n P.c
  have h2 : lg m ^ P.e ≤ L n ^ P.e := Nat.pow_le_pow_left hm _
  have h3 : κ + 1 ≤ L n ^ (a + 1) := by
    have := one_le_pow n a
    calc κ + 1 ≤ L n ^ a * 2 := by omega
      _ ≤ L n ^ a * L n := Nat.mul_le_mul_left _ (by have := six_le n; omega)
      _ = _ := (pow_succ _ _).symm
  calc P.unit m κ = P.c * lg m ^ P.e * (κ + 1) := rfl
    _ ≤ L n ^ P.c * L n ^ P.e * L n ^ (a + 1) := by gcongr
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1

/-- Two powers and a constant in one. -/
theorem mul_pow_le {n x y c a b : ℕ} (h : x ≤ L n ^ a) (h' : y ≤ L n ^ b) : c * x * y ≤ L n ^ (c + a + b) := by
  rw [pow_add, pow_add]; exact Nat.mul_le_mul (Nat.mul_le_mul (const_le n c) h) h'

attribute [irreducible] L

end RangeLIS.Curve.Text
