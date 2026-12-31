import RangeLIS.Machine.CubeFinalLim
import RangeLIS.CubeOuter.SizeMade

/-!
# Half a word is long enough for the numbers inside a block

The conditions inside a block (`CubeSpot.lean`) compare a polynomial with `2 ^ (L / 2)`, not with `lim`. `Wide.far`: `lim` is at most the square of `2 ^ (L / 2)`, so half of the exponents of `Wide` are left:
`2 ^ 350 (q + 1) ^ 5 (n + B + 3) ^ 30`. `far_room`, `far_walk`: the two polynomials of `Ground` are at most `2 ^ 152 (n + B + 3) ^ 16` and `2 ^ 40 (q + 1) (n + B + 3) ^ 3`, for the parameters of the program,
`T = side (n + 3)`, blocks of `T ^ 2` cells, `repetitions (n + 3) q`. So the constants of `Wide` are large enough here.

Only arithmetic. Nothing here says that some number does not fit; `Wide` does not say it either (`CubeFinalGround.lean`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeFinal

open DynLIS.CubeOuter (side)
open DirectLIS (repetitions)

variable {σ : Setting} {n B q : ℕ}

theorem Wide.far {k i j m : ℕ} (w : Wide σ n B q) (h : m ≤ 2 ^ k * ((q + 1) ^ i * (n + B + 3) ^ j)) (hk : k ≤ 350 := by norm_num) (hi : i ≤ 5 := by norm_num) (hj : j ≤ 30 := by norm_num) :
    m ≤ 2 ^ (σ.L / 2) := by
  have a : m ≤ 2 ^ 350 * ((q + 1) ^ 5 * (n + B + 3) ^ 30) :=
    h.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hk) (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hi) (Nat.pow_le_pow_right (by omega) hj)))
  refine a.trans ((Nat.pow_le_pow_iff_left two_ne_zero).1 ?_)
  have e : (2 ^ 350 * ((q + 1) ^ 5 * (n + B + 3) ^ 30)) ^ 2 = 2 ^ 700 * ((q + 1) ^ 10 * (n + B + 3) ^ 60) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [e, ← pow_mul]
  have l : σ.lim ≤ 2 ^ (σ.L - 1) := (Nat.le_mul_of_pos_right _ (by positivity)).trans w.slow.lim
  exact w.big.trans (l.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- The parameters. -/
theorem sizes (n B : ℕ) : 5 ≤ side (n + 3) ∧ side (n + 3) ≤ side (n + 3) ^ 2 ∧ side (n + 3) ^ 2 ≤ 25 * (n + B + 3) := by
  have := DynLIS.CubeOuter.O8.side_sq (n := n + 3) (by omega)
  exact ⟨DynLIS.CubeOuter.O8.side_five _, Nat.le_self_pow (by norm_num) _, by omega⟩

/-- **The numbers of an operation of a block**; `w` is the number that the block is told. -/
theorem far_room {T w : ℕ} (hT : T ≤ 25 * (n + B + 3)) (hw : w + 1 ≤ 32 * (n + B + 3)) :
    2 ^ 20 * (DynLIS.CubeOuter.Words.innerBound w + 1) ^ 4 * (DynLIS.CubeOuter.Words.sumBound w T + 1) ≤ ((2 ^ 152 * ((q + 1) ^ 0 * (n + B + 3) ^ 16) : ℕ) : ℤ) := by
  have g := DynLIS.CubeOuter.Words.sum_le w T
  rw [DynLIS.CubeOuter.Words.inner_eq]
  have T' : (T : ℤ) ≤ 25 * ((n + B + 3 : ℕ) : ℤ) := by exact_mod_cast hT
  have w' : (w : ℤ) + 1 ≤ 32 * ((n + B + 3 : ℕ) : ℤ) := by exact_mod_cast hw
  have s1 : (1 : ℤ) ≤ ((n + B + 3 : ℕ) : ℤ) := by push_cast; omega
  rw [pow_zero, one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  generalize ((n + B + 3 : ℕ) : ℤ) = s at *
  have cube : ((w : ℤ) + 1) ^ 3 ≤ (32 * s) ^ 3 := pow_le_pow_left₀ (by positivity) w' 3
  have s3 : 1 ≤ s ^ 3 := one_le_pow₀ s1
  have s4 : 1 ≤ s ^ 4 := one_le_pow₀ s1
  have a : 280 * ((w : ℤ) + 1) ^ 3 + 1 ≤ 2 ^ 25 * s ^ 3 := by nlinarith
  have b : DynLIS.CubeOuter.Words.sumBound w T + 1 ≤ 2 ^ 32 * s ^ 4 := by
    have c : 1128 * ((T : ℤ) + 1) * ((w : ℤ) + 1) ^ 3 ≤ 1128 * (26 * s) * (32 * s) ^ 3 := mul_le_mul (by linarith) cube (by positivity) (by positivity)
    have d : 1128 * (26 * s) * (32 * s) ^ 3 = 1128 * 26 * 32 ^ 3 * s ^ 4 := by ring
    linarith
  have b0 : 0 ≤ DynLIS.CubeOuter.Words.sumBound w T + 1 := by
    have : 0 ≤ DynLIS.CubeOuter.Words.sumBound w T := DynLIS.CubeBlock.K9.grown_pos
    omega
  calc _ ≤ 2 ^ 20 * (2 ^ 25 * s ^ 3) ^ 4 * (2 ^ 32 * s ^ 4) := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 4) (by norm_num)) b b0 (by positivity)
    _ = 2 ^ 152 * s ^ 16 := by ring

/-- **The repetitions, and the length of a walk.** -/
theorem far_walk (B : ℕ) (hq : 1 ≤ q) {M : ℕ} (hM : M ≤ 25 * (n + B + 3)) :
    2 ^ 20 * ((repetitions (n + 3) q + 1) * (2 * M * (Nat.log 2 M + 1) + 1)) ≤ 2 ^ 40 * ((q + 1) ^ 1 * (n + B + 3) ^ 3) := by
  have r : repetitions (n + 3) q + 1 ≤ 64 * ((q + 1) * (n + B + 3)) := by
    have l : Nat.log 2 (n + 3) < n + 3 := Nat.log_lt_self 2 (by omega)
    unfold repetitions
    have : (Nat.log 2 (n + 3) + 1) * q ≤ (n + B + 3) * (q + 1) := Nat.mul_le_mul (by omega) (by omega)
    have pos : 0 < (n + B + 3) * (q + 1) := by positivity
    rw [Nat.mul_comm (q + 1)]; omega
  have l : Nat.log 2 M + 1 ≤ 25 * (n + B + 3) := by
    have := Nat.log_le_self 2 M
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp; omega
    · have := Nat.log_lt_self 2 h.ne'; omega
  have s1 : 1 ≤ n + B + 3 := by omega
  generalize n + B + 3 = s at *
  have m : 2 * M * (Nat.log 2 M + 1) + 1 ≤ 2 ^ 11 * s ^ 2 := by
    have a := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hM) l
    have b : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ s1
    have c : 2 * (25 * s) * (25 * s) = 1250 * s ^ 2 := by ring
    omega
  calc _ ≤ 2 ^ 20 * (64 * ((q + 1) * s) * (2 ^ 11 * s ^ 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul r m)
    _ = 2 ^ 37 * ((q + 1) ^ 1 * s ^ 3) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)

end RangeLIS.Machine.CubeFinal
