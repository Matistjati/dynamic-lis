module

public import RangeLIS.CubeOuter.Blocks

/-!
# What the bounds of the chain are for `T = side n`, `M = T²`, and `O(log n)` repetitions

`ChainGood` bounds the steps by a price at `N + M + B + 3`, times powers of `R + 1`, times `N + M` (preprocessing) or `s (T + N / M + M / T + 1)`
(all of `s` assignments). Here `n = N + 3`, `T = side n`, `M = T²`, `R = repetitions n q`. Then `M ≤ 25 n`, `T³ > n`, so the last factor is at
most `4 T`; and `R + 1 ≤ 33 q lg (n + B)`. So both bounds are one price at `n + B`, `mainPrice`, times `n` and `s T`. The power of the logarithm
in `mainPrice` is that of the chain plus 2; it does not depend on the number of assignments or on the error.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O8

open DirectLIS CubeOuter

theorem lg_pos (n : ℕ) : 1 ≤ lg n := by unfold lg; omega

/-- A factor 32 adds 5 to the logarithm. -/
theorem lg_wide {m n : ℕ} (h : m ≤ 32 * n) : lg m ≤ 6 * lg n := by
  have a : m + 2 ≤ (n + 2) * 2 ^ 5 := by omega
  have b : Nat.log 2 (m + 2) ≤ Nat.log 2 (n + 2) + 5 := by
    refine (Nat.log_mono_right a).trans (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul, ← mul_assoc]
    repeat rw [Nat.log_mul_base (by decide) (by positivity)]
  unfold lg
  omega

theorem side_five (n : ℕ) : 5 ≤ side n := le_max_left _ _

/-- `n < T³`. -/
theorem side_cube (n : ℕ) : n < side n ^ 3 := by
  let g := Nat.findGreatest (fun t => t ^ 3 ≤ n) n
  have big : n < (g + 1) ^ 3 := by
    by_contra h
    have le : g + 1 ≤ n := (Nat.le_self_pow (by decide) _).trans (not_lt.mp h)
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self g) le (not_lt.mp h)
  exact big.trans_le (Nat.pow_le_pow_left (le_max_right _ _) 3)

/-- `T³ ≤ 42 n`. -/
theorem side_cube_le {n : ℕ} (h : 3 ≤ n) : side n ^ 3 ≤ 42 * n := by
  let g := Nat.findGreatest (fun t => t ^ 3 ≤ n) n
  have low : g ^ 3 ≤ n := Nat.findGreatest_spec (P := fun t => t ^ 3 ≤ n) (Nat.zero_le n) (by simp)
  change max 5 (g + 1) ^ 3 ≤ _
  rcases le_total (g + 1) 5 with k | k
  · rw [max_eq_left k]; omega
  · rw [max_eq_right k]
    have : (g + 1) ^ 3 ≤ (2 * g) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [mul_pow] at this
    omega

/-- `M = T² ≤ 25 n`. -/
theorem side_sq {n : ℕ} (h : 3 ≤ n) : side n ^ 2 ≤ 25 * n := by
  have a := side_cube_le h
  have b := side_five n
  have c : 5 * side n ^ 2 ≤ side n ^ 3 := by rw [pow_succ _ 2, mul_comm]; exact Nat.mul_le_mul_left _ b
  omega

/-- The blocks, the cells of a block and one more: together `4 T`. -/
theorem side_sum {N n : ℕ} (h : N ≤ n) : side n + N / side n ^ 2 + side n ^ 2 / side n + 1 ≤ 4 * side n := by
  have five := side_five n
  have a : N / side n ^ 2 ≤ side n := by
    refine Nat.div_le_of_le_mul ?_
    rw [← pow_succ]
    exact h.trans (side_cube n).le
  have b : side n ^ 2 / side n = side n := by rw [sq]; exact Nat.mul_div_cancel _ (by omega)
  omega

/-- The number of repetitions is `O(log n)`. -/
theorem reps_le {n m q : ℕ} (h : n ≤ m) (hq : 1 ≤ q) : repetitions n q + 1 ≤ 33 * q * lg m := by
  have a : Nat.log 2 n + 1 ≤ lg m := by
    unfold lg
    have := Nat.log_mono_right (b := 2) (show n ≤ m + 2 by omega)
    omega
  have b : (Nat.log 2 n + 1) * q ≤ lg m * q := Nat.mul_le_mul_right _ a
  have d : 1 ≤ lg m * q := Nat.mul_pos (lg_pos m) hq
  unfold repetitions
  calc 32 * ((Nat.log 2 n + 1) * q) + 1 ≤ 33 * (lg m * q) := by omega
    _ = 33 * q * lg m := by ring

/-- The price of the whole algorithm: `P` and `c` are those of the chain, `q` is the factor in the number of repetitions. -/
def mainPrice (P : Price) (c q : ℕ) : Price := ⟨26 * (P.c * 6 ^ P.e * (33 * q) ^ 2 * (c + 1)), P.e + 2⟩

section

variable (P : Price) (c : ℕ) {q N n B : ℕ}

theorem unit_wide (hn : 3 ≤ n) : P.unit (n + side n ^ 2 + B) 0 ≤ P.c * 6 ^ P.e * lg (n + B) ^ P.e := by
  have a := side_sq hn
  have b : lg (n + side n ^ 2 + B) ≤ 6 * lg (n + B) := lg_wide (by omega)
  unfold Price.unit
  calc P.c * lg (n + side n ^ 2 + B) ^ P.e * (0 + 1) ≤ P.c * (6 * lg (n + B)) ^ P.e * (0 + 1) := by gcongr
    _ = _ := by rw [mul_pow]; ring

theorem prep_le (hn : 3 ≤ n) (hN : N ≤ n) (hq : 1 ≤ q) :
    P.unit (n + side n ^ 2 + B) 0 * (repetitions n q + 1) * (c + 1) * (N + side n ^ 2) ≤ (mainPrice P c q).unit (n + B) 0 * n := by
  have u := unit_wide P (B := B) hn
  have r := reps_le (Nat.le_add_right n B) hq
  have m : N + side n ^ 2 ≤ 26 * n := by have := side_sq hn; omega
  have l := lg_pos (n + B)
  set L := lg (n + B)
  have one : 1 ≤ 33 * q * L := Nat.mul_pos (by omega) l
  calc _ ≤ P.c * 6 ^ P.e * L ^ P.e * (33 * q * L) * (c + 1) * (26 * n) := by gcongr
    _ ≤ P.c * 6 ^ P.e * L ^ P.e * ((33 * q * L) * (33 * q * L)) * (c + 1) * (26 * n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ one)))
    _ = _ := by unfold mainPrice Price.unit; ring

theorem steps_le (hn : 3 ≤ n) (hN : N ≤ n) (hq : 1 ≤ q) (s : ℕ) :
    P.unit (n + side n ^ 2 + B) 0 * (repetitions n q + 1) ^ 2 * (c + 1) *
      (s * (side n + N / side n ^ 2 + side n ^ 2 / side n + 1)) ≤ (mainPrice P c q).unit (n + B) 0 * (s * side n) := by
  have u := unit_wide P (B := B) hn
  have r := reps_le (Nat.le_add_right n B) hq
  have m := side_sum hN
  set L := lg (n + B)
  calc _ ≤ P.c * 6 ^ P.e * L ^ P.e * (33 * q * L) ^ 2 * (c + 1) * (s * (4 * side n)) := by gcongr
    _ = 4 * (P.c * 6 ^ P.e * L ^ P.e * (33 * q * L) ^ 2 * (c + 1) * (s * side n)) := by ring
    _ ≤ 26 * (P.c * 6 ^ P.e * L ^ P.e * (33 * q * L) ^ 2 * (c + 1) * (s * side n)) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by unfold mainPrice Price.unit; ring

end

/-- A random word has at most `log n + 17` bits. -/
theorem width_le {n : ℕ} (hn : 3 ≤ n) : Shared.width (side n) (side n ^ 2) ≤ Nat.log 2 n + 17 := by
  refine Nat.clog_le_of_le_pow ?_
  have p : 2 ^ Nat.log 2 (side n ^ 2) ≤ side n ^ 2 := Nat.pow_log_le_self _ (pow_pos (by have := side_five n; omega) 2).ne'
  have t := side_cube_le hn
  have l : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  calc 800 * (side n * 2 ^ Nat.log 2 (side n ^ 2)) ≤ 800 * (side n * side n ^ 2) := by gcongr
    _ = 800 * side n ^ 3 := by ring
    _ ≤ 2 ^ (Nat.log 2 n + 1) * 2 ^ 16 := by omega
    _ = 2 ^ (Nat.log 2 n + 17) := by rw [← pow_add]

end DynLIS.CubeOuter.O8
