import RangeLIS.Short.ClaimsRoot

/-!
# Short proof, composition 2: the numbers of thm:below

**Paper:** `thm:below`, `sec:limits`.

`g = ⌈n^c⌉`, `h = ⌈2/c⌉` for `0 < c ≤ 1/16` and `n^(3c) ≤ S ≤ √n`: **`sizes_below`**: the sizes eq:sizes for all large `n`; `askN_le`: `⌈√(n/S)⌉ + g⁴ R ≤ 32 (√(n/S) + n^(4c) n/S²)`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open DynLIS.CubeOuter (lg)
open RangeLIS.Curve.Above (aboveR aboveQ Q_le)

/-- `g = ⌈n^c⌉`. -/
noncomputable def gOf (c : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ c⌉₊
/-- `h = ⌈2/c⌉`. -/
noncomputable def hOf (c : ℝ) : ℕ := ⌈2 / c⌉₊

/-- A power of the logarithm is less than any power of `n`, for large `n`. -/
theorem lg_small (k C : ℕ) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (C : ℝ) * (lg n : ℝ) ^ k ≤ (n : ℝ) ^ η := by
  obtain ⟨q, hq⟩ := exists_nat_gt (2 / η)
  have q0 : 0 < q := by
    have : (0 : ℝ) < q := (div_pos two_pos hη).trans hq
    exact_mod_cast this
  have q1 : (0 : ℝ) < q := by exact_mod_cast q0
  have hq' : 1 / (q : ℝ) ≤ η / 2 := by
    rw [div_le_div_iff₀ q1 two_pos]; have := (div_lt_iff₀ hη).1 hq; linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C * (4 + 2 * (q * k) : ℝ) ^ k := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨m, hm⟩ := exists_nat_ge ((A + 1) ^ (2 / η))
  refine ⟨max m 1, fun n hn => ?_⟩
  have n1 : 1 ≤ n := (le_max_right _ _).trans hn
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have a : A ≤ (n : ℝ) ^ (η / 2) := by
    have h1 : (A + 1) ^ (2 / η) ≤ n := hm.trans (by exact_mod_cast (le_max_left m 1).trans hn)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ η / 2)
    rw [← Real.rpow_mul (by linarith), show 2 / η * (η / 2) = 1 by field_simp, Real.rpow_one] at h2
    linarith
  calc (C : ℝ) * (lg n : ℝ) ^ k ≤ C * ((4 + 2 * (q * k) : ℝ) ^ k * (n : ℝ) ^ (1 / q : ℝ)) := mul_le_mul_of_nonneg_left (BelowHalf.Scale.lg_pow n1 k q q0) (Nat.cast_nonneg _)
    _ = A * (n : ℝ) ^ (1 / q : ℝ) := by rw [hA]; ring
    _ ≤ (n : ℝ) ^ (η / 2) * (n : ℝ) ^ (η / 2) := mul_le_mul a (Real.rpow_le_rpow_of_exponent_le n1' hq') (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by linarith)]; ring_nf

variable {c : ℝ}

theorem gOf_ge (c : ℝ) (n : ℕ) : (n : ℝ) ^ c ≤ gOf c n := Nat.le_ceil _
theorem gOf_le (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) : (gOf c n : ℝ) ≤ 2 * (n : ℝ) ^ c := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ c := Real.one_le_rpow (by exact_mod_cast hn) hc.le
  have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ c)).le
  unfold gOf; linarith

/-- `R ≤ 2 n / S²`. -/
theorem R_le {n S : ℕ} (hS : 1 ≤ S) (h : S ^ 2 ≤ n) : (aboveR n S : ℝ) ≤ 2 * ((n : ℝ) / (S : ℝ) ^ 2) := by
  have s0 : (0 : ℝ) < (S : ℝ) ^ 2 := by have : (0 : ℝ) < S := by exact_mod_cast hS
                                        positivity
  have h1 : (1 : ℝ) ≤ (n : ℝ) / (S : ℝ) ^ 2 := (one_le_div s0).2 (by exact_mod_cast h)
  have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ (n : ℝ) / (S : ℝ) ^ 2)).le
  unfold aboveR; linarith

theorem askN_le (hc : 0 < c) {n S : ℕ} (hS : 1 ≤ S) (h : S ^ 2 ≤ n) : (askN (gOf c n) n S : ℝ) ≤ 32 * (√((n : ℝ) / S) + (n : ℝ) ^ (4 * c) * ((n : ℝ) / (S : ℝ) ^ 2)) := by
  have n1 : 1 ≤ n := (Nat.pow_pos hS).trans_le h
  have q := (Q_le hS ((Nat.le_self_pow two_ne_zero S).trans h)).1
  have r := R_le hS h
  have g4 : (gOf c n : ℝ) ^ 4 ≤ 16 * (n : ℝ) ^ (4 * c) := by
    calc _ ≤ (2 * (n : ℝ) ^ c) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) (gOf_le hc n1) 4
      _ = 16 * ((n : ℝ) ^ c) ^ 4 := by ring
      _ = _ := by rw [← Real.rpow_natCast ((n : ℝ) ^ c), ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 2; push_cast; ring
  have p : (gOf c n : ℝ) ^ 4 * aboveR n S ≤ 16 * (n : ℝ) ^ (4 * c) * (2 * ((n : ℝ) / (S : ℝ) ^ 2)) := mul_le_mul g4 r (Nat.cast_nonneg _) (by positivity)
  have e : (askN (gOf c n) n S : ℝ) = aboveQ n S + (gOf c n : ℝ) ^ 4 * aboveR n S := by unfold askN; push_cast; ring
  have s0 := Real.sqrt_nonneg ((n : ℝ) / S)
  rw [e]; linarith

/-- `n^(4c) n/S² ≤ n` for `S ≥ n^(3c)`. -/
theorem second_le (hc : 0 < c) {n S : ℕ} (hn : 1 ≤ n) (h : (n : ℝ) ^ (3 * c) ≤ S) : (n : ℝ) ^ (4 * c) * ((n : ℝ) / (S : ℝ) ^ 2) ≤ n := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n : ℝ) ^ (3 * c) := by positivity
  have s2 : (n : ℝ) ^ (4 * c) ≤ (S : ℝ) ^ 2 := by
    calc (n : ℝ) ^ (4 * c) ≤ (n : ℝ) ^ (3 * c * 2) := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
      _ = ((n : ℝ) ^ (3 * c)) ^ 2 := by rw [Real.rpow_mul (by linarith)]; norm_num
      _ ≤ _ := pow_le_pow_left₀ p.le h 2
  have s0 : 0 < (S : ℝ) ^ 2 := pow_pos (p.trans_le h) 2
  calc _ = (n : ℝ) ^ (4 * c) / (S : ℝ) ^ 2 * n := by ring
    _ ≤ 1 * n := mul_le_mul_of_nonneg_right ((div_le_one s0).2 s2) (by linarith)
    _ = n := one_mul _

/-- **The sizes for large `n`.** -/
theorem sizes_below (hc : 0 < c) : ∃ n₀ : ℕ, ∀ n S : ℕ, n₀ ≤ n → (n : ℝ) ^ (3 * c) ≤ S → S ^ 2 ≤ n → Sizes (gOf c n) (hOf c) n S := by
  obtain ⟨n₁, h1⟩ := lg_small 0 16 hc
  obtain ⟨n₂, h2⟩ := lg_small 6 (4 * (256 * 7 ^ 6)) hc
  obtain ⟨n₃, h3⟩ := lg_small 0 (2 ^ hOf c) one_pos
  refine ⟨max (max n₁ n₂) (max n₃ 1), fun n S hn hS hS2 => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast a4
  have n0 : (0 : ℝ) < n := by linarith
  have G := gOf_ge c n
  refine ⟨?_, ?_, hS2, ?_⟩
  · have := h1 n a1
    rw [pow_zero, mul_one] at this
    exact_mod_cast this.trans G
  · have b : (Curve.Sample.bins n : ℝ) ≤ 256 * 7 ^ 6 * (lg n : ℝ) ^ 6 := by
      have : Curve.Sample.bins n ≤ 256 * (7 * lg n) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Curve.Rates.bits_le n) 6)
      calc (Curve.Sample.bins n : ℝ) ≤ ((256 * (7 * lg n) ^ 6 : ℕ) : ℝ) := Nat.cast_le.2 this
        _ = _ := by push_cast; ring
    have g2 : (gOf c n : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (2 * c) := by
      calc _ ≤ (2 * (n : ℝ) ^ c) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (gOf_le hc a4) 2
        _ = 4 * ((n : ℝ) ^ c) ^ 2 := by ring
        _ = _ := by rw [← Real.rpow_natCast ((n : ℝ) ^ c), ← Real.rpow_mul n0.le]; congr 2; push_cast; ring
    have h := h2 n a2
    rw [show ((4 * (256 * 7 ^ 6) : ℕ) : ℝ) = 4 * (256 * 7 ^ 6) by norm_num] at h
    have : ((Curve.Sample.bins n * gOf c n ^ 2 : ℕ) : ℝ) ≤ S := by
      push_cast
      calc _ ≤ 256 * 7 ^ 6 * (lg n : ℝ) ^ 6 * (4 * (n : ℝ) ^ (2 * c)) := mul_le_mul b g2 (by positivity) (by positivity)
        _ = 4 * (256 * 7 ^ 6) * (lg n : ℝ) ^ 6 * (n : ℝ) ^ (2 * c) := by ring
        _ ≤ (n : ℝ) ^ c * (n : ℝ) ^ (2 * c) := mul_le_mul_of_nonneg_right h (by positivity)
        _ = (n : ℝ) ^ (3 * c) := by rw [← Real.rpow_add n0]; ring_nf
        _ ≤ S := hS
    exact_mod_cast this
  · have h := h3 n a3
    rw [pow_zero, mul_one, Real.rpow_one] at h
    push_cast at h
    have : ((n * 2 ^ hOf c : ℕ) : ℝ) ≤ ((gOf c n ^ hOf c : ℕ) : ℝ) := by
      push_cast
      calc (n : ℝ) * 2 ^ hOf c ≤ n * n := mul_le_mul_of_nonneg_left h n0.le
        _ = (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
        _ ≤ (n : ℝ) ^ (c * hOf c) := Real.rpow_le_rpow_of_exponent_le n1 (by
            have := (div_le_iff₀ hc).1 (Nat.le_ceil (2 / c)); unfold hOf; linarith)
        _ = ((n : ℝ) ^ c) ^ hOf c := by rw [Real.rpow_mul n0.le, Real.rpow_natCast]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) G _
    exact_mod_cast this

end RangeLIS.Short
