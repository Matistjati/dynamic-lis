import RangeLIS.PaperText.FDefs

/-!
# The numbers of a section of an earlier version of the text (sizes), a section of an earlier version of the text (pairs) and a section of an earlier version of the text (table of the costs, choice of the sizes)
-/

namespace RangeLIS.PaperText.Below

/-- **Equation (sizes)**: "`S = RG, E = RS, H = G²`, and `n ≤ RS² = R³G²`", with `R ≥ 2` and "`G ≥ R³`". -/
structure Sizes (n R G S E H : ℕ) : Prop where
  two : 2 ≤ R
  big : R ^ 3 ≤ G
  hS : S = R * G
  hE : E = R * S
  hH : H = G ^ 2
  hn : n ≤ R * S ^ 2

variable {n R G S E H : ℕ}

/-- "`G ≥ R³`, which gives `E ≤ H` and `R⁴ ≤ S`"; "`G ≤ S/2`"; `RS² = R³G² = R³H = ES`; "`E ≤ S²`" (a section of an earlier version of the text, leaves);
`R³ ≤ S`, so the pivots of a layer can be the sources of a route. -/
theorem Sizes.basic (h : Sizes n R G S E H) : E ≤ H ∧ R ^ 4 ≤ S ∧ 2 * G ≤ S ∧ R * S ^ 2 = R ^ 3 * G ^ 2 ∧
    n ≤ R ^ 3 * H ∧ n ≤ E * S ∧ S ^ 2 + E ≤ 2 * S ^ 2 ∧ R ^ 3 ≤ S ∧ 1 ≤ G := by
  obtain ⟨h1, h2, rfl, rfl, rfl, h6⟩ := h
  have g1 : 1 ≤ G := le_trans (Nat.one_le_pow _ _ (by omega)) h2
  have r3 : R ^ 2 ≤ R ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have k1 : R * (R * G) ≤ G ^ 2 := by
    calc R * (R * G) = R ^ 2 * G := by ring
      _ ≤ G * G := Nat.mul_le_mul_right _ (r3.trans h2)
      _ = G ^ 2 := by ring
  have k2 : R ^ 4 ≤ R * G := by
    calc R ^ 4 = R * R ^ 3 := by ring
      _ ≤ R * G := Nat.mul_le_mul_left _ h2
  have k3 : R * (R * G) ^ 2 = R ^ 3 * G ^ 2 := by ring
  have k4 : R * (R * G) ≤ (R * G) ^ 2 := by
    calc R * (R * G) ≤ (R * G) * (R * G) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ g1)
      _ = (R * G) ^ 2 := by ring
  refine ⟨k1, k2, Nat.mul_le_mul_right _ h1, k3, k3 ▸ h6, h6.trans (le_of_eq (by ring)), by omega,
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 4)).trans k2, g1⟩

/-- **Equation (pairs)**: "`S + R³·R + R²·R² = O(S + R⁴) = O(S)`". -/
theorem eq_pairs (h : Sizes n R G S E H) : S + R ^ 3 * R + R ^ 2 * R ^ 2 ≤ 3 * S ∧ 14 * R ^ 4 ≤ 14 * S := by
  have := h.basic.2.1
  have e1 : R ^ 3 * R = R ^ 4 := by ring
  have e2 : R ^ 2 * R ^ 2 = R ^ 4 := by ring
  rw [e1, e2]; omega

/-- **The table of the costs** (a section of an earlier version of the text), each entry without division: `S²/S = S`, `HR/G = S`, `n/E ≤ S`, `n/H ≤ R³`,
`RG = S`; and "`Save` takes `HR² = S²` for all" low rectangles, "`n/S² ≤ R`" terms. -/
theorem cost_table (h : Sizes n R G S E H) : H * R = G * S ∧ n ≤ E * S ∧ n ≤ R ^ 3 * H ∧ R * G = S ∧
    H * R ^ 2 = S ^ 2 ∧ n ≤ R * S ^ 2 := by
  have b := h.basic
  obtain ⟨-, -, rfl, rfl, rfl, h6⟩ := h
  exact ⟨by ring, b.2.2.2.2.2.1, b.2.2.2.2.1, rfl, by ring, h6⟩

/-- "We take `G = R³`, and `R` is the least power of two with `R ≥ 2` and `R³G² = R⁹ ≥ n`." -/
theorem sizes_of_R (h1 : 2 ≤ R) (h2 : n ≤ R ^ 9) : Sizes n R (R ^ 3) (R ^ 4) (R ^ 5) (R ^ 6) where
  two := h1
  big := le_rfl
  hS := by ring
  hE := by ring
  hH := by ring
  hn := h2.trans (le_of_eq (by ring))

/-- "So `R ≤ 2n^{1/9}` … and `S = R⁴ ≤ 16 n^{4/9}`", "`n ≤ RS² = R⁹ ≤ 2⁹n`". -/
theorem cost_S (hn : 1 ≤ n) (hR : ∃ j, 1 ≤ j ∧ R = 2 ^ j)
    (hmin : ∀ j, 1 ≤ j → n ≤ (2 ^ j) ^ 9 → R ≤ 2 ^ j) :
    R ^ 9 ≤ 2 ^ 9 * n ∧ (R : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 9 : ℝ) ∧ ((R ^ 4 : ℕ) : ℝ) ≤ 16 * (n : ℝ) ^ (4 / 9 : ℝ) := by
  obtain ⟨j, hj, rfl⟩ := hR
  have h1 : (2 ^ j) ^ 9 ≤ 2 ^ 9 * n := by
    rcases hj.eq_or_lt with rfl | hj2
    · omega
    · by_contra hc
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h2 : n ≤ (2 ^ i) ^ 9 := by
        have e : (2 ^ (i + 1)) ^ 9 = 2 ^ 9 * (2 ^ i) ^ 9 := by ring
        rw [e] at hc
        have := Nat.lt_of_mul_lt_mul_left (not_le.1 hc)
        omega
      have h3 := hmin i (by omega) h2
      have h4 : 2 ^ i < 2 ^ (i + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
  refine ⟨h1, ?_⟩
  set r : ℝ := ((2 ^ j : ℕ) : ℝ)
  have hr : 0 ≤ r := by positivity
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have h1' : r ^ 9 ≤ 2 ^ 9 * (n : ℝ) := by simp only [r]; exact_mod_cast h1
  have e1 : ((n : ℝ) ^ (1 / 9 : ℝ)) ^ 9 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have h2 : r ≤ 2 * (n : ℝ) ^ (1 / 9 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 9) (by norm_num) (by positivity) ?_
    rw [mul_pow, e1]; exact h1'
  refine ⟨h2, ?_⟩
  have e2 : (n : ℝ) ^ (4 / 9 : ℝ) = ((n : ℝ) ^ (1 / 9 : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  rw [e2]
  calc (((2 ^ j) ^ 4 : ℕ) : ℝ) = r ^ 4 := by simp [r]
    _ ≤ (2 * (n : ℝ) ^ (1 / 9 : ℝ)) ^ 4 := pow_le_pow_left₀ hr h2 4
    _ = 16 * ((n : ℝ) ^ (1 / 9 : ℝ)) ^ 4 := by ring

/-- "**The choice of the sizes.**  … `Save` takes `H·n/S²` time after every `G` events, and a query in a low rectangle
`G·n/S²`.  If both are at most `S` for each operation, then `H(n/S²)² ≤ S²`.  A layer with `n/H` pivots needs
`(n/H)(n/S²) ≤ S`.  The product of the two inequalities is `n⁴ ≤ S⁹`." -/
theorem choice_of_sizes {n S H G : ℝ} (hn : 0 < n) (hS : 0 < S) (hH : 0 < H) (hG : 0 < G)
    (h1 : H * (n / S ^ 2) / G ≤ S) (h2 : G * (n / S ^ 2) ≤ S) (h3 : n / H * (n / S ^ 2) ≤ S) :
    H * (n / S ^ 2) ^ 2 ≤ S ^ 2 ∧ n ^ 4 ≤ S ^ 9 := by
  have k1 : H * (n / S ^ 2) ^ 2 ≤ S ^ 2 := by
    calc H * (n / S ^ 2) ^ 2 = H * (n / S ^ 2) / G * (G * (n / S ^ 2)) := by field_simp
      _ ≤ S * S := mul_le_mul h1 h2 (by positivity) hS.le
      _ = S ^ 2 := by ring
  refine ⟨k1, ?_⟩
  have k2 : n ^ 4 / S ^ 6 ≤ S ^ 3 := by
    calc n ^ 4 / S ^ 6 = H * (n / S ^ 2) ^ 2 * (n / H * (n / S ^ 2)) := by field_simp
      _ ≤ S ^ 2 * S := mul_le_mul k1 h3 (by positivity) (by positivity)
      _ = S ^ 3 := by ring
  rw [div_le_iff₀ (by positivity)] at k2
  calc n ^ 4 ≤ S ^ 3 * S ^ 6 := k2
    _ = S ^ 9 := by ring

/-- "a high rectangle of the outer level needs `256H ≤ n ≤ R⁹`, so `R ≥ 8` and `n ≥ 2²⁶`", for `H = G² = R⁶` and `R` a
power of two. -/
theorem least_n (hR : ∃ j, R = 2 ^ j) (h1 : 256 * R ^ 6 ≤ n) (h2 : n ≤ R ^ 9) : 8 ≤ R ∧ 2 ^ 26 ≤ n := by
  obtain ⟨j, rfl⟩ := hR
  have h3 : 3 ≤ j := by
    by_contra hc
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num at h1 h2 <;> omega
  have h4 : 2 ^ 3 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) h3
  have h5 : (2 ^ 3) ^ 6 ≤ (2 ^ j) ^ 6 := Nat.pow_le_pow_left h4 6
  refine ⟨h4, le_trans ?_ h1⟩
  calc 2 ^ 26 = 256 * (2 ^ 3) ^ 6 := by norm_num
    _ ≤ 256 * (2 ^ j) ^ 6 := Nat.mul_le_mul_left _ h5

/-- The least case: `n = 2²⁶`, `R = 8`; and `n = 512`, `R = 2`. -/
example : Sizes (2 ^ 26) 8 512 4096 32768 262144 := by constructor <;> norm_num
example : Sizes 512 2 8 16 32 64 := by constructor <;> norm_num

end RangeLIS.PaperText.Below
