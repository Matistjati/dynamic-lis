import RangeLIS.Short.ShortUniformCurve
import RangeLIS.Short.ShortSizeCurve

/-!
# Short proof, sizes 27: the program that computes its numbers, with a statement about its constants

`low_run_with`, `curve_run_with`: `low_run` and `curve_run` of `ShortUniformAbove`, `ShortUniformCurve`, with the same proofs, for `BelowWith O Extra` in place of `BelowText O`: the same constants that give the bounds also satisfy `Extra`.  The size theorem needs this.  With `Extra := True` they are sb's statements.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (numBits)
open RangeLIS.PaperText.Below.Trade (Stored tradeText TradeStores)
open RangeLIS.Curve
open RangeLIS.Curve.Top
open RangeLIS.Curve.Above (root_one)
open DynLIS.CubeOuter (lg)

variable {O : Nums → Outer} {N : UConsts}

/-- **thm:below for the chosen structure**, `c = 1/r`, with a statement about its constants. -/
theorem low_run_with {Extra : Extras} (H : BelowWith O Extra) {B : ℝ} (hB : 1 ≤ B) : ∃ (b κB : ℕ), ∀ r : ℕ, 16 ≤ r → ∃ (κ C k n₁ : ℕ) (D : ℝ), (κ : ℝ) ≤ κB * r ∧ 0 ≤ D ∧ Extra B b (1 / r) C k n₁ ∧
    ∀ N : UConsts, N.r = r → N.b = b → N.C = C → N.k = k → n₁ ≤ N.n₀ → ∀ n S : ℕ, 2 ≤ n → N.n₀ ≤ n → (n : ℝ) ^ (3 * (1 / r : ℝ)) ≤ S → S ^ 2 ≤ n →
      SharpBounds (runU O N (setupT N S n).val) (runStores O N (setupT N S n).val) B D (uBits N n S) n (n * Real.logb 2 n ^ κ) (S * Real.logb 2 n ^ κ)
        ((√((n : ℝ) / S) + (n : ℝ) ^ (4 * (1 / r : ℝ)) * ((n : ℝ) / (S : ℝ) ^ 2)) * Real.logb 2 n ^ κ) := by
  obtain ⟨b, κB, hb⟩ := H B hB
  refine ⟨b, κB, fun r hr => ?_⟩
  have r0 : (16 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨κ, C, k, n₁, D, h1, h2, h3, x⟩ := hb (1 / r) (by positivity) (one_div_le_one_div_of_le (by norm_num) r0)
  refine ⟨κ, C, k, n₁, D, h1.trans_eq (by rw [div_div_eq_mul_div, div_one]), h2, x, ?_⟩
  rintro N rfl rfl rfl rfl hN n S hn hn₀ hS hS2
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have S1 : 1 ≤ S := by exact_mod_cast (Real.one_le_rpow n1 (by positivity : 0 ≤ 3 * (1 / (N.r : ℝ)))).trans hS
  obtain ⟨e1, e2⟩ := run_low (O := O) (n₁ := n₁) hn₀ (hN.trans hn₀) hS2 (by omega) S1 (by omega)
  have e3 : uBits N n S = tapeBits N.b n := if_pos hS2
  rw [e1, e2, e3]
  exact (h3 n S hn hS hS2).2

set_option maxHeartbeats 1000000 in
-- two cases with many real exponents
/-- **The structure that is chosen has the bounds of thm:main.** -/
theorem curve_run_with {Extra : Extras} (H : BelowWith O Extra) (a ε B : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hε : 0 < ε) (hB : 1 ≤ B) : ∃ (N : UConsts) (D : ℝ), 1 ≤ N.r ∧ 0 ≤ D ∧ (∃ n₁ ≤ N.n₀, Extra B N.b (1 / N.r) N.C N.k n₁) ∧ (∀ n : ℕ, 2 ≤ n → N.n₀ ≤ n → (n : ℝ) ^ (3 * (1 / N.r : ℝ)) ≤ N.S n ∧ N.S n ≤ n) ∧
    (a ≤ 1 / 2 → ∀ n : ℕ, 2 ≤ n → N.n₀ ≤ n → N.S n ^ 2 ≤ n) ∧ (1 / 2 < a → ∀ n : ℕ, 2 ≤ n → N.n₀ ≤ n → n < N.S n ^ 2) ∧ ∀ n : ℕ, 2 ≤ n →
      SharpBounds (runU O N (curveT N n).val) (runStores O N (curveT N n).val) B D (uBits N n (N.S n)) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε)) := by
  have m0 : 0 < min a (min ε 1) := lt_min ha (lt_min hε one_pos)
  obtain ⟨r, p, s, r16, s0, ps, hd, root, lo, hi⟩ := exponents m0 (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)) ha1
  obtain ⟨d, hd'⟩ : ∃ d : ℝ, d = 1 / r := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd']; have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
                        positivity
  rw [← hd'] at hd root lo hi
  have da : 64 * d ≤ a := hd.trans (min_le_left _ _)
  have de : 64 * d ≤ ε := hd.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨b, κB, low⟩ := low_run_with H hB
  obtain ⟨κ, C, k, n₂, D, -, D0, extra, below⟩ := low r r16
  obtain ⟨q, hq⟩ : ∃ q, q = ⌈B⌉₊ := ⟨_, rfl⟩
  obtain ⟨K, x, κ', D', D0', wide⟩ := sharp_level hB
  rw [← hq] at wide
  obtain ⟨A, A1, hA⟩ := log_absorb (max κ κ') d0
  obtain ⟨n₁, hn₁⟩ := lg_small 0 4 d0
  obtain ⟨N, hN⟩ : ∃ N : UConsts, N = ⟨r, b, C, k, max n₁ n₂, K, x, q, p, s⟩ := ⟨_, rfl⟩
  have below := below N (by rw [hN]) (by rw [hN]) (by rw [hN]) (by rw [hN]) (by rw [hN]; exact le_max_right _ _)
  have Nps : N.p = p ∧ N.s = s ∧ N.r = r := by rw [hN]; exact ⟨rfl, rfl, rfl⟩
  have NS : ∀ n : ℕ, 2 ≤ n → N.n₀ ≤ n → (N.S n : ℝ) ≤ (n : ℝ) ^ (a - d) ∧ (n : ℝ) ^ (a - 3 * d) ≤ N.S n := fun n hn h => by
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have n0 : (0 : ℝ) < n := by linarith
    obtain ⟨h1, h2⟩ := power_bounds (N := N) (by rw [Nps.2.1]; exact s0) (by rw [Nps.1, Nps.2.1]; exact ps) (by omega : 1 ≤ n)
    rw [Nps.1, Nps.2.1] at h1 h2
    have four := hn₁ n ((le_max_left n₁ n₂).trans (by rw [hN] at h; exact h))
    rw [pow_zero, mul_one] at four
    push_cast at four
    refine ⟨h1.trans (Real.rpow_le_rpow_of_exponent_le n1 hi.le), ?_⟩
    have h3 : 4 * (n : ℝ) ^ (a - 3 * d) ≤ 4 * N.S n := by
      calc 4 * (n : ℝ) ^ (a - 3 * d) ≤ (n : ℝ) ^ d * (n : ℝ) ^ (a - 3 * d) := mul_le_mul_of_nonneg_right four (by positivity)
        _ = (n : ℝ) ^ (a - 2 * d) := by rw [← Real.rpow_add n0]; ring_nf
        _ ≤ (n : ℝ) ^ (p / s : ℝ) := Real.rpow_le_rpow_of_exponent_le n1 lo.le
        _ ≤ _ := h2
    linarith
  have sq1 : a ≤ 1 / 2 → ∀ n : ℕ, 2 ≤ n → N.n₀ ≤ n → N.S n ^ 2 ≤ n := fun ca n hn h => by
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have : ((N.S n ^ 2 : ℕ) : ℝ) ≤ n := by
      push_cast
      calc _ ≤ ((n : ℝ) ^ (a - d)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (NS n hn h).1 2
        _ = (n : ℝ) ^ ((a - d) * 2) := by rw [Real.rpow_mul (by linarith), Real.rpow_two]
        _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
        _ = n := Real.rpow_one _
    exact_mod_cast this
  have sq2 : 1 / 2 < a → ∀ n : ℕ, 2 ≤ n → N.n₀ ≤ n → n < N.S n ^ 2 := fun ca n hn h => by
    have n1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have := root ca
    have : (n : ℝ) < ((N.S n ^ 2 : ℕ) : ℝ) := by
      push_cast
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ < (n : ℝ) ^ ((a - 3 * d) * 2) := Real.rpow_lt_rpow_of_exponent_lt n1 (by linarith)
        _ = ((n : ℝ) ^ (a - 3 * d)) ^ 2 := by rw [Real.rpow_mul (by linarith), Real.rpow_two]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (NS n hn h).2 2
    exact_mod_cast this
  have z0 : 0 ≤ scratchK N.n₀ := Nat.cast_nonneg _
  have z1 : 0 ≤ D * (2 * A) := by positivity
  have z2 : 0 ≤ D' * A := by positivity
  refine ⟨N, D * (2 * A) + D' * A + scratchK N.n₀, by omega, by linarith, ⟨n₂, by rw [hN]; exact le_max_right _ _, by rw [hN]; exact extra⟩, fun n hn h => ?_, sq1, sq2, fun n hn => ?_⟩
  · obtain ⟨h1, h2⟩ := NS n hn h
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    rw [Nps.2.2, ← hd']
    refine ⟨(Real.rpow_le_rpow_of_exponent_le n1 (by linarith)).trans h2, ?_⟩
    have : (n : ℝ) ^ (a - d) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
    rw [Real.rpow_one] at this
    exact_mod_cast h1.trans this
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have n0 : (0 : ℝ) < n := by linarith
  have hn1 : 1 ≤ n := by omega
  have L1 : 1 ≤ Real.logb 2 n := (PaperText.E.lg_le_log hn).2
  have L6 : (0 : ℝ) ≤ Real.logb 2 n ^ 6 := by positivity
  have c0 := curve_nonneg ha1
  have cu : 1 - 2 * a ≤ Rates.curve a ∧ (1 - a) / 2 ≤ Rates.curve a := ⟨le_max_left _ _, le_max_right _ _⟩
  have le : ∀ {u v : ℝ}, u ≤ v → (n : ℝ) ^ u ≤ (n : ℝ) ^ v := fun h => Real.rpow_le_rpow_of_exponent_le n1 h
  have x1 : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by simpa using le (by linarith : (1 : ℝ) ≤ 1 + ε)
  have x2 : (1 : ℝ) ≤ (n : ℝ) ^ a := Real.one_le_rpow n1 ha.le
  have x3 : (1 : ℝ) ≤ (n : ℝ) ^ (Rates.curve a + ε) := Real.one_le_rpow n1 (by linarith)
  rw [curveT_val]
  by_cases small : n < N.n₀
  · exact (scratch_run hn1 small B (n1.trans x1) x2 x3).more (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨Sle, Sge⟩ := NS n hn (not_lt.1 small)
  have s1 : (1 : ℝ) ≤ N.S n := (Real.one_le_rpow n1 (by linarith)).trans Sge
  have lk : ∀ {i : ℕ}, i ≤ max κ κ' → Real.logb 2 n ^ i ≤ A * (n : ℝ) ^ d := fun h => (pow_le_pow_right₀ L1 h).trans (hA n hn)
  -- `n^v lg^i ≤ A n^w`
  have trd : ∀ {i : ℕ} {u v w : ℝ}, i ≤ max κ κ' → u ≤ (n : ℝ) ^ v → v + d ≤ w → u * Real.logb 2 n ^ i ≤ A * (n : ℝ) ^ w := fun {i u v w} h hu hv => by
    calc u * Real.logb 2 n ^ i ≤ (n : ℝ) ^ v * (A * (n : ℝ) ^ d) := mul_le_mul hu (lk h) (by positivity) (by positivity)
      _ = A * (n : ℝ) ^ (v + d) := by rw [Real.rpow_add n0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le hv) (by linarith)
  have q1 : √((n : ℝ) / N.S n) ≤ (n : ℝ) ^ ((1 - a + 3 * d) / 2) := by
    calc _ ≤ √((n : ℝ) / (n : ℝ) ^ (a - 3 * d)) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left n0.le (by positivity) Sge)
      _ = √((n : ℝ) ^ (1 - (a - 3 * d))) := by rw [Real.rpow_sub n0 1, Real.rpow_one]
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul n0.le]; ring_nf
  have nn : (n : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).ge
  have A2 : ∀ {y : ℝ}, 0 ≤ y → A * y ≤ 2 * A * y := fun hy => mul_le_mul_of_nonneg_right (by linarith) hy
  rcases le_or_gt a (1 / 2) with ca | ca
  · have bd := below n (N.S n) hn (not_lt.1 small) ((le (by rw [← hd']; linarith)).trans Sge) (sq1 ca n hn (not_lt.1 small))
    rw [← hd'] at bd
    refine SharpBounds.more (D := D * (2 * A)) (sharp_mono bd D0 ((trd (le_max_left _ _) nn (by linarith)).trans (A2 (by positivity))) ((trd (le_max_left _ _) Sle (by linarith)).trans (A2 (by positivity))) ?_) (by linarith) (by linarith) (by linarith) (by linarith)
    have q2 : (n : ℝ) ^ (4 * d) * ((n : ℝ) / (N.S n : ℝ) ^ 2) ≤ (n : ℝ) ^ (1 - 2 * a + 10 * d) := by
      calc _ ≤ (n : ℝ) ^ (4 * d) * ((n : ℝ) / ((n : ℝ) ^ (a - 3 * d)) ^ 2) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left n0.le (by positivity) (pow_le_pow_left₀ (by positivity) Sge 2)) (by positivity)
        _ = (n : ℝ) ^ (4 * d) * (n : ℝ) ^ (1 - (a - 3 * d) * 2) := by rw [Real.rpow_sub n0 1, Real.rpow_one, Real.rpow_mul n0.le (a - 3 * d) 2, Real.rpow_two]
        _ = _ := by rw [← Real.rpow_add n0]; ring_nf
    rw [add_mul]
    exact (add_le_add (trd (w := Rates.curve a + ε) (le_max_left _ _) q1 (by linarith [cu.2])) (trd (w := Rates.curve a + ε) (le_max_left _ _) q2 (by linarith [cu.1]))).trans_eq (by ring)
  · have sq := sq2 ca n hn (not_lt.1 small)
    obtain ⟨e1, e2⟩ := run_high (O := O) (N := N) (not_lt.1 small) sq
    have e3 : uBits N n (N.S n) = numBits q q n := by rw [show q = N.q by rw [hN]]; exact if_neg (not_le.2 sq)
    have e4 : tradeText N.K N.x N.q N.q (N.S n) = tradeText K x q q (N.S n) ∧ TradeStores N.K N.x N.q N.q (N.S n) = TradeStores K x q q (N.S n) := by
      generalize N.S n = S
      rw [hN]; exact ⟨rfl, rfl⟩
    have Sn : N.S n ≤ n := by exact_mod_cast Sle.trans ((le (by linarith : a - d ≤ 1)).trans_eq (Real.rpow_one _))
    rw [e1, e2, e3, e4.1, e4.2]
    have bd := (wide n (N.S n) hn sq.le Sn).2 κ' le_rfl
    exact (sharp_mono bd D0' (trd (le_max_right _ _) nn (by linarith)) (trd (le_max_right _ _) Sle (by linarith)) (trd (le_max_right _ _) q1 (by linarith [cu.2]))).more (by linarith) (by linarith) (by linarith) (by linarith)

end RangeLIS.Short
