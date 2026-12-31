import RangeLIS.Short.ShortUniformAbove

/-!
# Short proof, numbers that the program computes, part 5: **the whole curve**

**Paper:** Theorem 1.1 of paper 2, `cor:third`.

**`CurveUniform O`**: the statement `CurveShort` for **one program for all `n`** (`curveU O N`), whose constants `N` are natural numbers that depend on `a`, `ε`, `B` alone.  It gets the array and the random bits, and computes `n`, `S`, `g`, the numbers of blocks and all limits with counted steps, which are in the bound of preprocessing.
The first two clauses say which structure it uses for `n ≥ n₀`: that of thm:below for `a ≤ 1/2`, that of one level for `a > 1/2`.

* `power_bounds`: `S = 2^⌊p ⌊log₂ n⌋/s⌋` is between `n^(p/s)/4` and `n^(p/s)`.
* `exponents`: `r` with `64/r ≤ min(a, ε, 1)`, and a fraction `p/s` between `a - 2/r` and `a - 1/r`.  A real number `a` enters only here.
* **`curve_uniform`**: from `BelowText` and the theorem of one level.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (numBits)
open RangeLIS.PaperText.Below.Trade (Stored tradeText TradeStores)
open RangeLIS.Curve
open RangeLIS.Curve.Top
open RangeLIS.Curve.Above (root_one)

/-- **thm:main for one program that computes all its numbers.** -/
def CurveUniform (O : Nums → Outer) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (N : UConsts) (D : ℝ),
  (a ≤ 1 / 2 → ∀ n : ℕ, 2 ≤ n → N.n₀ ≤ n → N.S n ^ 2 ≤ n) ∧ (1 / 2 < a → ∀ n : ℕ, 2 ≤ n → N.n₀ ≤ n → n < N.S n ^ 2) ∧ ∀ n : ℕ, 2 ≤ n →
    (uBits N n (N.S n) : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      SharpBounds (curveU O N) (curveStores O N) B D (uBits N n (N.S n)) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε))

variable {O : Nums → Outer} {N : UConsts}

/-- **The power of two is near to the power of `n`.** -/
theorem power_bounds (hs : 0 < N.s) (hp : N.p ≤ N.s) {n : ℕ} (hn : 1 ≤ n) : (N.S n : ℝ) ≤ (n : ℝ) ^ (N.p / N.s : ℝ) ∧ (n : ℝ) ^ (N.p / N.s : ℝ) ≤ 4 * N.S n := by
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.log 2 n := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = N.p * l / N.s := ⟨_, rfl⟩
  have e : N.S n = 2 ^ E := by rw [hE, hl]; rfl
  have s0 : (0 : ℝ) < N.s := by exact_mod_cast hs
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have ρ0 : (0 : ℝ) ≤ N.p / N.s := by positivity
  have ρ1 : (N.p / N.s : ℝ) ≤ 1 := (div_le_one s0).2 (by exact_mod_cast hp)
  have l1 : ((2 : ℝ) ^ (l : ℝ)) ≤ n := by rw [Real.rpow_natCast, hl]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have l2 : (n : ℝ) ≤ (2 : ℝ) ^ ((l : ℝ) + 1) := by
    rw [show (l : ℝ) + 1 = ((l + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast, hl]; exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two n).le
  have x : (N.p : ℝ) / N.s * l = ((N.p * l : ℕ) : ℝ) / N.s := by push_cast; ring
  have e1 : (E : ℝ) ≤ N.p / N.s * l := by rw [x, hE]; exact Nat.cast_div_le
  have e2 : (N.p : ℝ) / N.s * l ≤ E + 1 := by
    rw [x, div_le_iff₀ s0]
    have : N.p * l ≤ (E + 1) * N.s := by
      have h1 := Nat.div_add_mod (N.p * l) N.s
      have h2 := Nat.mod_lt (N.p * l) hs
      rw [← hE] at h1
      calc N.p * l ≤ N.s * E + N.s := by omega
        _ = _ := by ring
    exact_mod_cast this
  have two : (1 : ℝ) ≤ 2 := by norm_num
  have eS : (N.S n : ℝ) = (2 : ℝ) ^ (E : ℝ) := by rw [e, Real.rpow_natCast]; push_cast; rfl
  constructor
  · calc (N.S n : ℝ) ≤ (2 : ℝ) ^ ((l : ℝ) * (N.p / N.s)) := by rw [eS]; exact Real.rpow_le_rpow_of_exponent_le two (by linarith)
      _ = ((2 : ℝ) ^ (l : ℝ)) ^ (N.p / N.s : ℝ) := Real.rpow_mul (by norm_num) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) l1 ρ0
  · calc (n : ℝ) ^ (N.p / N.s : ℝ) ≤ ((2 : ℝ) ^ ((l : ℝ) + 1)) ^ (N.p / N.s : ℝ) := Real.rpow_le_rpow n0 l2 ρ0
      _ = (2 : ℝ) ^ (((l : ℝ) + 1) * (N.p / N.s)) := (Real.rpow_mul (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ ((E : ℝ) + 2) := Real.rpow_le_rpow_of_exponent_le two (by linarith)
      _ = 4 * N.S n := by rw [eS, Real.rpow_add (by norm_num)]; norm_num; ring

/-- **The rational exponents.** -/
theorem exponents {a m : ℝ} (hm : 0 < m) (hma : m ≤ a) (hm1 : m ≤ 1) (ha : a ≤ 1) : ∃ r p s : ℕ, 16 ≤ r ∧ 0 < s ∧ p ≤ s ∧ 64 * (1 / r : ℝ) ≤ m ∧ (1 / 2 < a → 4 * (1 / r : ℝ) ≤ a - 1 / 2) ∧
    a - 2 * (1 / r) < (p / s : ℝ) ∧ (p / s : ℝ) < a - 1 / r := by
  obtain ⟨w, w0, w1, w2⟩ : ∃ w : ℝ, 0 < w ∧ 64 * w ≤ m ∧ (1 / 2 < a → 4 * w ≤ a - 1 / 2) := by
    by_cases h : 1 / 2 < a
    · exact ⟨min (m / 64) ((a - 1 / 2) / 4), lt_min (by positivity) (by linarith), by linarith [min_le_left (m / 64) ((a - 1 / 2) / 4)], fun _ => by linarith [min_le_right (m / 64) ((a - 1 / 2) / 4)]⟩
    · exact ⟨m / 64, by positivity, by linarith, fun h' => absurd h' h⟩
  obtain ⟨r, hr⟩ := exists_nat_ge (1 / w)
  have r0 : (0 : ℝ) < r := (by positivity : 0 < 1 / w).trans_le hr
  have rw' : 1 / (r : ℝ) ≤ w := by rw [div_le_iff₀ r0]; rw [div_le_iff₀ w0] at hr; linarith
  have d0 : 0 < 1 / (r : ℝ) := by positivity
  have r16 : (16 : ℝ) ≤ r := by
    have : 64 * (1 / (r : ℝ)) ≤ 1 := by linarith
    rw [mul_one_div, div_le_one r0] at this
    linarith
  obtain ⟨x, x1, x2⟩ := exists_rat_btwn (by linarith : a - 2 * (1 / (r : ℝ)) < a - 1 / r)
  have xp : (0 : ℝ) < x := by linarith
  have xq : 0 < x := by exact_mod_cast xp
  have num : ((x.num.toNat : ℕ) : ℤ) = x.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 xq.le)
  have xe : ((x.num.toNat : ℕ) : ℝ) / (x.den : ℕ) = x := by
    have h : ((x.num.toNat : ℕ) : ℝ) = (x.num : ℝ) := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) num
    rw [h]; exact (Rat.cast_def x).symm
  have s0 : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  refine ⟨r, x.num.toNat, x.den, by exact_mod_cast r16, x.den_pos, ?_, by linarith, fun h => by linarith [w2 h], by rw [xe]; exact x1, by rw [xe]; exact x2⟩
  have : ((x.num.toNat : ℕ) : ℝ) / (x.den : ℕ) ≤ 1 := by rw [xe]; linarith
  rw [div_le_one s0] at this
  exact_mod_cast this

set_option maxHeartbeats 1000000 in
-- two cases with many real exponents
/-- **The structure that is chosen has the bounds of thm:main.** -/
theorem curve_run (H : BelowText O) (a ε B : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hε : 0 < ε) (hB : 1 ≤ B) : ∃ (N : UConsts) (D : ℝ), 1 ≤ N.r ∧ 0 ≤ D ∧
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
  obtain ⟨b, κB, low⟩ := low_run H hB
  obtain ⟨κ, C, k, n₂, D, -, D0, below⟩ := low r r16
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
  refine ⟨N, D * (2 * A) + D' * A + scratchK N.n₀, by omega, by linarith, sq1, sq2, fun n hn => ?_⟩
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

/-- **thm:main, all numbers computed.** -/
theorem curve_uniform (H : BelowText O) : CurveUniform O := by
  intro a ε B ha ha1 hε hB
  obtain ⟨N, D, r1, D0, s1, s2, h⟩ := curve_run H a ε B ha ha1 hε hB
  have b0 := bitsC_nonneg N
  have m0 : (0 : ℝ) ≤ numC N := Nat.cast_nonneg _
  refine ⟨N, D + numC N + bitsC N, s1, s2, fun n hn => ⟨(uBits_le _ hn).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), ?_⟩⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have x1 : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by simpa using Real.rpow_le_rpow_of_exponent_le n1 (by linarith : (1 : ℝ) ≤ 1 + ε)
  exact (with_bounds (h n hn) (by positivity) (by positivity) (by positivity) (num_pay (by omega) x1 (curve_cost (by omega) r1)) m0).more (by linarith) (by positivity) (by positivity) (by positivity)

end RangeLIS.Short
