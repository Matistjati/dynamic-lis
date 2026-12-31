import RangeLIS.Short.PlanBelow

/-!
# Short proof, composition 4: **the whole curve**

**Paper:** Theorem 1.1 of paper 2, `cor:curve`.

`CurveShort O`: the statement of `CurveText` (`Curve/ETopStatements.lean`) with the bounds `SharpBounds` (`CurveBounds`, and the first `m` assignments without the time of the preprocessing), for the program `shortText O`.  `CurveText Φ` itself is about the program `rootMaker (Φ b) …` of the finished proof, so the literal `CurveText` cannot be reached by another program; everything after `∃` of its constants is the same.

`d ≤ min(a, ε, 1)/32` is the slack (`slack_of`); `S = ⌈n^(a-d)⌉`.  For `a ≤ 1/2` it is thm:below with `c = d`, for `a > 1/2` the theorem of paper 2 (`trade_all`).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (numBits)
open RangeLIS.PaperText.Below.Trade (Stored tradeText TradeStores)
open RangeLIS.Curve
open RangeLIS.Curve.Top
open RangeLIS.Curve.Above (smallText)
open RangeLIS.PaperText.E (arr)

/-- The constants of the program. -/
structure Consts where
  c : ℝ
  b : ℕ
  C : ℕ
  k : ℕ
  n₀ : ℕ
  /-- below it every answer is computed from scratch -/
  n₁ : ℕ
  K : ℕ
  x : ℕ
  q : ℕ

/-- `S = ⌈n^(a-c)⌉`. -/
noncomputable def Consts.S (N : Consts) (a : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (a - N.c)⌉₊

/-- **The program for assignments `n^a`.** -/
noncomputable def shortText (O : Nums → Outer) (N : Consts) (a : ℝ) (n : ℕ) : Service (List Bool) :=
  if n < N.n₁ then (smallText n).S else if a ≤ 1 / 2 then (belowSized O N.c N.b N.C N.k N.n₀ n (N.S a n)).S else tradeText N.K N.x N.q N.q (N.S a n)

noncomputable def ShortStores (O : Nums → Outer) (N : Consts) (a : ℝ) (n : ℕ) : Stored :=
  if n < N.n₁ then (smallText n).stored else if a ≤ 1 / 2 then (belowSized O N.c N.b N.C N.k N.n₀ n (N.S a n)).stored else TradeStores N.K N.x N.q N.q (N.S a n)

noncomputable def shortBits (N : Consts) (a : ℝ) (n : ℕ) : ℕ := if a ≤ 1 / 2 then tapeBits N.b n else numBits N.q N.q n

/-- **The theorem for the whole curve**, for all real `0 < a ≤ 1`, `ε > 0`, `B ≥ 1` and every `n ≥ 2`.  For every outcome of the random bits the first `m` assignments take `O(m n^a)` time together, for every `m`: this is stronger than the text, which adds `n^(1+ε)`.
The first clause: for `a > 1/2` it is `S = ⌈n^(a-c)⌉ ≥ √n`, so the program of one level is used only where the text uses it.
**It speaks only of the steps that the program `O` counts.**  A program that never ticks fulfils it, too (`cheat_curve` in `Tests/Short/Cheat.lean`), so `∃ O, CurveShort O` says nothing.
Always name the program: `the_curve` is about `theOuter`; that this program counts all its work is seen by reading it. -/
def CurveShort (O : Nums → Outer) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (N : Consts) (D : ℝ), (1 / 2 < a → 1 / 2 ≤ a - N.c) ∧ ∀ n : ℕ, 2 ≤ n →
  (shortBits N a n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
    SharpBounds (shortText O N a n) (ShortStores O N a n) B D (shortBits N a n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε))

/-- Powers of the logarithm are absorbed, for every `n ≥ 1`. -/
theorem log_absorb (k : ℕ) {η : ℝ} (hη : 0 < η) : ∃ A : ℝ, 1 ≤ A ∧ ∀ n : ℕ, 2 ≤ n → Real.logb 2 n ^ k ≤ A * (n : ℝ) ^ η := by
  obtain ⟨n₀, h⟩ := lg_small k 1 hη
  refine ⟨(n₀ + 1 : ℝ) ^ k + 1, by have : (0 : ℝ) ≤ (n₀ + 1 : ℝ) ^ k := by positivity
                                   linarith, fun n hn => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have L1 : 1 ≤ Real.logb 2 n := (PaperText.E.lg_le_log hn).2
  have p1 : (1 : ℝ) ≤ (n : ℝ) ^ η := Real.one_le_rpow n1 hη.le
  have a0 : (0 : ℝ) ≤ (n₀ + 1 : ℝ) ^ k := by positivity
  by_cases c : n₀ ≤ n
  · have h1 := h n c
    have l : Real.logb 2 n ≤ DynLIS.CubeOuter.lg n := by
      rw [Real.logb_le_iff_le_rpow one_lt_two (by linarith), Real.rpow_natCast]
      have : n ≤ 2 ^ DynLIS.CubeOuter.lg n := by
        have := Nat.lt_pow_succ_log_self one_lt_two (n + 2)
        unfold DynLIS.CubeOuter.lg; omega
      exact_mod_cast this
    have := pow_le_pow_left₀ (by linarith) l k
    rw [Nat.cast_one, one_mul] at h1
    nlinarith
  · have l : Real.logb 2 n ≤ n₀ + 1 := by
      rw [Real.logb_le_iff_le_rpow one_lt_two (by linarith)]
      have h1 : n ≤ 2 ^ (n₀ + 1) := (by omega : n ≤ n₀ + 1).trans Nat.lt_two_pow_self.le
      have h2 : (n : ℝ) ≤ (2 : ℝ) ^ (n₀ + 1) := by exact_mod_cast h1
      rw [show (n₀ + 1 : ℝ) = ((n₀ + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]; exact h2
    have := pow_le_pow_left₀ (by linarith) l k
    nlinarith

/-- **The slack** `d ≤ min(a, ε, 1)/32`.  For `a > 1/2` it is so small that `n^(a-d) ≥ √n`. -/
theorem slack_of (a : ℝ) {m : ℝ} (hm : 0 < m) : ∃ d : ℝ, 0 < d ∧ 32 * d ≤ m ∧ (1 / 2 < a → 1 / 2 ≤ a - d) := by
  by_cases h : 1 / 2 < a
  · exact ⟨min (m / 32) (a - 1 / 2), lt_min (by positivity) (by linarith), by linarith [min_le_left (m / 32) (a - 1 / 2)], fun _ => by linarith [min_le_right (m / 32) (a - 1 / 2)]⟩
  · exact ⟨m / 32, by positivity, by linarith, fun h' => absurd h' h⟩

set_option maxHeartbeats 1000000 in
-- two cases with many real exponents
/-- **The curve from thm:below and the theorem of paper 2.** -/
theorem curve_of_below {O : Nums → Outer} (H : BelowText O) : CurveShort O := by
  intro a ε B ha ha1 hε hB
  have m0 : 0 < min a (min ε 1) := lt_min ha (lt_min hε one_pos)
  obtain ⟨d, d0, hd, root⟩ := slack_of a m0
  have da : 32 * d ≤ a := by have := min_le_left a (min ε 1); linarith
  have de : 32 * d ≤ ε := by have := (min_le_right a (min ε 1)).trans (min_le_left _ _); linarith
  have d1 : 32 * d ≤ 1 := by have := (min_le_right a (min ε 1)).trans (min_le_right _ _); linarith
  obtain ⟨b, κB, hb⟩ := H B hB
  obtain ⟨κ, C, k, n₀, D, -, D0, below⟩ := hb d d0 (by linarith)
  obtain ⟨K, x, κ', D', trade⟩ := (PaperText.Below.Trade.trade_all hB).2.1
  obtain ⟨A, A1, hA⟩ := log_absorb κ d0
  obtain ⟨A', A1', hA'⟩ := log_absorb κ' d0
  obtain ⟨n₁, hn₁⟩ := lg_small 0 4 (by linarith : 0 < 2 * d)
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = D + |D'| + D * (2 * A) + |D'| * (2 * A') + scratchK n₁ + 7 * drawC b * 3 ^ 6 := ⟨_, rfl⟩
  have z1 : 0 ≤ D * (2 * A) := by positivity
  have z2 : 0 ≤ |D'| * (2 * A') := by positivity
  have z3 : 0 ≤ scratchK n₁ := Nat.cast_nonneg _
  have z4 : (0 : ℝ) ≤ 7 * drawC b * 3 ^ 6 := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)
  have z5 := abs_nonneg D'
  refine ⟨⟨d, b, C, k, n₀, n₁, K, x, ⌈B⌉₊⟩, Z, root, fun n hn => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : Consts, N = ⟨d, b, C, k, n₀, n₁, K, x, ⌈B⌉₊⟩ := ⟨_, rfl⟩
  rw [← hN]
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have n0 : (0 : ℝ) < n := by linarith
  have L1 : 1 ≤ Real.logb 2 n := (PaperText.E.lg_le_log hn).2
  have L6 : (0 : ℝ) ≤ Real.logb 2 n ^ 6 := by positivity
  have c0 := curve_nonneg ha1
  have cu : 1 - 2 * a ≤ Rates.curve a ∧ (1 - a) / 2 ≤ Rates.curve a := ⟨le_max_left _ _, le_max_right _ _⟩
  have le : ∀ {u v : ℝ}, u ≤ v → (n : ℝ) ^ u ≤ (n : ℝ) ^ v := fun h => Real.rpow_le_rpow_of_exponent_le n1 h
  have x1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 + ε) := Real.one_le_rpow n1 (by linarith)
  have x2 : (1 : ℝ) ≤ (n : ℝ) ^ a := Real.one_le_rpow n1 ha.le
  have x3 : (1 : ℝ) ≤ (n : ℝ) ^ (Rates.curve a + ε) := Real.one_le_rpow n1 (by linarith)
  have hS : N.S a n = ⌈(n : ℝ) ^ (a - d)⌉₊ := by rw [hN]; rfl
  have Sge : (n : ℝ) ^ (a - d) ≤ N.S a n := by rw [hS]; exact Nat.le_ceil _
  have p1 : (1 : ℝ) ≤ (n : ℝ) ^ (a - d) := Real.one_le_rpow n1 (by linarith)
  have Sle : (N.S a n : ℝ) ≤ 2 * (n : ℝ) ^ (a - d) := by
    rw [hS]; have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (a - d))).le; linarith
  -- the first two bounds in both cases
  have fst : ∀ {κ : ℕ} {A : ℝ}, 1 ≤ A → Real.logb 2 n ^ κ ≤ A * (n : ℝ) ^ d → (n : ℝ) * Real.logb 2 n ^ κ ≤ 2 * A * (n : ℝ) ^ (1 + ε) := fun {κ A} a1 h => by
    calc (n : ℝ) * Real.logb 2 n ^ κ ≤ n * (A * (n : ℝ) ^ d) := mul_le_mul_of_nonneg_left h n0.le
      _ = A * (n : ℝ) ^ (1 + d) := by rw [Real.rpow_add n0, Real.rpow_one]; ring
      _ ≤ 2 * A * (n : ℝ) ^ (1 + ε) := mul_le_mul (by linarith) (le (by linarith)) (by positivity) (by linarith)
  have snd : ∀ {κ : ℕ} {A u : ℝ}, 1 ≤ A → 0 ≤ u → Real.logb 2 n ^ κ ≤ A * (n : ℝ) ^ d → u ≤ 2 * (n : ℝ) ^ (a - d) → u * Real.logb 2 n ^ κ ≤ 2 * A * (n : ℝ) ^ a := fun {κ A u} a1 u0 h hu => by
    calc u * Real.logb 2 n ^ κ ≤ 2 * (n : ℝ) ^ (a - d) * (A * (n : ℝ) ^ d) := mul_le_mul hu h (by positivity) (by positivity)
      _ = 2 * A * ((n : ℝ) ^ (a - d) * (n : ℝ) ^ d) := by ring
      _ = _ := by rw [← Real.rpow_add n0]; ring_nf
  have trd : ∀ {κ : ℕ} {A u v : ℝ}, 1 ≤ A → Real.logb 2 n ^ κ ≤ A * (n : ℝ) ^ d → u ≤ (n : ℝ) ^ v → v + d ≤ Rates.curve a + ε → u * Real.logb 2 n ^ κ ≤ A * (n : ℝ) ^ (Rates.curve a + ε) := fun {κ A u v} a1 h hu hv => by
    calc u * Real.logb 2 n ^ κ ≤ (n : ℝ) ^ v * (A * (n : ℝ) ^ d) := mul_le_mul hu h (by positivity) (by positivity)
      _ = A * (n : ℝ) ^ (v + d) := by rw [Real.rpow_add n0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le hv) (by linarith)
  by_cases ca : a ≤ 1 / 2
  · have tb : shortBits N a n = tapeBits b n := by rw [hN]; exact ite_eq_left ca
    rw [tb]
    refine ⟨(tape_len hn).trans (mul_le_mul_of_nonneg_right (by linarith) L6), ?_⟩
    by_cases small : n < n₁
    · have t1 : shortText O N a n = (smallText n).S := by rw [hN]; exact ite_eq_left small
      have t2 : ShortStores O N a n = (smallText n).stored := by rw [hN]; exact ite_eq_left small
      rw [t1, t2]
      exact (sharp_scratch (by omega) small B x1 x2 x3).more (by linarith) (by linarith) (by linarith) (by linarith)
    have t1 : shortText O N a n = (belowSized O d b C k n₀ n (N.S a n)).S := by rw [hN]; exact (ite_eq_right small).trans (ite_eq_left ca)
    have t2 : ShortStores O N a n = (belowSized O d b C k n₀ n (N.S a n)).stored := by rw [hN]; exact (ite_eq_right small).trans (ite_eq_left ca)
    rw [t1, t2]
    have four := hn₁ n (not_lt.1 small)
    rw [pow_zero, mul_one] at four
    have S2 : N.S a n ^ 2 ≤ n := by
      have : ((N.S a n ^ 2 : ℕ) : ℝ) ≤ n := by
        push_cast
        calc _ ≤ (2 * (n : ℝ) ^ (a - d)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) Sle 2
          _ = 4 * (n : ℝ) ^ ((a - d) * 2) := by rw [Real.rpow_mul n0.le, Real.rpow_two]; ring
          _ ≤ (n : ℝ) ^ (2 * d) * (n : ℝ) ^ ((a - d) * 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast four) (by positivity)
          _ = (n : ℝ) ^ (2 * a) := by rw [← Real.rpow_add n0]; ring_nf
          _ ≤ (n : ℝ) ^ (1 : ℝ) := le (by linarith)
          _ = n := Real.rpow_one _
      exact_mod_cast this
    obtain ⟨-, bd⟩ := below n (N.S a n) hn ((le (by linarith)).trans Sge) S2
    have s0 : (0 : ℝ) < N.S a n := by linarith
    refine SharpBounds.more (D := D * (2 * A)) (sharp_mono bd D0 (fst A1 (hA n hn)) (snd A1 (Nat.cast_nonneg _) (hA n hn) Sle) ?_) (by linarith) (by linarith) (by linarith) (by linarith)
    have q1 : √((n : ℝ) / N.S a n) ≤ (n : ℝ) ^ ((1 - a + d) / 2) := by
      calc _ ≤ √((n : ℝ) / (n : ℝ) ^ (a - d)) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left n0.le (by positivity) Sge)
        _ = √((n : ℝ) ^ (1 - (a - d))) := by rw [Real.rpow_sub n0 1, Real.rpow_one]
        _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul n0.le]; ring_nf
    have q2 : (n : ℝ) ^ (4 * d) * ((n : ℝ) / (N.S a n : ℝ) ^ 2) ≤ (n : ℝ) ^ (1 - 2 * a + 6 * d) := by
      calc _ ≤ (n : ℝ) ^ (4 * d) * ((n : ℝ) / ((n : ℝ) ^ (a - d)) ^ 2) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left n0.le (by positivity) (pow_le_pow_left₀ (by positivity) Sge 2)) (by positivity)
        _ = (n : ℝ) ^ (4 * d) * (n : ℝ) ^ (1 - (a - d) * 2) := by rw [Real.rpow_sub n0 1, Real.rpow_one, Real.rpow_mul n0.le (a - d) 2, Real.rpow_two]
        _ = _ := by rw [← Real.rpow_add n0]; ring_nf
    rw [add_mul]
    exact (add_le_add (trd A1 (hA n hn) q1 (by linarith [cu.2])) (trd A1 (hA n hn) q2 (by linarith [cu.1]))).trans_eq (by ring)
  · have ca' := not_le.1 ca
    have tb : shortBits N a n = numBits ⌈B⌉₊ ⌈B⌉₊ n := by rw [hN]; exact ite_eq_right ca
    rw [tb]
    obtain ⟨b1, b2⟩ := trade (a - d) (by linarith) (by linarith) n hn
    refine ⟨b1.trans ?_, ?_⟩
    · have l2 : Real.logb 2 (n : ℝ) ^ 2 ≤ Real.logb 2 n ^ 6 := pow_le_pow_right₀ L1 (by norm_num)
      calc D' * Real.logb 2 (n : ℝ) ^ 2 ≤ |D'| * Real.logb 2 (n : ℝ) ^ 6 := mul_le_mul (le_abs_self _) l2 (by positivity) (abs_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) L6
    by_cases small : n < n₁
    · have t1 : shortText O N a n = (smallText n).S := by rw [hN]; exact ite_eq_left small
      have t2 : ShortStores O N a n = (smallText n).stored := by rw [hN]; exact ite_eq_left small
      rw [t1, t2]
      exact (sharp_scratch (by omega) small B x1 x2 x3).more (by linarith) (by linarith) (by linarith) (by linarith)
    have t1 : shortText O N a n = tradeText K x ⌈B⌉₊ ⌈B⌉₊ ⌈(n : ℝ) ^ (a - d)⌉₊ := by rw [hN]; exact (ite_eq_right small).trans (ite_eq_right ca)
    have t2 : ShortStores O N a n = TradeStores K x ⌈B⌉₊ ⌈B⌉₊ ⌈(n : ℝ) ^ (a - d)⌉₊ := by rw [hN]; exact (ite_eq_right small).trans (ite_eq_right ca)
    rw [t1, t2]
    have mx : max (4 - 8 * (a - d)) ((1 - (a - d)) / 2) = (1 - (a - d)) / 2 := max_eq_right (by linarith)
    rw [mx] at b2
    have bd := sharp_trade (St := fun _ => TradeStores K x ⌈B⌉₊ ⌈B⌉₊ ⌈(n : ℝ) ^ (a - d)⌉₊) b2 hn (by positivity) (by positivity)
    refine SharpBounds.more (D := |D'| * (2 * A')) (sharp_mono bd (abs_nonneg _) (fst A1' (hA' n hn)) (snd A1' (by positivity) (hA' n hn) (by linarith)) ?_) (by linarith) (by linarith) (by linarith) (by linarith)
    refine (trd A1' (hA' n hn) le_rfl (by linarith [cu.2])).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

/-- **From the contract of the outermost program to the theorem.** -/
theorem curve_short_of {O : Nums → Outer} (H : OuterClaims O) : CurveShort O := curve_of_below (below_of H)

end RangeLIS.Short
