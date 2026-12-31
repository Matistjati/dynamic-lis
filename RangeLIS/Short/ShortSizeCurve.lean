import RangeLIS.Short.PlanCurve
import RangeLIS.Short.ShortSizeBelow
import RangeLIS.PaperText.QWholeSize

/-!
# Short proof, sizes 3: the whole curve, with what is known of the constants

**Paper:** Theorem 1.1 of paper 2, `sec:rates`.

| here | says |
|---|---|
| `BelowWith O Extra` | thm:below with a statement `Extra` about its constants |
| **`curve_full`** | the whole curve with the same `Extra`, and the range of `S = ⌈n^(a-c)⌉` |

The proof of `curve_full` is that of `curve_of_below` (`PlanCurve.lean`), which hides its constants behind `∃`.  `curve_of_below` is the case `Extra := True` (`curve_again`), so `PlanCurve.lean` can take it from here.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (numBits)
open RangeLIS.PaperText.Below.Trade (Stored tradeText TradeStores Fit)
open RangeLIS.Curve
open RangeLIS.Curve.Top
open RangeLIS.Curve.Above (smallText)
open RangeLIS.PaperText.E (arr)

/-- A statement about `B`, `b`, `c`, `C`, `k`, `n₀`. -/
abbrev Extras := ℝ → ℕ → ℝ → ℕ → ℕ → ℕ → Prop

def BelowWith (O : Nums → Outer) (Extra : Extras) : Prop := ∀ B : ℝ, 1 ≤ B → ∃ (b κB : ℕ), ∀ c : ℝ, 0 < c → c ≤ 1 / 16 → ∃ (κ C k n₀ : ℕ) (D : ℝ), (κ : ℝ) ≤ κB / c ∧ 0 ≤ D ∧
  (∀ n S : ℕ, 2 ≤ n → (n : ℝ) ^ (3 * c) ≤ S → S ^ 2 ≤ n → let L := Real.logb 2 n ^ κ
    (tapeBits b n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      SharpBounds (belowSized O c b C k n₀ n S).S (belowSized O c b C k n₀ n S).stored B D (tapeBits b n) n (n * L) (S * L) ((√((n : ℝ) / S) + (n : ℝ) ^ (4 * c) * ((n : ℝ) / (S : ℝ) ^ 2)) * L)) ∧ Extra B b c C k n₀

/-- The range of `S = ⌈n^(a-c)⌉`: that of thm:below for `a ≤ 1/2`, that of paper 2 for `a > 1/2`. -/
def Consts.Range (N : Consts) (a : ℝ) (n : ℕ) : Prop := (a ≤ 1 / 2 → (n : ℝ) ^ (3 * N.c) ≤ N.S a n ∧ N.S a n ^ 2 ≤ n) ∧ (1 / 2 < a → Fit n (N.S a n))

def CurveWith (O : Nums → Outer) (Extra : Extras) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (N : Consts) (D : ℝ), Extra B N.b N.c N.C N.k N.n₀ ∧ (1 / 2 < a → 1 / 2 ≤ a - N.c) ∧ (∀ n : ℕ, 2 ≤ n → N.n₁ ≤ n → N.Range a n) ∧
  ∀ n : ℕ, 2 ≤ n → (shortBits N a n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
    SharpBounds (shortText O N a n) (ShortStores O N a n) B D (shortBits N a n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε))

theorem S_range {N : Consts} {a : ℝ} {n : ℕ} (d0 : 0 < N.c) (da : 32 * N.c ≤ a) (ha1 : a ≤ 1) (hn : 2 ≤ n) (four : (4 : ℝ) ≤ (n : ℝ) ^ (2 * N.c)) : N.Range a n := by
  obtain ⟨d, hd⟩ : ∃ d, d = N.c := ⟨_, rfl⟩
  have hS : N.S a n = ⌈(n : ℝ) ^ (a - d)⌉₊ := by rw [hd]; rfl
  rw [← hd] at d0 da four
  unfold Consts.Range
  rw [hS, ← hd]
  have n1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have n0 : (0 : ℝ) < n := by linarith
  have le : ∀ {u v : ℝ}, u ≤ v → (n : ℝ) ^ u ≤ (n : ℝ) ^ v := fun h => Real.rpow_le_rpow_of_exponent_le n1.le h
  have ge := Nat.le_ceil ((n : ℝ) ^ (a - d))
  have p1 : (1 : ℝ) < (n : ℝ) ^ (a - d) := Real.one_lt_rpow n1 (by linarith)
  refine ⟨fun ca => ⟨(le (by linarith)).trans ge, ?_⟩, fun ca => ⟨?_, ?_, ?_⟩⟩
  · have Sle : (⌈(n : ℝ) ^ (a - d)⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (a - d) := by have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (a - d))).le; linarith
    have : ((⌈(n : ℝ) ^ (a - d)⌉₊ ^ 2 : ℕ) : ℝ) ≤ n := by
      push_cast
      calc _ ≤ (2 * (n : ℝ) ^ (a - d)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) Sle 2
        _ = 4 * (n : ℝ) ^ ((a - d) * 2) := by rw [Real.rpow_mul n0.le, Real.rpow_two]; ring
        _ ≤ (n : ℝ) ^ (2 * d) * (n : ℝ) ^ ((a - d) * 2) := mul_le_mul_of_nonneg_right four (by positivity)
        _ = (n : ℝ) ^ (2 * a) := by rw [← Real.rpow_add n0]; ring_nf
        _ ≤ (n : ℝ) ^ (1 : ℝ) := le (by linarith)
        _ = n := Real.rpow_one _
    exact_mod_cast this
  · have : (1 : ℝ) < ⌈(n : ℝ) ^ (a - d)⌉₊ := p1.trans_le ge
    exact_mod_cast this
  · exact Nat.ceil_le.2 ((le (by linarith : a - d ≤ 1)).trans_eq (Real.rpow_one _))
  · have : ((n ^ 3 : ℕ) : ℝ) ≤ ((⌈(n : ℝ) ^ (a - d)⌉₊ ^ 7 : ℕ) : ℝ) := by
      push_cast
      calc (n : ℝ) ^ 3 = (n : ℝ) ^ (3 : ℝ) := by norm_cast
        _ ≤ (n : ℝ) ^ ((a - d) * 7) := le (by linarith)
        _ = ((n : ℝ) ^ (a - d)) ^ 7 := by rw [Real.rpow_mul n0.le]; norm_cast
        _ ≤ _ := pow_le_pow_left₀ (by positivity) ge 7
    exact_mod_cast this

set_option maxHeartbeats 1000000 in
-- two cases with many real exponents
/-- **The curve from thm:below and the theorem of paper 2, with what is known of the constants.** -/
theorem curve_full {O : Nums → Outer} {Extra : Extras} (H : BelowWith O Extra) : CurveWith O Extra := by
  intro a ε B ha ha1 hε hB
  have m0 : 0 < min a (min ε 1) := lt_min ha (lt_min hε one_pos)
  obtain ⟨d, d0, hd, root⟩ := slack_of a m0
  have da : 32 * d ≤ a := by have := min_le_left a (min ε 1); linarith
  have de : 32 * d ≤ ε := by have := (min_le_right a (min ε 1)).trans (min_le_left _ _); linarith
  have d1 : 32 * d ≤ 1 := by have := (min_le_right a (min ε 1)).trans (min_le_right _ _); linarith
  obtain ⟨b, κB, hb⟩ := H B hB
  obtain ⟨κ, C, k, n₀, D, -, D0, below, extra⟩ := hb d d0 (by linarith)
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
  refine ⟨⟨d, b, C, k, n₀, n₁, K, x, ⌈B⌉₊⟩, Z, extra, root, fun n hn small => ?_, fun n hn => ?_⟩
  · have four := hn₁ n small
    rw [pow_zero, mul_one] at four
    exact S_range d0 da ha1 hn (by exact_mod_cast four)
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

theorem curve_again {O : Nums → Outer} (H : BelowText O) : CurveShort O := fun a ε B h1 h2 h3 h4 => by
  obtain ⟨N, D, -, root, -, h⟩ := curve_full (Extra := fun _ _ _ _ _ _ => True) (fun B hB => by
    obtain ⟨b, κB, h⟩ := H B hB
    refine ⟨b, κB, fun c hc hc' => ?_⟩
    obtain ⟨κ, C, k, n₀, D, h1, h2, h3⟩ := h c hc hc'
    exact ⟨κ, C, k, n₀, D, h1, h2, h3, trivial⟩) a ε B h1 h2 h3 h4
  exact ⟨N, D, root, h⟩

end RangeLIS.Short
