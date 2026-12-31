import RangeLIS.Short.ClaimsAll
import RangeLIS.Curve.KAboveLate
import RangeLIS.Curve.WEPlain

/-!
# Short proof: the other theorems of the paper

**Paper:** `cor:third`, `thm:above-third`, `thm:one-level`, Theorem 1.1 of paper 2 in elementary words, `lem:two-cells`.

From `P : Pieces`, `P.Ok`, as in `short_curve`: the counterparts of `curve_third`, `curve_above` with `above_late`, `curve_cells`, `curve_plain` of the finished proof (`Curve/WECurve.lean`, `WEPlain.lean`, `KAboveLate.lean`).

| the text | here |
|---|---|
| cor:third | `ThirdShort`, `short_third` |
| thm:above-third: "Let `0 < ε ≤ 1/6` and `B ≥ 1`.  There is a number `κ = κ_B/ε`, where `κ_B` depends on `B` only … for all integers `n ≥ 2` and `S` with `n^(1/3+ε) ≤ S ≤ n`.  The constants depend on `ε` and `B` only." | `AboveShort`, `short_above`: `b`, `κ_B` before `ε`; `κ ≤ κ_B/ε`; `D` before `n`, `S` |
| "for every `t` the first `t` assignments take `O(t S log^κ n)` time together" | `D m S log^κ n` for every `m` and every bit string (`Prompt` in `SharpBounds`) |
| thm:one-level | `OneLevel`, `one_level`: paper 2, without a hypothesis |
| lem:two-cells, cor:lists for "assign" and "empty" | `CellsShort`, `short_cells` (`ShortMoreCells.lean`) |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (numBits)
open RangeLIS.PaperText.Below.Trade (Stored tradeText TradeStores Fit)
open RangeLIS.Curve
open RangeLIS.Curve.Top

/-! ### Equal exponents -/

/-- **cor:third**: each query in `n^(1/3+ε)`, the first `m` assignments in `n^(1+ε) + m n^(1/3)` together. -/
def ThirdShort (O : Nums → Outer) : Prop := ∀ ε B : ℝ, 0 < ε → 1 ≤ B → ∃ (N : Consts) (D : ℝ), ∀ n : ℕ, 2 ≤ n →
  (shortBits N (1 / 3) n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
    SharpBounds (shortText O N (1 / 3) n) (ShortStores O N (1 / 3) n) B D (shortBits N (1 / 3) n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ (1 / 3 : ℝ)) ((n : ℝ) ^ (1 / 3 + ε : ℝ))

theorem third_of {O : Nums → Outer} (h : CurveShort O) : ThirdShort O := by
  intro ε B hε hB
  have e : Rates.curve (1 / 3) = 1 / 3 := by unfold Rates.curve; norm_num
  obtain ⟨N, D, -, h⟩ := h (1 / 3) ε B (by norm_num) (by norm_num) hε hB
  rw [e] at h; exact ⟨N, D, h⟩

/-! ### One level -/

/-- **thm:one-level**, word for word: `κ`, `D` depend on `B` only; the first `t` assignments take `D t S log^κ n`. -/
def OneLevel (B : ℝ) : Prop := ∃ (K x κ : ℕ) (D : ℝ), ∀ n S : ℕ, 2 ≤ n → √(n : ℝ) ≤ S → S ≤ n → (numBits ⌈B⌉₊ ⌈B⌉₊ n : ℝ) ≤ D * Real.logb 2 n ^ 2 ∧
  PaperText.Below.Trade.Bounds (tradeText K x ⌈B⌉₊ ⌈B⌉₊ S) (TradeStores K x ⌈B⌉₊ ⌈B⌉₊ S) B D κ ⌈B⌉₊ n S (√((n : ℝ) / S))

theorem one_level {B : ℝ} (hB : 1 ≤ B) : OneLevel B := by
  obtain ⟨K, x, κ, D, h⟩ := (PaperText.Below.Trade.trade_all hB).1
  refine ⟨K, x, κ, 2 * |D|, fun n S hn hx hS => ?_⟩
  have n1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have sq : n ≤ S ^ 2 := by have := (Real.sqrt_le_left (Nat.cast_nonneg S)).1 hx; exact_mod_cast this
  have S2 : 2 ≤ S := by
    by_contra c
    have := Nat.pow_le_pow_left (by omega : S ≤ 1) 2
    omega
  have p7 : n ^ 3 ≤ S ^ 7 := (Nat.pow_le_pow_left sq 3).trans ((by ring : (S ^ 2) ^ 3 = S ^ 6).trans_le (Nat.pow_le_pow_right (by omega) (by norm_num)))
  obtain ⟨g1, g2⟩ := h n S ⟨S2, hS, p7⟩
  have a0 := abs_nonneg D
  have dd : D ≤ 2 * |D| := by linarith [le_abs_self D]
  have L0 : 0 ≤ Real.logb 2 n := zero_le_one.trans (PaperText.E.lg_le_log hn).2
  have n0 : (0 : ℝ) ≤ n := by linarith
  have s0 : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have one : 1 ≤ √((n : ℝ) / S) := Real.one_le_sqrt.2 ((one_le_div s0).2 (by exact_mod_cast hS))
  have q1 : ((n : ℝ) / (S : ℝ) ^ 2) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by exact_mod_cast sq))
  refine ⟨g1.trans (mul_le_mul_of_nonneg_right dd (by positivity)), fun A adv valid => ?_⟩
  obtain ⟨h1, h2⟩ := g2 A adv valid
  refine ⟨h1, fun w hw => ?_⟩
  obtain ⟨c1, c2⟩ := h2 w hw
  have X : D * n * Real.logb 2 n ^ κ ≤ 2 * |D| * n * Real.logb 2 n ^ κ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dd n0) (by positivity)
  refine ⟨c1.trans X, fun t => ?_⟩
  obtain ⟨⟨M, m1, m2⟩, q, as⟩ := c2 t
  refine ⟨⟨M, m1.trans X, m2⟩, fun y hy l r e => (q y hy l r e).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)), fun m => (as m).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dd s0.le) (by positivity)) (Nat.cast_nonneg _))⟩
  calc _ ≤ |D| * (((n : ℝ) / (S : ℝ) ^ 2) ^ 4 + √((n : ℝ) / S)) := mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)
    _ ≤ |D| * (2 * √((n : ℝ) / S)) := mul_le_mul_of_nonneg_left (by linarith) a0
    _ = _ := by ring

/-- thm:one-level in the form of the other theorems. -/
theorem sharp_level {B : ℝ} (hB : 1 ≤ B) : ∃ (K x κ : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ n S : ℕ, 2 ≤ n → n ≤ S ^ 2 → S ≤ n → (numBits ⌈B⌉₊ ⌈B⌉₊ n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
    ∀ κ', κ ≤ κ' → SharpBounds (tradeText K x ⌈B⌉₊ ⌈B⌉₊ S) (TradeStores K x ⌈B⌉₊ ⌈B⌉₊ S) B D (numBits ⌈B⌉₊ ⌈B⌉₊ n) n (n * Real.logb 2 n ^ κ') (S * Real.logb 2 n ^ κ') (√((n : ℝ) / S) * Real.logb 2 n ^ κ') := by
  obtain ⟨K, x, κ, D, h⟩ := one_level hB
  refine ⟨K, x, κ, |D|, abs_nonneg _, fun n S hn hS Sn => ?_⟩
  obtain ⟨g1, g2⟩ := h n S hn ((Real.sqrt_le_left (Nat.cast_nonneg S)).2 (by exact_mod_cast hS)) Sn
  have L1 : 1 ≤ Real.logb 2 n := (PaperText.E.lg_le_log hn).2
  have s0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  refine ⟨g1.trans (mul_le_mul (le_abs_self D) (pow_le_pow_right₀ L1 (by norm_num)) (by positivity) (abs_nonneg _)), fun κ' hκ => ?_⟩
  have up : ∀ {y : ℝ}, 0 ≤ y → y * Real.logb 2 (n : ℝ) ^ κ ≤ 1 * (y * Real.logb 2 (n : ℝ) ^ κ') := fun hy => (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ L1 hκ) hy).trans_eq (one_mul _).symm
  have := sharp_mono (sharp_trade (St := fun _ => TradeStores K x ⌈B⌉₊ ⌈B⌉₊ S) g2 hn s0 (Real.sqrt_nonneg _)) (abs_nonneg D) (up (Nat.cast_nonneg n)) (up s0) (up (Real.sqrt_nonneg _))
  rwa [mul_one] at this

/-! ### Above one third -/

/-- The constants of the program: those of `belowSized` and of `tradeText`. -/
structure HighConsts where
  c : ℝ
  C : ℕ
  k : ℕ
  n₀ : ℕ
  K : ℕ
  x : ℕ
  q : ℕ

/-- **The program**, which is given `S`: thm:below for `S² ≤ n`, one level otherwise.  `b` is the exponent of the sample. -/
noncomputable def highText (O : Nums → Outer) (b : ℕ) (N : HighConsts) (n S : ℕ) : Service (List Bool) :=
  if S ^ 2 ≤ n then (belowSized O N.c b N.C N.k N.n₀ n S).S else tradeText N.K N.x N.q N.q S

noncomputable def HighStores (O : Nums → Outer) (b : ℕ) (N : HighConsts) (n S : ℕ) : Stored :=
  if S ^ 2 ≤ n then (belowSized O N.c b N.C N.k N.n₀ n S).stored else TradeStores N.K N.x N.q N.q S

noncomputable def highBits (b : ℕ) (N : HighConsts) (n S : ℕ) : ℕ := if S ^ 2 ≤ n then tapeBits b n else numBits N.q N.q n

/-- **thm:above-third**: only powers of the logarithm are lost, with one `κ ≤ κ_B/ε` for all `S`. -/
def AboveShort (O : Nums → Outer) : Prop := ∀ B : ℝ, 1 ≤ B → ∃ (b κB : ℕ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 6 → ∃ (N : HighConsts) (κ : ℕ) (D : ℝ), (κ : ℝ) ≤ κB / ε ∧
  ∀ n S : ℕ, 2 ≤ n → (n : ℝ) ^ (1 / 3 + ε) ≤ S → S ≤ n → let L := Real.logb 2 n ^ κ
    (highBits b N n S : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      SharpBounds (highText O b N n S) (HighStores O b N n S) B D (highBits b N n S) n (n * L) (S * L) (√((n : ℝ) / S) * L)

/-- "`n^(4c) n/S² ≤ √(n/S)` iff `S ≥ n^(1/3+8c/3) = n^(1/3+ε)`." -/
theorem second_term {n S : ℕ} {ε : ℝ} (hn : 1 ≤ n) (h : (n : ℝ) ^ (1 / 3 + ε) ≤ S) : (n : ℝ) ^ (4 * (3 / 8 * ε)) * ((n : ℝ) / (S : ℝ) ^ 2) ≤ √((n : ℝ) / S) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have s0 : (0 : ℝ) < S := (Real.rpow_pos_of_pos n0 _).trans_le h
  refine Real.le_sqrt_of_sq_le ?_
  have h3 : (n : ℝ) ^ (1 + 3 * ε) ≤ (S : ℝ) ^ 3 := by
    calc (n : ℝ) ^ (1 + 3 * ε) = ((n : ℝ) ^ (1 / 3 + ε)) ^ 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]; congr 1; push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h 3
  have e : ((n : ℝ) ^ (4 * (3 / 8 * ε))) ^ 2 = (n : ℝ) ^ (3 * ε) := by rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]; congr 1; push_cast; ring
  rw [mul_pow, e, div_pow, ← pow_mul]
  rw [Real.rpow_add n0, Real.rpow_one] at h3
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) s0]
  calc (n : ℝ) ^ (3 * ε) * (n : ℝ) ^ 2 * S = (n * (n : ℝ) ^ (3 * ε)) * (n * S) := by ring
    _ ≤ (S : ℝ) ^ 3 * (n * S) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

theorem above_of {O : Nums → Outer} (H : BelowText O) : AboveShort O := by
  intro B hB
  obtain ⟨b, κB, hb⟩ := H B hB
  obtain ⟨q, hq⟩ : ∃ q, q = ⌈B⌉₊ := ⟨_, rfl⟩
  obtain ⟨K, x, κ₂, D₂, d2, wide⟩ := sharp_level hB
  rw [← hq] at wide
  refine ⟨b, 3 * κB + κ₂, fun ε hε hε' => ?_⟩
  obtain ⟨κ, C, k, n₀, D, hκ, d1, below⟩ := hb (3 / 8 * ε) (by linarith) (by linarith)
  refine ⟨⟨3 / 8 * ε, C, k, n₀, K, x, q⟩, max κ κ₂, 2 * D + D₂, ?_, fun n S hn hx hS => ?_⟩
  · have k0 : (0 : ℝ) ≤ κB := Nat.cast_nonneg _
    have k2 : (0 : ℝ) ≤ κ₂ := Nat.cast_nonneg _
    rw [le_div_iff₀ (by linarith)] at hκ ⊢
    push_cast
    rcases le_total (κ : ℝ) κ₂ with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; linarith
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have L1 : 1 ≤ Real.logb 2 n := (PaperText.E.lg_le_log hn).2
  have L6 : (0 : ℝ) ≤ Real.logb 2 n ^ 6 := by positivity
  have k1 : (1 : ℝ) ≤ Real.logb 2 n ^ max κ κ₂ := one_le_pow₀ L1
  have kk : Real.logb 2 n ^ κ ≤ Real.logb 2 n ^ max κ κ₂ := pow_le_pow_right₀ L1 (le_max_left _ _)
  have k0 : 0 ≤ Real.logb 2 n ^ κ := by positivity
  have n0 : (0 : ℝ) ≤ n := by linarith
  have s0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have r0 := Real.sqrt_nonneg ((n : ℝ) / S)
  intro L
  by_cases h : S ^ 2 ≤ n
  · obtain ⟨g1, g2⟩ := below n S hn ((Real.rpow_le_rpow_of_exponent_le n1 (by linarith)).trans hx) h
    have t1 : highText O b ⟨3 / 8 * ε, C, k, n₀, K, x, q⟩ n S = (belowSized O (3 / 8 * ε) b C k n₀ n S).S := if_pos h
    have t2 : HighStores O b ⟨3 / 8 * ε, C, k, n₀, K, x, q⟩ n S = (belowSized O (3 / 8 * ε) b C k n₀ n S).stored := if_pos h
    have t3 : highBits b ⟨3 / 8 * ε, C, k, n₀, K, x, q⟩ n S = tapeBits b n := if_pos h
    rw [t1, t2, t3]
    refine ⟨g1.trans (mul_le_mul_of_nonneg_right (by linarith) L6), ?_⟩
    refine SharpBounds.more (D := D * 2) (sharp_mono g2 d1 ?_ ?_ ?_) (by linarith) (by positivity) (by positivity) (by positivity)
    · have := mul_le_mul_of_nonneg_left kk n0
      have : 0 ≤ (n : ℝ) * L := by positivity
      linarith
    · have := mul_le_mul_of_nonneg_left kk s0
      have : 0 ≤ (S : ℝ) * L := by positivity
      linarith
    · have := second_term (by omega) hx
      calc _ ≤ (2 * √((n : ℝ) / S)) * Real.logb 2 n ^ κ := mul_le_mul_of_nonneg_right (by linarith) k0
        _ ≤ (2 * √((n : ℝ) / S)) * L := mul_le_mul_of_nonneg_left kk (by linarith)
        _ = _ := by ring
  · have t1 : highText O b ⟨3 / 8 * ε, C, k, n₀, K, x, q⟩ n S = tradeText K x q q S := if_neg h
    have t2 : HighStores O b ⟨3 / 8 * ε, C, k, n₀, K, x, q⟩ n S = TradeStores K x q q S := if_neg h
    have t3 : highBits b ⟨3 / 8 * ε, C, k, n₀, K, x, q⟩ n S = numBits q q n := if_neg h
    rw [t1, t2, t3]
    obtain ⟨g1, g2⟩ := wide n S hn (by omega) hS
    exact ⟨g1.trans (mul_le_mul_of_nonneg_right (by linarith) L6), (g2 _ (le_max_right _ _)).more (by linarith) (by positivity) (by positivity) (by positivity)⟩

/-! ### From the pieces -/

variable {P : Pieces}

/-- **cor:third.** -/
theorem short_third (h : P.Ok) : ThirdShort P.all.outer := third_of (short_curve h)
/-- **thm:above-third.** -/
theorem short_above (h : P.Ok) : AboveShort P.all.outer := above_of (short_below h)

end RangeLIS.Short
