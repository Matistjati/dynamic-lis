import RangeLIS.Short.ShortUniformText
import RangeLIS.Short.ShortListsPad

/-!
# Short proof, numbers that the program computes, part 4: **thm:below** and **thm:above-third**

**Paper:** `thm:below`, `thm:above-third`, with `S` as an input ("for all integers `n ≥ 2` and `S` with …").

`BelowUniform`, `AboveUniform`: the statements `BelowText`, `AboveShort` for the program `givenU O N S`, which gets natural constants `N` and computes `g`, the numbers of blocks and all limits itself.  The steps for this are in the bound of preprocessing.
`below_uniform`, `above_uniform`: from `BelowText`, used with `c = 1/r`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (numBits)
open RangeLIS.PaperText.Below.Trade (Stored tradeText TradeStores)
open RangeLIS.Curve
open RangeLIS.Curve.Top
open RangeLIS.Curve.Above (smallText root_one)

/-- **thm:below** for a program that computes its numbers. -/
def BelowUniform (O : Nums → Outer) : Prop := ∀ B : ℝ, 1 ≤ B → ∃ (b κB : ℕ), ∀ c : ℝ, 0 < c → c ≤ 1 / 16 → ∃ (N : UConsts) (κ : ℕ) (D : ℝ), N.b = b ∧ (κ : ℝ) ≤ κB / c ∧
  ∀ n S : ℕ, 2 ≤ n → (n : ℝ) ^ (3 * c) ≤ S → S ^ 2 ≤ n → let L := Real.logb 2 n ^ κ
    (uBits N n S : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      SharpBounds (givenU O N S) (givenStores O N S) B D (uBits N n S) n (n * L) (S * L) ((√((n : ℝ) / S) + (n : ℝ) ^ (4 * c) * ((n : ℝ) / (S : ℝ) ^ 2)) * L)

/-- **thm:above-third** for a program that computes its numbers. -/
def AboveUniform (O : Nums → Outer) : Prop := ∀ B : ℝ, 1 ≤ B → ∃ (b κB : ℕ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 6 → ∃ (N : UConsts) (κ : ℕ) (D : ℝ), N.b = b ∧ (κ : ℝ) ≤ κB / ε ∧
  ∀ n S : ℕ, 2 ≤ n → (n : ℝ) ^ (1 / 3 + ε) ≤ S → S ≤ n → let L := Real.logb 2 n ^ κ
    (uBits N n S : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      SharpBounds (givenU O N S) (givenStores O N S) B D (uBits N n S) n (n * L) (S * L) (√((n : ℝ) / S) * L)

variable {O : Nums → Outer} {N : UConsts}

/-- The number of bits, in both cases. -/
noncomputable def bitsC (N : UConsts) : ℝ := 7 * drawC N.b * 3 ^ 6 + 7 * drawC N.q * 3 ^ 6

theorem bitsC_nonneg (N : UConsts) : 0 ≤ bitsC N := by unfold bitsC; positivity

theorem uBits_le {n : ℕ} (S : ℕ) (hn : 2 ≤ n) : (uBits N n S : ℝ) ≤ bitsC N * Real.logb 2 n ^ 6 := by
  have h1 := tape_len (b := N.b) hn
  have h2 := tape_len (b := N.q) hn
  have h3 : (numBits N.q N.q n : ℝ) ≤ tapeBits N.q n := by exact_mod_cast num_le_tape N.q n
  have a1 : (0 : ℝ) ≤ tapeBits N.b n := Nat.cast_nonneg _
  have a2 : (0 : ℝ) ≤ tapeBits N.q n := Nat.cast_nonneg _
  unfold uBits bitsC
  rw [add_mul]
  split_ifs <;> linarith

/-- The part of the constant that pays for the numbers. -/
def numC (N : UConsts) : ℕ := 3 * N.r + N.k + N.p + 40

theorem num_pay {n c : ℕ} {X : ℝ} (hn : 1 ≤ n) (hX : (n : ℝ) ≤ X) (h : c ≤ (3 * N.r + N.k + N.p + 29) * n) : ((n + 10 + c : ℕ) : ℝ) ≤ (numC N : ℝ) * X := by
  have h1 : n + 10 + c ≤ numC N * n := by
    have e : numC N * n = (3 * N.r + N.k + N.p + 29) * n + 11 * n := by unfold numC; ring
    omega
  calc ((n + 10 + c : ℕ) : ℝ) ≤ ((numC N * n : ℕ) : ℝ) := Nat.cast_le.2 h1
    _ = numC N * n := by push_cast; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)

/-- **The numbers are computed in preprocessing**: the bounds of the chosen structure pass over. -/
theorem given_up {B D : ℝ} {nb n S : ℕ} {X U V : ℝ} (hr : 1 ≤ N.r) (hn : 1 ≤ n) (hS : 1 ≤ S) (h : SharpBounds (runU O N (setupT N S n).val) (runStores O N (setupT N S n).val) B D nb n X U V)
    (hX : (n : ℝ) ≤ X) (hU : 0 ≤ U) (hV : 0 ≤ V) : SharpBounds (givenU O N S) (givenStores O N S) B (D + numC N) nb n X U V :=
  with_bounds h ((Nat.cast_nonneg n).trans hX) hU hV (num_pay hn hX ((setup_cost hn hS hr).trans (Nat.mul_le_mul_right _ (by omega)))) (Nat.cast_nonneg _)

/-- Small `n`. -/
theorem scratch_run {n S : ℕ} (hn : 1 ≤ n) (h : n < N.n₀) (B : ℝ) {nb : ℕ} {X U V : ℝ} (hX : 1 ≤ X) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    SharpBounds (runU O N (setupT N S n).val) (runStores O N (setupT N S n).val) B (scratchK N.n₀) nb n X U V := by
  rw [(run_scratch h).1, (run_scratch h).2]; exact sharp_scratch hn h B hX hU hV

/-- **thm:below for the chosen structure**, `c = 1/r`. -/
theorem low_run (H : BelowText O) {B : ℝ} (hB : 1 ≤ B) : ∃ (b κB : ℕ), ∀ r : ℕ, 16 ≤ r → ∃ (κ C k n₁ : ℕ) (D : ℝ), (κ : ℝ) ≤ κB * r ∧ 0 ≤ D ∧
    ∀ N : UConsts, N.r = r → N.b = b → N.C = C → N.k = k → n₁ ≤ N.n₀ → ∀ n S : ℕ, 2 ≤ n → N.n₀ ≤ n → (n : ℝ) ^ (3 * (1 / r : ℝ)) ≤ S → S ^ 2 ≤ n →
      SharpBounds (runU O N (setupT N S n).val) (runStores O N (setupT N S n).val) B D (uBits N n S) n (n * Real.logb 2 n ^ κ) (S * Real.logb 2 n ^ κ)
        ((√((n : ℝ) / S) + (n : ℝ) ^ (4 * (1 / r : ℝ)) * ((n : ℝ) / (S : ℝ) ^ 2)) * Real.logb 2 n ^ κ) := by
  obtain ⟨b, κB, hb⟩ := H B hB
  refine ⟨b, κB, fun r hr => ?_⟩
  have r0 : (16 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨κ, C, k, n₁, D, h1, h2, h3⟩ := hb (1 / r) (by positivity) (one_div_le_one_div_of_le (by norm_num) r0)
  refine ⟨κ, C, k, n₁, D, h1.trans_eq (by rw [div_div_eq_mul_div, div_one]), h2, ?_⟩
  rintro N rfl rfl rfl rfl hN n S hn hn₀ hS hS2
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have S1 : 1 ≤ S := by exact_mod_cast (Real.one_le_rpow n1 (by positivity : 0 ≤ 3 * (1 / (N.r : ℝ)))).trans hS
  obtain ⟨e1, e2⟩ := run_low (O := O) (n₁ := n₁) hn₀ (hN.trans hn₀) hS2 (by omega) S1 (by omega)
  have e3 : uBits N n S = tapeBits N.b n := if_pos hS2
  rw [e1, e2, e3]
  exact (h3 n S hn hS hS2).2

/-- **thm:below**, all numbers computed. -/
theorem below_uniform (H : BelowText O) : BelowUniform O := by
  intro B hB
  obtain ⟨b, κB, low⟩ := low_run H hB
  refine ⟨b, 2 * κB, fun c hc hc' => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ⌈1 / c⌉₊ := ⟨_, rfl⟩
  have r1 : 1 / c ≤ r := by rw [hr]; exact Nat.le_ceil _
  have c16 : 16 ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
  have r16 : 16 ≤ r := by exact_mod_cast c16.trans r1
  have r2 : (r : ℝ) ≤ 2 * (1 / c) := by have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / c)).le; rw [← hr] at this; linarith
  have r0 : (0 : ℝ) < r := by linarith
  have rc : 1 / (r : ℝ) ≤ c := by rw [div_le_iff₀ r0]; rw [div_le_iff₀ hc] at r1; linarith
  obtain ⟨κ, C, k, n₁, D, h1, h2, h3⟩ := low r r16
  obtain ⟨N, hN⟩ : ∃ N : UConsts, N = ⟨r, b, C, k, n₁, 0, 0, 0, 0, 1⟩ := ⟨_, rfl⟩
  have h4 := h3 N (by rw [hN]) (by rw [hN]) (by rw [hN]) (by rw [hN]) (by rw [hN])
  have nr : N.r = r := by rw [hN]
  have b0 := bitsC_nonneg N
  have s0 : 0 ≤ scratchK N.n₀ := Nat.cast_nonneg _
  have m0 : (0 : ℝ) ≤ numC N := Nat.cast_nonneg _
  refine ⟨N, κ, D + scratchK N.n₀ + numC N + bitsC N, by rw [hN], h1.trans ?_, fun n S hn hS hS2 => ?_⟩
  · have k0 : (0 : ℝ) ≤ κB := Nat.cast_nonneg _
    calc (κB : ℝ) * r ≤ κB * (2 * (1 / c)) := mul_le_mul_of_nonneg_left r2 k0
      _ = _ := by push_cast; ring
  intro L
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have n0 : (0 : ℝ) ≤ n := by linarith
  have L1 : 1 ≤ Real.logb 2 n := (PaperText.E.lg_le_log hn).2
  have L6 : (0 : ℝ) ≤ Real.logb 2 n ^ 6 := by positivity
  have k1 : (1 : ℝ) ≤ L := one_le_pow₀ L1
  have s1 : (1 : ℝ) ≤ S := (Real.one_le_rpow n1 (by linarith)).trans hS
  have S1 : 1 ≤ S := by exact_mod_cast s1
  have rt := root_one S1 ((Nat.le_self_pow two_ne_zero S).trans hS2)
  have q0 : (0 : ℝ) ≤ (n : ℝ) ^ (4 * c) * ((n : ℝ) / (S : ℝ) ^ 2) := by positivity
  have x1 : (n : ℝ) ≤ n * L := le_mul_of_one_le_right n0 k1
  have u1 : (1 : ℝ) ≤ S * L := one_le_mul_of_one_le_of_one_le s1 k1
  have v1 : (1 : ℝ) ≤ (√((n : ℝ) / S) + (n : ℝ) ^ (4 * c) * ((n : ℝ) / (S : ℝ) ^ 2)) * L := one_le_mul_of_one_le_of_one_le (by linarith) k1
  refine ⟨(uBits_le S hn).trans (mul_le_mul_of_nonneg_right (by linarith) L6), ?_⟩
  refine SharpBounds.more (D := D + scratchK N.n₀ + numC N) (given_up (by omega) (by omega) S1 ?_ x1 (by linarith) (by linarith)) (by linarith) (by linarith) (by linarith) (by linarith)
  by_cases small : n < N.n₀
  · exact (scratch_run (by omega) small B (n1.trans x1) u1 v1).more (by linarith) (by linarith) (by linarith) (by linarith)
  have le : ∀ {u v : ℝ}, u ≤ v → (n : ℝ) ^ u ≤ (n : ℝ) ^ v := fun h => Real.rpow_le_rpow_of_exponent_le n1 h
  have bd := h4 n S hn (not_lt.1 small) ((le (by linarith)).trans hS) hS2
  have := sharp_mono (A := 1) (X' := n * L) (U' := S * L) (V' := (√((n : ℝ) / S) + (n : ℝ) ^ (4 * c) * ((n : ℝ) / (S : ℝ) ^ 2)) * L) bd h2 (one_mul _).ge (one_mul _).ge (by
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le (by linarith)) (by positivity))) (by linarith))
  exact this.more (by linarith) (by linarith) (by linarith) (by linarith)

/-- **thm:above-third**, all numbers computed. -/
theorem above_uniform (H : BelowText O) : AboveUniform O := by
  intro B hB
  obtain ⟨b, κB, low⟩ := low_run H hB
  obtain ⟨q, hq⟩ : ∃ q, q = ⌈B⌉₊ := ⟨_, rfl⟩
  obtain ⟨K, x, κ₂, D₂, d2, wide⟩ := sharp_level hB
  rw [← hq] at wide
  refine ⟨b, 3 * κB + κ₂, fun ε hε hε' => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ⌈8 / 3 / ε⌉₊ := ⟨_, rfl⟩
  have r1 : 8 / 3 / ε ≤ r := by rw [hr]; exact Nat.le_ceil _
  have c16 : 16 ≤ 8 / 3 / ε := by rw [le_div_iff₀ hε]; linarith
  have r16 : 16 ≤ r := by exact_mod_cast c16.trans r1
  have r0 : (0 : ℝ) < r := by linarith
  have r2 : (r : ℝ) * ε ≤ 3 := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 / 3 / ε)).le
    rw [← hr] at h
    have := mul_le_mul_of_nonneg_right h hε.le
    rw [add_mul, div_mul_cancel₀ _ hε.ne'] at this
    linarith
  have rc : 1 / (r : ℝ) ≤ 3 / 8 * ε := by rw [div_le_iff₀ r0]; rw [div_le_iff₀ hε] at r1; linarith
  obtain ⟨κ, C, k, n₁, D, hκ, d1, h3⟩ := low r r16
  obtain ⟨N, hN⟩ : ∃ N : UConsts, N = ⟨r, b, C, k, n₁, K, x, q, 0, 1⟩ := ⟨_, rfl⟩
  have h4 := h3 N (by rw [hN]) (by rw [hN]) (by rw [hN]) (by rw [hN]) (by rw [hN])
  have nr : N.r = r := by rw [hN]
  have b0 := bitsC_nonneg N
  have s0 : 0 ≤ scratchK N.n₀ := Nat.cast_nonneg _
  have m0 : (0 : ℝ) ≤ numC N := Nat.cast_nonneg _
  refine ⟨N, max κ κ₂, 2 * D + D₂ + scratchK N.n₀ + numC N + bitsC N, by rw [hN], ?_, fun n S hn hx hS => ?_⟩
  · have k0 : (0 : ℝ) ≤ κB := Nat.cast_nonneg _
    have k2 : (0 : ℝ) ≤ κ₂ := Nat.cast_nonneg _
    have hκ' : (κ : ℝ) * ε ≤ 3 * κB := (mul_le_mul_of_nonneg_right hκ hε.le).trans (by nlinarith)
    rw [le_div_iff₀ hε]
    push_cast
    rcases le_total (κ : ℝ) κ₂ with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; linarith
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have n0 : (0 : ℝ) ≤ n := by linarith
  have L1 : 1 ≤ Real.logb 2 n := (PaperText.E.lg_le_log hn).2
  have L6 : (0 : ℝ) ≤ Real.logb 2 n ^ 6 := by positivity
  have k1 : (1 : ℝ) ≤ Real.logb 2 n ^ max κ κ₂ := one_le_pow₀ L1
  have kk : Real.logb 2 n ^ κ ≤ Real.logb 2 n ^ max κ κ₂ := pow_le_pow_right₀ L1 (le_max_left _ _)
  have k0 : 0 ≤ Real.logb 2 n ^ κ := by positivity
  have s1 : (1 : ℝ) ≤ S := (Real.one_le_rpow n1 (by linarith)).trans hx
  have S1 : 1 ≤ S := by exact_mod_cast s1
  have s0' : (0 : ℝ) ≤ S := by linarith
  have rt := root_one S1 hS
  intro L
  have x1 : (n : ℝ) ≤ n * L := le_mul_of_one_le_right n0 k1
  have u1 : (1 : ℝ) ≤ S * L := one_le_mul_of_one_le_of_one_le s1 k1
  have v1 : (1 : ℝ) ≤ √((n : ℝ) / S) * L := one_le_mul_of_one_le_of_one_le rt k1
  refine ⟨(uBits_le S hn).trans (mul_le_mul_of_nonneg_right (by linarith) L6), ?_⟩
  refine SharpBounds.more (D := 2 * D + D₂ + scratchK N.n₀ + numC N) (given_up (by omega) (by omega) S1 ?_ x1 (by linarith) (by linarith)) (by linarith) (by linarith) (by linarith) (by linarith)
  by_cases small : n < N.n₀
  · exact (scratch_run (by omega) small B (n1.trans x1) u1 v1).more (by linarith) (by linarith) (by linarith) (by linarith)
  have le : ∀ {u v : ℝ}, u ≤ v → (n : ℝ) ^ u ≤ (n : ℝ) ^ v := fun h => Real.rpow_le_rpow_of_exponent_le n1 h
  by_cases h : S ^ 2 ≤ n
  · have bd := h4 n S hn (not_lt.1 small) ((le (by linarith)).trans hx) h
    refine SharpBounds.more (D := D * 2) (sharp_mono bd d1 ?_ ?_ ?_) (by linarith) (by linarith) (by linarith) (by linarith)
    · have := mul_le_mul_of_nonneg_left kk n0
      linarith
    · have := mul_le_mul_of_nonneg_left kk s0'
      linarith
    · have h2 := second_term (by omega) hx
      have h3 : (n : ℝ) ^ (4 * (1 / r : ℝ)) * ((n : ℝ) / (S : ℝ) ^ 2) ≤ (n : ℝ) ^ (4 * (3 / 8 * ε)) * ((n : ℝ) / (S : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (le (by linarith)) (by positivity)
      calc _ ≤ (2 * √((n : ℝ) / S)) * Real.logb 2 n ^ κ := mul_le_mul_of_nonneg_right (by linarith) k0
        _ ≤ (2 * √((n : ℝ) / S)) * L := mul_le_mul_of_nonneg_left kk (by linarith)
        _ = _ := by ring
  · obtain ⟨e1, e2⟩ := run_high (O := O) (N := N) (S := S) (not_lt.1 small) (not_le.1 h)
    have e3 : uBits N n S = numBits q q n := by rw [hN]; exact if_neg h
    have e4 : tradeText N.K N.x N.q N.q S = tradeText K x q q S ∧ TradeStores N.K N.x N.q N.q S = TradeStores K x q q S := by rw [hN]; exact ⟨rfl, rfl⟩
    rw [e1, e2, e3, e4.1, e4.2]
    exact ((wide n S hn (not_le.1 h).le hS).2 _ (le_max_right _ _)).more (by linarith) (by linarith) (by linarith) (by linarith)

end RangeLIS.Short
