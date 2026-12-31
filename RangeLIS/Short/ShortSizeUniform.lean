import RangeLIS.Short.ShortUniformWith
import RangeLIS.Short.ShortSize
import RangeLIS.Short.ShortUniformThe

/-!
# Short proof, sizes 28: the program that computes its numbers

**Paper:** thm:main with `sec:limits`, "The size of the numbers".

`curveU O N` first computes `S`, `g` and the limits (`Setup`) and then runs the structure for them.  **`CurveUniformSized O Live`** has all clauses of `CurveUniform O`, for the same constants `N`, and:

| clause | says |
|---|---|
| `SetupIn` | the numbers that are computed at the start and kept are at most `(n + 2)^(C + k + 7)`, with the constants `C`, `k` of `N` |
| the states | after every operation, on every tape, the state is these numbers with the state of the structure `runU O N κ` |
| `a ≤ 1/2` | the structure is the frame with the outermost program, and `OuterSizes` holds |
| `a > 1/2` | it is the structure of one level, and `TradeSizes` holds |

For `n < N.n₀` it computes every answer from the array.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.PaperText.Below.Trade (tradeText)
open RangeLIS.PaperText.E (arr)
open RangeLIS.Curve
open RangeLIS.Curve.Top
open RangeLIS.Curve.Above

/-- The numbers of the start. -/
def SetupIn (M : ℕ) (κ : Setup) : Prop := (κ.n ≤ M ∧ κ.S ≤ M ∧ κ.g ≤ M) ∧ capsN M κ.cap

/-- **The sizes for `curveU`**, for one `n ≥ n₀`. -/
def UniformSizes (O : Nums → Outer) (Live : OuterProp O) (N : UConsts) (a B : ℝ) (n e : ℕ) : Prop :=
  let κ := (curveT N n).val
  let S := N.S n
  SetupIn ((n + 2) ^ (N.C + N.k + 7)) κ ∧
  (∀ (w : List Bool) (A : ℕ → ℤ) (π : BelowHalf.Policy) (t : ℕ), ((curveU O N).reach π t ((curveU O N).start w (arr n A)).val []).1 = ⟨κ, ((runU O N κ).reach π t ((runU O N κ).start w (arr n A)).val []).1⟩) ∧
  (a ≤ 1 / 2 → κ.g = gOf (1 / N.r) n ∧ runU O N κ = frameService (O ⟨S, κ.g, 2 * N.r⟩).maker N.b κ.cap ∧ OuterSizes O Live ⟨S, κ.g, 2 * N.r⟩ N.b n κ.cap B e) ∧
  (1 / 2 < a → runU O N κ = tradeText N.K N.x N.q N.q S ∧ TradeSizes N.K N.x N.q S n e)

/-- **thm:main for one program, with the sizes.** -/
def CurveUniformSized (O : Nums → Outer) (Live : OuterProp O) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (N : UConsts) (D : ℝ) (e : ℕ),
  (a ≤ 1 / 2 → ∀ n : ℕ, 2 ≤ n → N.n₀ ≤ n → N.S n ^ 2 ≤ n) ∧ (1 / 2 < a → ∀ n : ℕ, 2 ≤ n → N.n₀ ≤ n → n < N.S n ^ 2) ∧ ∀ n : ℕ, 2 ≤ n →
    ((uBits N n (N.S n) : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      SharpBounds (curveU O N) (curveStores O N) B D (uBits N n (N.S n)) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε))) ∧
    (N.n₀ ≤ n → UniformSizes O Live N a B n e)

variable {O : Nums → Outer} {Live : OuterProp O} {N : UConsts}

/-- Nothing of `CurveUniform` is lost. -/
theorem CurveUniformSized.uniform (h : CurveUniformSized O Live) : CurveUniform O := fun a ε B h1 h2 h3 h4 => by
  obtain ⟨N, D, e, s1, s2, h⟩ := h a ε B h1 h2 h3 h4
  exact ⟨N, D, s1, s2, fun n hn => (h n hn).1⟩

theorem uniform_states (n : ℕ) (w : List Bool) (A : ℕ → ℤ) (π : BelowHalf.Policy) (t : ℕ) :
    ((curveU O N).reach π t ((curveU O N).start w (arr n A)).val []).1 = ⟨(curveT N n).val, ((runU O N (curveT N n).val).reach π t ((runU O N (curveT N n).val).start w (arr n A)).val []).1⟩ := by
  have h := (with_run (P := curveT N) (F := runU O N) (n := n) w A).1
  show ((withNums (curveT N) (runU O N)).reach π t ((withNums (curveT N) (runU O N)).start w (arr n A)).val []).1 = _
  rw [h, with_reach]

/-- The numbers of the start are small. -/
theorem setup_in {n : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ N.r) (h : N.n₀ ≤ n) (Sn : N.S n ≤ n) : SetupIn ((n + 2) ^ (N.C + N.k + 7)) (curveT N n).val := by
  have hS : 1 ≤ N.S n := Nat.pow_pos two_pos
  obtain ⟨y, hy⟩ : ∃ y, y = n + 2 := ⟨_, rfl⟩
  have y2 : 2 ≤ y := by omega
  have cC : N.C ≤ y ^ N.C := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left y2 _)
  have up : ∀ {i j : ℕ}, i ≤ j → y ^ i ≤ y ^ j := fun h => Nat.pow_le_pow_right (by omega) h
  have y1 : y ≤ y ^ (N.C + N.k + 7) := Nat.le_self_pow (by omega) y
  have mul : ∀ i, i ≤ N.k + 7 → N.C * y ^ i ≤ y ^ (N.C + N.k + 7) := fun i hi =>
    (Nat.mul_le_mul_right _ cC).trans (by rw [← pow_add]; exact up (by omega))
  rw [curveT_val, ← hy]
  by_cases sq : N.S n ^ 2 ≤ n
  · obtain ⟨c1, c2, c3, c4, c5⟩ := cap_small (N := N) hn hS hr sq
    rw [capsT_val hn hS hr] at c1 c2 c3 c4 c5
    rw [setup_low h sq hn hS hr]
    rw [← hy] at c3 c4 c5
    refine ⟨⟨by show n ≤ _; omega, by show N.S n ≤ _; omega, c1.trans (by omega)⟩, ?_, c3.trans (mul _ (by omega)), c4.trans (mul _ (by omega)), c5.trans ?_⟩
    · refine c2.trans (le_trans ?_ (up (by omega : 3 ≤ N.C + N.k + 7)))
      calc 2 * n ^ 2 ≤ y * y ^ 2 := Nat.mul_le_mul y2 (Nat.pow_le_pow_left (by omega) 2)
        _ = y ^ 3 := by ring
    · calc N.C * (2 * y ^ (N.k + 5)) ≤ N.C * (y * y ^ (N.k + 5)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ y2)
        _ = N.C * y ^ (N.k + 6) := by ring
        _ ≤ _ := mul _ (by omega)
  · rw [setup_high h (not_le.1 sq)]
    exact ⟨⟨by show n ≤ _; omega, by show N.S n ≤ _; omega, Nat.zero_le _⟩, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem cube {n S : ℕ} (hn : 2 ≤ n) (h : n < S ^ 2) : n ^ 3 ≤ S ^ 7 := by
  have S1 : 1 ≤ S := Nat.pos_of_ne_zero fun e => by rw [e] at h; omega
  calc n ^ 3 ≤ (S ^ 2) ^ 3 := Nat.pow_le_pow_left h.le 3
    _ = S ^ 6 := (pow_mul _ _ _).symm
    _ ≤ S ^ 7 := Nat.pow_le_pow_right S1 (by omega)

/-- **The size theorem for the program that computes its numbers.** -/
theorem uniform_sized_of (H : OuterClaims O) (hL : RunSized O Live) : CurveUniformSized O Live := by
  intro a ε B ha ha1 hε hB
  obtain ⟨N, D, r1, D0, ⟨n₁, l₁, e, he⟩, rg, s1, s2, h⟩ := curve_run_with (O := O) (Extra := LowSizes O Live) (fun B hB => by
    obtain ⟨b, κB, h⟩ := below_full H hL B hB
    refine ⟨b, κB, fun c hc hc' => ?_⟩
    obtain ⟨κ, C, k, n₀, D, e, g1, g2, g3⟩ := h c hc hc'
    exact ⟨κ, C, k, n₀, D, g1, g2, fun n S a1 a2 a3 => (g3 n S a1 a2 a3).1, e, fun n S a1 a2 a3 => (g3 n S a1 a2 a3).2⟩) a ε B ha ha1 hε hB
  obtain ⟨e', he'⟩ := PaperText.Below.Trade.tradeText_small
  have b0 := bitsC_nonneg N
  have m0 : (0 : ℝ) ≤ numC N := Nat.cast_nonneg _
  -- the bounds of the chosen structure pass over
  have bounds : ∀ n : ℕ, 2 ≤ n → (uBits N n (N.S n) : ℝ) ≤ (D + numC N + bitsC N) * Real.logb 2 n ^ 6 ∧
      SharpBounds (curveU O N) (curveStores O N) B (D + numC N + bitsC N) (uBits N n (N.S n)) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε)) := fun n hn => by
    refine ⟨(uBits_le _ hn).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), ?_⟩
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have x1 : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by simpa using Real.rpow_le_rpow_of_exponent_le n1 (by linarith : (1 : ℝ) ≤ 1 + ε)
    exact (with_bounds (h n hn) (by positivity) (by positivity) (by positivity) (num_pay (by omega) x1 (curve_cost (by omega) r1)) m0).more (by linarith) (by positivity) (by positivity) (by positivity)
  have low : a ≤ 1 / 2 → ∀ n, 2 ≤ n → N.n₀ ≤ n → let κ := (curveT N n).val
      κ.g = gOf (1 / N.r) n ∧ runU O N κ = frameService (O ⟨N.S n, κ.g, 2 * N.r⟩).maker N.b κ.cap ∧ OuterSizes O Live ⟨N.S n, κ.g, 2 * N.r⟩ N.b n κ.cap B e := fun ca n hn l => by
    have sq := s1 ca n hn l
    have q := he n (N.S n) hn (rg n hn l).1 sq (l₁.trans l)
    rw [hOf_inv r1] at q
    rw [curveT_val, setup_low l sq (by omega) (Nat.pow_pos two_pos) r1]
    exact ⟨rfl, rfl, q⟩
  have high : 1 / 2 < a → ∀ n, 2 ≤ n → N.n₀ ≤ n → runU O N (curveT N n).val = tradeText N.K N.x N.q N.q (N.S n) ∧ TradeSizes N.K N.x N.q (N.S n) n e' := fun ca n hn l => by
    have sq := s2 ca n hn l
    refine ⟨by rw [curveT_val]; exact (run_high l sq).1, ?_⟩
    intro A hA bits π hπ s
    subst hA
    exact he' N.K N.x N.q N.q _ A (PaperText.Below.Trade.Fit.of hn (rg _ hn l).2 (cube hn sq)) bits π hπ s
  by_cases ca : a ≤ 1 / 2
  · exact ⟨N, _, e, s1, s2, fun n hn => ⟨bounds n hn, fun l => ⟨setup_in (by omega) r1 l (rg n hn l).2, uniform_states n, fun _ => low ca n hn l, fun c => absurd ca (not_le.2 c)⟩⟩⟩
  · exact ⟨N, _, e', s1, s2, fun n hn => ⟨bounds n hn, fun l => ⟨setup_in (by omega) r1 l (rg n hn l).2, uniform_states n, fun c => absurd c ca, fun c => high c n hn l⟩⟩⟩

end RangeLIS.Short
