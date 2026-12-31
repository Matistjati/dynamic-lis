import RangeLIS.Short.ClaimsAll
import RangeLIS.Short.ShortSizeCurve

/-!
# Short proof, sizes 4: **the theorem for the whole curve with the size of the stored numbers**

**Paper:** `sec:limits`: "all numbers that we store are slots, heights, dates, scores, weights, and sums of polynomially many numbers `±1`, or multiples of the number `Ω`, which are polynomial in `n`."  Counterpart of `Curve.Size.curve_sized_of` of the finished proof.

**`curve_sized_of`**: for all real `0 < a ≤ 1`, `ε > 0`, `B ≥ 1` there are constants `N`, `D` and one exponent `e` such that the bounds of thm:main hold for every `n ≥ 2` and, for the same program and every `n ≥ max n₀ n₁`:

| `a` | what holds |
|---|---|
| `a ≤ 1/2` | `OuterSizes`: (1) on **every** tape, after every `t` operations, all numbers of the file and of the frame are at most `(n+t+2)^e`; (2) with probability at least `1 - n^(-B)`, for `t ≤ n^B`, all answers are right and after each `s ≤ t` operations `Live` holds for the outermost group with the bound `(n+s+2)^e` |
| `a > 1/2` | `trade_sized` of paper 2 for the program `tradeText`: on every tape all stored numbers are at most `(n+2)^e`, limits and credit at most `2^9 K lg^x n · n` |

`Live` is any statement with `RunSized`; what is proved of the outermost group so far is in `ShortSizeRoot.lean`.

**NOT in the theorem**: the values of the array; lengths of lists and arrays; numbers during one operation; numbers held by functions in the state; the group on a tape that is not good; `n < max n₀ n₁`, where the state is the array alone (`n < n₁`, or `n < n₀` with `a ≤ 1/2`).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.PaperText.Below.Trade (tradeText)
open RangeLIS.Curve
open RangeLIS.Curve.Top

/-- The sizes for `a ≤ 1/2`. -/
def LowSizes (O : Nums → Outer) (Live : OuterProp O) : Extras := fun B b c C k n₀ => ∃ e : ℕ, ∀ n S : ℕ, 2 ≤ n → (n : ℝ) ^ (3 * c) ≤ S → S ^ 2 ≤ n → n₀ ≤ n → OuterSizes O Live ⟨S, gOf c n, hOf c⟩ b n (belowCaps C k (gOf c n) n S) B e

/-- The sizes for `a > 1/2`: `trade_sized` of paper 2 for one `n`. -/
def TradeSizes (K x a S n e : ℕ) : Prop := ∀ A : List ℤ, A.length = n → ∀ (bits : List Bool) (π : BelowHalf.Policy), π.Valid n → ∀ s : ℕ,
  let r := (tradeText K x a a S).reach π s ((tradeText K x a a S).start bits A).val []
  PaperText.Below.Trade.stateQ (PaperText.Below.Trade.leafN PaperText.Below.Trade.rowWords) PaperText.Below.Trade.lowWords PaperText.Below.Trade.highWords (((n : ℤ) + 2) ^ e) (2 ^ 9 * (K * PivotAlg.lg n ^ x * n)) r.1

/-- **The whole curve with the sizes.** -/
def CurveSized (O : Nums → Outer) (Live : OuterProp O) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (N : Consts) (D : ℝ) (e : ℕ), (1 / 2 < a → 1 / 2 ≤ a - N.c) ∧ ∀ n : ℕ, 2 ≤ n →
  ((shortBits N a n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
    SharpBounds (shortText O N a n) (ShortStores O N a n) B D (shortBits N a n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε))) ∧
  (N.n₁ ≤ n → (a ≤ 1 / 2 → N.n₀ ≤ n → let S := N.S a n
      shortText O N a n = frameService (O ⟨S, gOf N.c n, hOf N.c⟩).maker N.b (belowCaps N.C N.k (gOf N.c n) n S) ∧ OuterSizes O Live ⟨S, gOf N.c n, hOf N.c⟩ N.b n (belowCaps N.C N.k (gOf N.c n) n S) B e) ∧
    (1 / 2 < a → shortText O N a n = tradeText N.K N.x N.q N.q (N.S a n) ∧ TradeSizes N.K N.x N.q (N.S a n) n e))

theorem curve_sized_of {O : Nums → Outer} (H : OuterClaims O) {Live : OuterProp O} (hL : RunSized O Live) : CurveSized O Live := by
  intro a ε B h1 h2 h3 h4
  obtain ⟨N, D, ⟨e, he⟩, root, rg, h⟩ := curve_full (O := O) (Extra := LowSizes O Live) (fun B hB => by
    obtain ⟨b, κB, h⟩ := below_full H hL B hB
    refine ⟨b, κB, fun c hc hc' => ?_⟩
    obtain ⟨κ, C, k, n₀, D, e, g1, g2, g3⟩ := h c hc hc'
    exact ⟨κ, C, k, n₀, D, g1, g2, fun n S a1 a2 a3 => (g3 n S a1 a2 a3).1, e, fun n S a1 a2 a3 => (g3 n S a1 a2 a3).2⟩) a ε B h1 h2 h3 h4
  obtain ⟨e', he'⟩ := PaperText.Below.Trade.tradeText_small
  by_cases ca : a ≤ 1 / 2
  · refine ⟨N, D, e, root, fun n hn => ⟨h n hn, fun l => ⟨fun _ l₀ => ⟨?_, ?_⟩, fun c => absurd ca (not_le.2 c)⟩⟩⟩
    · unfold shortText belowSized
      rw [if_neg (by omega), if_pos ca, if_neg (by omega)]
    · obtain ⟨r1, r2⟩ := (rg n hn l).1 ca
      exact he n _ hn r1 r2 l₀
  · refine ⟨N, D, e', root, fun n hn => ⟨h n hn, fun l => ⟨fun c => absurd c ca, fun c => ⟨?_, ?_⟩⟩⟩⟩
    · unfold shortText
      rw [if_neg (by omega), if_neg ca]
    · intro A hA bits π hπ s
      subst hA
      exact he' N.K N.x N.q N.q _ A ((rg _ hn l).2 c) bits π hπ s

/-- **For the whole program**, from the pieces. -/
theorem short_sized_of {P : Pieces} (h : P.Ok) {Live : OuterProp P.all.outer} (hL : RunSized P.all.outer Live) : CurveSized P.all.outer Live := curve_sized_of (outer_claims (Pieces.ok h)) hL

end RangeLIS.Short
