import RangeLIS.Curve.OOpenGood

/-!
# The text word for word, §16.3: openings; **`lem_opening`** (lem:opening)

**Paper:** `lem:opening`.

| the text | here |
|---|---|
| the low rectangle at `τ₀` | `Z : Low` (starts `Z.a … Z.μ`, ends `Z.μ … Z.b`, the points `Z.P`; its events are not used): the date `τ₀` is `false` |
| "a forward row of groups, and for the divider a row of the turned part"; `q` | the cuts of `Z` with `Z.g` groups, the cuts `cut'` with `g'` groups; the text has one `q` for both |
| the terms of a group with their legs and scores read directly at the price `κ` | `Block`, `RowBlocks`: the terms `0 … N-1` of a group with their operations; `t` bounds the terms over one site or end |
| "the high rectangles of these groups are dense" | field `covered` of `Block.Good`: every pair `(x, z)` has a term that offers `T(x, z)` |
| `|G|`, the terms and pivots with repetitions | `Block.weight`: `1 + (number of pivots)` for each term |
| "all solvers of tab:desk for the inputs of `τ₀`" | `Kept.Is`: for every input and every term the solver with the normalised weights `ω_i(x) - ω_i(x')`, and the profile at the entrance |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.Curve.Low

/-- **lem:opening (Opening).**  "Suppose that at `τ₀` the high rectangles of these groups are dense, and that the transfers of all their leaves and low rectangles and both legs of all their pivots are read directly.  Then all solvers of tab:desk for the inputs of `τ₀`, the profiles of all inputs at all cuts, and `T_{τ₀}` on the rectangle, readable directly and as `≲ 1 + V'` signed rectangles, are found in `≲ ∑_G |G| + (1+q)(1+V')` time.  The time does not depend on the number of starts."

The program is `openT`.  In order: the solvers and entrance profiles of the turned row, those of the forward row, the profiles behind the last group, the divider, the rectangles (at most `2V' + 1`) whose sum is `T_{τ₀}` on all starts `Z.a … Z.μ` and ends `Z.μ … Z.b`, with their direct read and their prepared test, and the time, in which the number `Z.μ - Z.a` of starts does not occur (only `lg n`, with `n` at least the number of sites). -/
theorem lem_opening : ∃ c₀ e₀ : ℕ, ∀ (σ : Type) (n κ t V' : ℕ) (Z : Low) (g' : ℕ) (cut' : ℕ → ℤ) (back front : List (Block σ)) (I I' : ℕ → ℕ → σ → (ℤ → ℤ) → Prop) (cand cand' : ℕ → ℕ → ℤ → ℤ → ℤ → Prop) (r r' : ℕ → ℕ → ℕ),
    Z.Ok → Turned Z g' cut' → Z.b - Z.a ≤ n → V' ≤ n → Z.T false Z.a Z.b ≤ V' →
    RowBlocks (Z.back g' cut').row back I' cand' n κ t r' (2 * V') → RowBlocks Z.row front I cand n κ t r (2 * V') →
    let O := Low.openT Z.a Z.μ Z.b back front
    let K := c₀ * lg n ^ e₀
    let T := Z.T false
    (∀ k (hk : k < back.length), ∃ D, O.val.back[k]? = some D ∧ D.Is back[k] (I' k) 0 0 0 (Z.μ - Z.a) ((Z.back g' cut').row.F k false) K) ∧
    (∀ k (hk : k < front.length), ∃ D, O.val.front[k]? = some D ∧ D.Is front[k] (I k) Z.a Z.μ Z.a Z.b (Z.row.F k false) K) ∧
    (famReadT O.val.exit).Reads (full Z.a Z.μ Z.a Z.b) (Z.row.F Z.g false) K ∧
    (famReadT O.val.turn).Reads (full 0 0 0 (Z.μ - Z.a)) ((Z.back g' cut').row.F g' false) K ∧
    ((∀ x ∈ O.val.rects, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) ∧ O.val.rects.length ≤ 2 * V' + 1) ∧
    (∀ i z, Z.a ≤ i → i ≤ Z.μ → Z.μ ≤ z → z ≤ Z.b → rectSum O.val.rects i z = T i z ∧ (O.val.index.readT i z).val = T i z ∧ (O.val.index.readT i z).cost ≤ K) ∧
    Exact O.val.index.testT (full Z.a Z.μ Z.μ Z.b) T K ∧
    O.cost ≤ K * ((κ + 1) * (t + 1)) * (((∑ k : Fin back.length, back[k].weight (r' k)) + ∑ k : Fin front.length, front[k].weight (r k)) + (1 + Z.g + g') * (1 + V')) := by
  obtain ⟨P, hP⟩ := openGood
  refine ⟨P.c, P.e, fun σ n κ t V' Z g' cut' back front I I' cand cand' r r' h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  intro O K T
  have eK : P.unit n 0 = K := by unfold Price.unit; ring
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hP σ n κ t V' Z g' cut' back front I I' cand cand' r r' h1 h2 h3 h4 h5 h6 h7
  rw [eK] at a1 a2 a3 a4 a7 a8
  refine ⟨a1, a2, a3, a4, ⟨a5, a6⟩, fun i z b1 b2 b3 b4 => a7 i z (feas_full.2 ⟨⟨b1, b2⟩, b3, b4⟩), a8, a9.trans (le_of_eq ?_)⟩
  show P.c * lg n ^ P.e * (κ + 1) * (t + 1) * _ = P.c * lg n ^ P.e * ((κ + 1) * (t + 1)) * _
  ring

end RangeLIS.Curve.Text
