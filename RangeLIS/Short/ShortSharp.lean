import RangeLIS.Short.ShortFramePrompt

/-!
# Short proof, composition: the bounds of one theorem

**`SharpBounds`**: `CurveBounds` of the finished proof and, as the theorems of the text say, "for every `t` the first `t` assignments take `O(t U)` time together" for **every** outcome (`Prompt`).
`sharp_mono`, `SharpBounds.more`, `sharp_scratch`, `sharp_trade`: as `bounds_mono`, `CurveBounds.more`, `scratch_bounds`, `trade_to`.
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

/-- **The bounds of a theorem**: `X` for preprocessing and space, `U` for an assignment, `V` for a query, up to the constant `D`.  (In `CurveBounds` the first `m` assignments get `D (X + m U)`; the second half says `D m U`.) -/
def SharpBounds (S : Service (List Bool)) (St : Stored) (B D : ℝ) (nb n : ℕ) (X U V : ℝ) : Prop := CurveBounds S St B D nb n X U V ∧ Prompt S D nb n U

/-- Greater bounds, a greater constant. -/
theorem bounds_mono {S : Service (List Bool)} {St : Stored} {B D A X U V X' U' V' : ℝ} {nb n : ℕ} (h : CurveBounds S St B D nb n X U V) (hD : 0 ≤ D) (hX : X ≤ A * X') (hU : U ≤ A * U') (hV : V ≤ A * V') :
    CurveBounds S St B (D * A) nb n X' U' V' := fun A₀ adv valid => by
  obtain ⟨h1, h2⟩ := h A₀ adv valid
  have g : ∀ {y y' : ℝ}, y ≤ A * y' → D * y ≤ D * A * y' := fun hy => (mul_le_mul_of_nonneg_left hy hD).trans_eq (by ring)
  refine ⟨h1, fun w hw => ?_⟩
  obtain ⟨s1, s2⟩ := h2 w hw
  refine ⟨s1.trans (g hX), fun t => ?_⟩
  obtain ⟨⟨M, m1, m2⟩, q, a⟩ := s2 t
  refine ⟨⟨M, m1.trans (g hX), m2⟩, fun x hx l r e => (q x hx l r e).trans (g hV), fun m => (a m).trans (g ?_)⟩
  have := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg (α := ℝ) m)
  calc X + m * U ≤ A * X' + m * (A * U') := add_le_add hX this
    _ = _ := by ring

/-- The bounds of paper 2 in the form of `CurveBounds`. -/
theorem trade_to {S : Service (List Bool)} {St : ℕ → Stored} {B D U V : ℝ} {C a n : ℕ} (h : PaperText.Below.Trade.Bounds S (St 0) B D C a n U V) (hn : 2 ≤ n) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    CurveBounds S (St 0) B |D| (numBits a a n) n (n * Real.logb 2 n ^ C) (U * Real.logb 2 n ^ C) (V * Real.logb 2 n ^ C) := fun A adv valid => by
  obtain ⟨g1, g2⟩ := h A adv valid
  have L1 : 1 ≤ Real.logb 2 n := (PaperText.E.lg_le_log hn).2
  obtain ⟨L, hL⟩ : ∃ L, L = Real.logb 2 n ^ C := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have g : ∀ y : ℝ, 0 ≤ y → D * y * L ≤ |D| * (y * L) := fun y hy => (by ring : D * y * L = D * (y * L)).trans_le (mul_le_mul_of_nonneg_right (le_abs_self D) (mul_nonneg hy L0))
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [← hL] at g2 ⊢
  refine ⟨g1, fun w hw => ?_⟩
  obtain ⟨c1, c2⟩ := g2 w hw
  refine ⟨c1.trans (g _ n0), fun t => ?_⟩
  obtain ⟨⟨M, m1, m2⟩, q, as⟩ := c2 t
  refine ⟨⟨M, m1.trans (g _ n0), m2⟩, fun y hy l r e => (q y hy l r e).trans (g _ hV), fun m => (as m).trans ?_⟩
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc (m : ℝ) * (D * U * L) ≤ m * (|D| * (U * L)) := mul_le_mul_of_nonneg_left (g _ hU) m0
    _ = |D| * (m * (U * L)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by have : 0 ≤ (n : ℝ) * L := mul_nonneg n0 L0
                                           linarith) (abs_nonneg D)

theorem SharpBounds.more {S : Service (List Bool)} {St : Stored} {B D D' X U V : ℝ} {nb n : ℕ} (h : SharpBounds S St B D nb n X U V) (hD : D ≤ D') (hX : 0 ≤ X) (hU : 0 ≤ U) (hV : 0 ≤ V) : SharpBounds S St B D' nb n X U V :=
  ⟨h.1.more hD hX hU hV, h.2.more hD hU⟩

theorem sharp_mono {S : Service (List Bool)} {St : Stored} {B D A X U V X' U' V' : ℝ} {nb n : ℕ} (h : SharpBounds S St B D nb n X U V) (hD : 0 ≤ D) (hX : X ≤ A * X') (hU : U ≤ A * U') (hV : V ≤ A * V') :
    SharpBounds S St B (D * A) nb n X' U' V' := ⟨bounds_mono h.1 hD hX hU hV, h.2.mono hD hU⟩

theorem sharp_scratch {n n₀ nb : ℕ} (hn : 1 ≤ n) (h : n < n₀) (B : ℝ) {X U V : ℝ} (hX : 1 ≤ X) (hU : 1 ≤ U) (hV : 1 ≤ V) : SharpBounds (smallText n).S (smallText n).stored B (scratchK n₀) nb n X U V :=
  ⟨scratch_bounds hn h B hX hU hV, prompt_scratch hn h hU⟩

theorem sharp_trade {S : Service (List Bool)} {St : ℕ → Stored} {B D U V : ℝ} {C a n : ℕ} (h : PaperText.Below.Trade.Bounds S (St 0) B D C a n U V) (hn : 2 ≤ n) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    SharpBounds S (St 0) B |D| (numBits a a n) n (n * Real.logb 2 n ^ C) (U * Real.logb 2 n ^ C) (V * Real.logb 2 n ^ C) :=
  ⟨trade_to h hn hU hV, (prompt_trade h).more (le_abs_self D) (mul_nonneg hU (pow_nonneg (zero_le_one.trans (PaperText.E.lg_le_log hn).2) _))⟩

end RangeLIS.Short
