import RangeLIS.Short.ShortFrameTime

/-!
# Short proof, the frame, part 5: the statement about the first assignments

**Paper:** `thm:one-level`, `thm:below`, `thm:above-third`: "For every outcome of the random bits … for every `t` the first `t` assignments take `O(t S log^κ n)` time together."

* **`Prompt`**: this, on every tape, for every number `m` of assignments: no term for the preprocessing.
* `Prompt.up`, `Prompt.more`: greater bounds; `prompt_scratch`: small `n`; `prompt_trade`: the bounds of paper 2, which are of this form.
* `sum_start'`, `sum_prompt`: the constants.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open DynLIS.CubeOuter (lg)
open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (tapes numBits)
open RangeLIS.PaperText.E (Adversary assignTimes arr)
open RangeLIS.Curve
open RangeLIS.Curve.Top
open RangeLIS.Curve.Above (smallText)

/-- **The first `m` assignments take at most `D m U` steps together**, for every `m`, on every tape and against every adversary. -/
def Prompt (S : Service (List Bool)) (D : ℝ) (nb n : ℕ) (U : ℝ) : Prop := ∀ (A : ℕ → ℤ) (adv : Adversary), (∀ seen, (adv seen).In n) → ∀ w ∈ tapes nb, ∀ t m : ℕ,
  (((assignTimes (PaperText.E.play S adv t (S.start w (arr n A)).val A [])).take m).sum : ℝ) ≤ D * (m * U)

theorem Prompt.up {S : Service (List Bool)} {D D' U U' : ℝ} {nb n : ℕ} (h : Prompt S D nb n U) (q : D * U ≤ D' * U') : Prompt S D' nb n U' := fun A adv valid w hw t m =>
  (h A adv valid w hw t m).trans (by
    calc D * (m * U) = m * (D * U) := by ring
      _ ≤ m * (D' * U') := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg _)
      _ = _ := by ring)

theorem Prompt.more {S : Service (List Bool)} {D D' U : ℝ} {nb n : ℕ} (h : Prompt S D nb n U) (q : D ≤ D') (hU : 0 ≤ U) : Prompt S D' nb n U := h.up (mul_le_mul_of_nonneg_right q hU)

/-- As `bounds_mono`. -/
theorem Prompt.mono {S : Service (List Bool)} {D K U U' : ℝ} {nb n : ℕ} (h : Prompt S D nb n U) (hD : 0 ≤ D) (hU : U ≤ K * U') : Prompt S (D * K) nb n U' :=
  h.up ((mul_le_mul_of_nonneg_left hU hD).trans_eq (by ring))

/-- For small `n`. -/
theorem prompt_scratch {n n₀ nb : ℕ} (hn : 1 ≤ n) (h : n < n₀) {U : ℝ} (hU : 1 ≤ U) : Prompt (smallText n).S (scratchK n₀) nb n U := fun A adv valid w _ t m => by
  have k1 : (1 : ℝ) ≤ scratchK n₀ := by
    have : 1 ≤ n₀ * lg n₀ := Nat.mul_pos (by omega) (Nat.succ_pos _)
    unfold scratchK; exact_mod_cast (by omega : 1 ≤ 30 * (n₀ * lg n₀))
  have c : (((assignTimes (PaperText.E.play (smallText n).S adv t (((smallText n).S).start w (arr n A)).val A [])).take m).sum : ℝ) ≤ m := by exact_mod_cast (scratch_play hn valid t A []).2.2 m
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  calc _ ≤ (m : ℝ) := c
    _ ≤ m * U := le_mul_of_one_le_right m0 hU
    _ ≤ _ := le_mul_of_one_le_left (by positivity) k1

/-- The bounds of paper 2. -/
theorem prompt_trade {S : Service (List Bool)} {St : PaperText.Below.Trade.Stored} {B D U V : ℝ} {C a n : ℕ} (h : PaperText.Below.Trade.Bounds S St B D C a n U V) :
    Prompt S D (numBits a a n) n (U * Real.logb 2 n ^ C) := fun A adv valid w hw t m => ((((h A adv valid).2 w hw).2 t).2.2 m).trans_eq (by ring)

/-! ### The constants -/

theorem sum_start' {d T v g X V : ℕ} (h0 : 1 ≤ v) (h1 : g ≤ v) (h2 : X ≤ (10 * d + 7) * v) (h3 : V ≤ T * v) : 232 * g + X + 3 * V + 1 ≤ (10 * d + 2000 + 8 * T) * v := by
  have e1 : (10 * d + 2000 + 8 * T) * v = 10 * (d * v) + 2000 * v + 8 * (T * v) := by ring
  have e2 : (10 * d + 7) * v = 10 * (d * v) + 7 * v := by ring
  omega

theorem sum_prompt {d T v g U m : ℕ} (h1 : 1 ≤ v) (h2 : g ≤ v) (h4 : U ≤ T * v) : m * (1300 * g + 3 * U + 1) ≤ (10 * d + 2000 + 8 * T) * (m * v) := by
  have a : 1300 * g + 3 * U + 1 ≤ (10 * d + 2000 + 8 * T) * v := by
    have e1 : (10 * d + 2000 + 8 * T) * v = 10 * (d * v) + 2000 * v + 8 * (T * v) := by ring
    omega
  exact (Nat.mul_le_mul_left m a).trans_eq (by ring)

end RangeLIS.Short
