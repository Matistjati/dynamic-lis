import RangeLIS.Curve.KAboveMain

/-!
# Above one third: the first `m` assignments without the term `n`, from `m ≥ n/S` on

**Paper:** `thm:above-third`.

`AboveText` bounds the setup by `D n L^κ` alone, and the first `m` assignments by `D (n + m S) L^κ`.  **`above_late`**: so for every `m ≥ n/S` the first `m` assignments take at most `2 |D| m S L^κ` time.
For `m < n/S` this does not follow from `Ind.Parts`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Above

open RangeLIS.BelowHalf.Odds (tapes)
open RangeLIS.PaperText.E (Adversary arr assignTimes)
open RangeLIS.Curve.Top

/-- **The bound of the text for every `m ≥ n/S`**, on every tape. -/
theorem above_late {P : BelowHalf.Service (List Bool)} {St : PaperText.Below.Trade.Stored} {B D L V : ℝ} {nb n S : ℕ} (h : CurveBounds P St B D nb n (n * L) (S * L) V) (hL : 0 ≤ L)
    (A : ℕ → ℤ) {adv : Adversary} (valid : ∀ seen, (adv seen).In n) {w : List Bool} (hw : w ∈ tapes nb) (t : ℕ) {m : ℕ} (hm : n ≤ m * S) :
    (((assignTimes (PaperText.E.play P adv t (P.start w (arr n A)).val A [])).take m).sum : ℝ) ≤ m * (2 * |D| * (S * L)) := by
  have a := (((h A adv valid).2 w hw).2 t).2.2 m
  have hm' : (n : ℝ) ≤ m * S := by exact_mod_cast hm
  have p : (0 : ℝ) ≤ n * L + m * (S * L) := by positivity
  calc _ ≤ D * (n * L + m * (S * L)) := a
    _ ≤ |D| * (n * L + m * (S * L)) := mul_le_mul_of_nonneg_right (le_abs_self D) p
    _ ≤ |D| * (2 * (m * S * L)) := mul_le_mul_of_nonneg_left (by have := mul_le_mul_of_nonneg_right hm' hL; linarith) (abs_nonneg D)
    _ = _ := by ring

end RangeLIS.Curve.Above
