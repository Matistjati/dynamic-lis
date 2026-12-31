import RangeLIS.Curve.ETopDefs
import RangeLIS.Curve.DFile
import RangeLIS.Curve.ERightClaims

/-!
# The whole structure, part 1: the tape

**Paper:** a statement of the longer text (`thm:main`), `sec:epochs`.

* `drawT_val`: the words of a tape are an outcome of B3; `drawT_cost`, `draws_le`: polylogarithmic.
* **`prob_words`**: a property of the words has on the fair bits the probability that B3 gives it.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open Steps
open RangeLIS.BelowHalf.Odds (wordsS tapes mem_tapes card_tapes card_words length_words wordsS_cost size_eq wordBits)
open RangeLIS.SqrtIndel (digitsS digitsS_spec)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.Below (bits Omega Pr num)
open DynLIS.CubeOuter (lg)

theorem size_bits (n : ℕ) : Nat.size (64 * n + 127) = bits n := size_eq n

theorem drawT_val (B n : ℕ) (w : List Bool) : (drawT B n w).val = (wordsS (bits n) (Sample.draws B n) w).val := by
  simp only [drawT, val_bind, (digitsS_spec _).1, size_bits]; rfl

theorem drawT_cost (B n : ℕ) (w : List Bool) : (drawT B n w).cost ≤ Sample.draws B n * (bits n + 2) + bits n + 3 := by
  have := wordsS_cost (bits n) (Sample.draws B n) w
  simp only [drawT, cost_bind, cost_tick, (digitsS_spec _).1, (digitsS_spec _).2, size_bits]
  change 1 + (bits n + 1 + (wordsS (bits n) (Sample.draws B n) w).cost) ≤ _
  omega

theorem drawT_length (B n : ℕ) (w : List Bool) : (drawT B n w).val.length = Sample.draws B n := by rw [drawT_val, length_words]

/-- `Q ≤ c lg^5 n` and `L ≤ 7 lg n`. -/
theorem draws_le (B n : ℕ) : Sample.draws B n ≤ 16 * (3 * B + 20) * 7 ^ 5 * lg n ^ 5 := by
  unfold Sample.draws
  calc _ ≤ 16 * (3 * B + 20) * (7 * lg n) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Rates.bits_le n) 5)
    _ = _ := by ring

theorem tapeBits_le (B n : ℕ) : tapeBits B n ≤ 16 * (3 * B + 20) * 7 ^ 6 * lg n ^ 6 := by
  unfold tapeBits
  calc _ ≤ 16 * (3 * B + 20) * 7 ^ 5 * lg n ^ 5 * (7 * lg n) := Nat.mul_le_mul (draws_le B n) (Rates.bits_le n)
    _ = _ := by ring

/-- More outcomes, more probability. -/
theorem prob_more {Ω : Type} (space : Finset Ω) {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : prob space p ≤ prob space q := by
  classical
  unfold prob
  gcongr
  exact h _

open Classical in
/-- **The words of a random tape are the random integers of B3.** -/
theorem prob_words (B n : ℕ) (q : List ℕ → Prop) : prob (tapes (tapeBits B n)) (fun w => q (drawT B n w).val) = Pr {χ : Omega (Sample.draws B n) (bits n) | q (List.ofFn (num χ))} := by
  unfold prob Pr
  simp only [drawT_val]
  have h := card_words (Sample.draws B n) (bits n) q
  have e1 : (tapes (tapeBits B n)).card = Fintype.card (Omega (Sample.draws B n) (bits n)) := by
    rw [card_tapes, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.mul_comm]; rfl
  have e2 : Nat.card {χ : Omega (Sample.draws B n) (bits n) | q (List.ofFn (num χ))} = ((Finset.univ : Finset (Omega (Sample.draws B n) (bits n))).filter fun χ => q (List.ofFn (num χ))).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
  rw [e1, e2]
  refine congrArg₂ _ (congrArg _ ?_) rfl
  convert h using 2 <;> (ext x; simp only [Finset.mem_filter]; rfl)

end RangeLIS.Curve.Top
