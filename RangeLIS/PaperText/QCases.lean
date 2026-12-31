import RangeLIS.PaperText.QFinal
import RangeLIS.PaperText.FWholeSame

/-!
# Single exponents out of `ThmTrade`

`AtPower P St B α U W`: the program with `S = ⌈n^α⌉` takes `Õ(n^U)` for an assignment on average and `Õ(n^W)` for a query, for every `n ≥ 2`, with all other parts of `Bounds`.

* **`four_ninths`**: `α = 4/9` (`S = R⁴` up to constants) gives `n^(4/9)` for both: the exponents of `thm:below`.
* **`below_text`**: this case in the words of `BelowText` (`thm:below` for the whole program, `LAll.lean`), word by word.  The only difference: the program is given the number `S = ⌈n^(4/9)⌉`.
  Its second probability (all answers right **and** equal to those of `Whole.play (Whole.textPar n)`) is **no link between the program and the text**: it follows from the first one, since both give the right answers (`same_answers`), so it holds for every program that is right.
  That abstract run also has the sizes of the older version of the text (`R` a power of 2, `G = R³`), not those of `tradeText`.
* `seven_fifteenths`: `(7/15, 4/15)`, where the two terms of the query are equal.  `half`: `(1/2, 1/4)`.  `three_sevenths`: `(3/7, 4/7)`.
-/

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Odds (numBits)

def AtPower (P : Prog) (St : StoredQ) (B α U W : ℝ) : Prop :=
  ∃ (K e C : ℕ) (D : ℝ), let a := ⌈B⌉₊
    ∀ n : ℕ, 2 ≤ n → let S := ⌈(n : ℝ) ^ α⌉₊
      (numBits a a n : ℝ) ≤ D * Real.logb 2 n ^ 2 ∧ Bounds (P K e a a S) (St K e a a S) B D C a n ((n : ℝ) ^ U) ((n : ℝ) ^ W)

variable {P : Prog} {St : StoredQ} {B : ℝ}

theorem at_power (h : TradePowers P St B) {α W : ℝ} (h1 : 3 / 7 ≤ α) (h2 : α ≤ 1) (hW : max (4 - 8 * α) ((1 - α) / 2) = W) : AtPower P St B α α W := by
  obtain ⟨K, e, C, D, main⟩ := h
  subst hW
  exact ⟨K, e, C, D, fun n hn => main α h1 h2 n hn⟩

theorem four_ninths (h : TradePowers P St B) : AtPower P St B (4 / 9) (4 / 9) (4 / 9) :=
  at_power h (by norm_num) (by norm_num) ((max_eq_left (by norm_num)).trans (by norm_num))

theorem seven_fifteenths (h : TradePowers P St B) : AtPower P St B (7 / 15) (7 / 15) (4 / 15) :=
  at_power h (by norm_num) (by norm_num) ((max_eq_left (by norm_num)).trans (by norm_num))

theorem half (h : TradePowers P St B) : AtPower P St B (1 / 2) (1 / 2) (1 / 4) :=
  at_power h (by norm_num) (by norm_num) ((max_eq_right (by norm_num)).trans (by norm_num))

theorem three_sevenths (h : TradePowers P St B) : AtPower P St B (3 / 7) (3 / 7) (4 / 7) :=
  at_power h (by norm_num) (by norm_num) ((max_eq_left (by norm_num)).trans (by norm_num))

/-! ### The present theorem of paper 2 as a case -/

open RangeLIS.BelowHalf.Odds (tapes drawS)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.E (Adversary arr policy assignTimes Done)

/-- `BelowText` of `LAll.lean`, for a program that is given a number `S n` with the length of the array.
`St` is a parameter: what it says about memory has to be read in its definition, for `tradeText` in `StoresTQ` (`QFile.lean`). -/
def BelowGiven (P : Prog) (St : StoredQ) (S : ℕ → ℕ) (B : ℝ) : Prop :=
    ∃ (K e C : ℕ) (D : ℝ), let a := ⌈B⌉₊; let bits := numBits a a
      ∀ n : ℕ, 2 ≤ n → let V := P K e a a (S n)
        (bits n : ℝ) ≤ D * Real.logb 2 n ^ 2 ∧
        ∀ (A : ℕ → ℤ) (adv : Adversary), (∀ seen, (adv seen).In n) →
          let run := fun w t => E.play V adv t (V.start w (arr n A)).val A []
          (∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes (bits n)) fun w => E.AllRight (run w t)) ∧
          (∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - 2 * (n : ℝ) ^ (-B) ≤ prob (tapes (bits n)) fun w => E.AllRight (run w t) ∧
            ((run w t).map Done.ans).reverse = (Whole.play (Whole.textPar n) (chiOf (drawS a a n w).val) A adv t).2.2) ∧
          ∀ w ∈ tapes (bits n), ((V.start w (arr n A)).cost : ℝ) ≤ D * n * Real.logb 2 n ^ C ∧
            ∀ t : ℕ, (∃ M : ℕ, (M : ℝ) ≤ D * n * Real.logb 2 n ^ C ∧ St K e a a (S n) w (arr n A) (policy adv) t M) ∧
              (∀ x ∈ run w t, ∀ l r, x.op = .report l r → (x.steps : ℝ) ≤ D * (n : ℝ) ^ (4 / 9 : ℝ) * Real.logb 2 n ^ C) ∧
              ∀ t' : ℕ, (((assignTimes (run w t)).take t').sum : ℝ) ≤ t' * (D * (n : ℝ) ^ (4 / 9 : ℝ) * Real.logb 2 n ^ C)

theorem below_text (h : TradePowers P St B) (hB : 1 ≤ B) : BelowGiven P St (fun n => ⌈(n : ℝ) ^ (4 / 9 : ℝ)⌉₊) B := by
  obtain ⟨K, e, C, D, main⟩ := four_ninths h
  refine ⟨K, e, C, D, fun n hn => ⟨(main n hn).1, fun A adv valid => ?_⟩⟩
  obtain ⟨m1, m2⟩ := (main n hn).2 A adv valid
  exact ⟨m1, fun t ht => same_answers hB (by omega) A adv valid t ht _ (m1 t ht), m2⟩

end RangeLIS.PaperText.Below.Trade
