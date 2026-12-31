import RangeLIS.PaperText.XGapCouple
import RangeLIS.BelowHalf.OddsTape

/-!
# Two parts of a list of random bits are independent
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open RangeLIS.BelowHalf.Odds (tapes mem_tapes card_tapes)
open RangeLIS.Headline (prob)

theorem prob_def {Ω : Type} (space : Finset Ω) (p : Ω → Prop) [DecidablePred p] : prob space p = ((space.filter p).card : ℝ) / space.card := by
  unfold prob
  congr!

theorem prob_parts (a b : ℕ) (p q : List Bool → Prop) : prob (tapes (a + b)) (fun w => p (w.take a) ∧ q (w.drop a)) = prob (tapes a) p * prob (tapes b) q := by
  classical
  have key : ((tapes (a + b)).filter fun w => p (w.take a) ∧ q (w.drop a)).card = ((tapes a).filter p).card * ((tapes b).filter q).card := by
    rw [← Finset.card_product]
    refine Finset.card_nbij' (fun w => (w.take a, w.drop a)) (fun x => x.1 ++ x.2) (fun w hw => ?_) (fun x hx => ?_) (fun w _ => List.take_append_drop a w) (fun x hx => ?_)
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_tapes] at hw
      simp only [Finset.coe_product, Finset.coe_filter, Set.mem_prod, Set.mem_ofPred_eq, mem_tapes, List.length_take, List.length_drop]
      exact ⟨⟨by omega, hw.2.1⟩, by omega, hw.2.2⟩
    · simp only [Finset.coe_product, Finset.coe_filter, Set.mem_prod, Set.mem_ofPred_eq, mem_tapes] at hx
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_tapes, List.length_append]
      rw [← h1, List.take_left, List.drop_left]
      exact ⟨by omega, h2, h4⟩
    · simp only [Finset.coe_product, Finset.coe_filter, Set.mem_prod, Set.mem_ofPred_eq, mem_tapes] at hx
      obtain ⟨⟨h1, -⟩, -⟩ := hx
      subst h1
      exact Prod.ext List.take_left List.drop_left
  rw [prob_def, prob_def, prob_def, key, card_tapes, card_tapes, card_tapes, pow_add]
  push_cast
  exact (div_mul_div_comm _ _ _ _).symm

theorem prob_le_one {Ω : Type} (space : Finset Ω) (p : Ω → Prop) : prob space p ≤ 1 := by
  classical
  rw [prob_def]
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)

theorem prob_all (k : ℕ) : prob (tapes k) (fun _ => True) = 1 := by
  rw [prob_def, Finset.filter_true_of_mem fun _ _ => trivial, card_tapes]
  exact div_self (by positivity)

/-- "So some structure fails with probability at most" the sum. -/
theorem prob_two {a b : ℕ} {p q : List Bool → Prop} {x y : ℝ} (hp : 1 - x ≤ prob (tapes a) p) (hq : 1 - y ≤ prob (tapes b) q) : 1 - (x + y) ≤ prob (tapes (a + b)) fun w => p (w.take a) ∧ q (w.drop a) := by
  rw [prob_parts]
  have h1 := prob_le_one (tapes a) p
  have h2 := prob_le_one (tapes b) q
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- With no random bits, a probability of `1` is certainty. -/
theorem prob_empty {p : List Bool → Prop} (h : 1 ≤ prob (tapes 0) p) : p [] := by
  classical
  by_contra c
  have : prob (tapes 0) p = 0 := by
    rw [prob_def, Finset.filter_false_of_mem fun x hx => by rw [List.eq_nil_of_length_eq_zero (mem_tapes.1 hx)]; exact c, Finset.card_empty, Nat.cast_zero, zero_div]
  rw [this] at h; norm_num at h

/-- Only the first bits are read. -/
theorem prob_first (a b : ℕ) (p : List Bool → Prop) : prob (tapes (a + b)) (fun w => p (w.take a)) = prob (tapes a) p := by
  have := prob_parts a b p fun _ => True
  rw [prob_all, mul_one] at this
  rw [← this]
  simp only [and_true]

end RangeLIS.PaperText.XGap
