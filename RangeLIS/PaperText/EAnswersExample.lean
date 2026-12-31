import RangeLIS.PaperText.EAnswers
import RangeLIS.PaperText.FExamples

/-!
# `E*.lean`, part 40: the theorem on the answers, in the other form, and examples: some outcome is right, and high rectangles do occur
-/

namespace RangeLIS.PaperText.Below
open Finset

namespace Whole

open RangeLIS.Gap (slotN)
open RangeLIS.Headline (prob)
open E (arrAfter gridPts lisT Op Adversary)

theorem prob_not {Ω : Type*} {space : Finset Ω} (ne : space.Nonempty) (p : Ω → Prop) : prob space (fun w => ¬ p w) = 1 - prob space p := by
  classical
  have c0 : (space.card : ℝ) ≠ 0 := by exact_mod_cast ne.card_pos.ne'
  have h : ((space.filter p).card : ℝ) + (space.filter fun w => ¬ p w).card = space.card := by exact_mod_cast card_filter_add_card_filter_not (s := space) p
  unfold prob
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq c0, ← h, add_comm]
  congr!

theorem prob_none {Ω : Type*} {space : Finset Ω} {p : Ω → Prop} (h : ∀ w, ¬ p w) : prob space p = 0 := by
  classical
  unfold prob
  rw [filter_false_of_mem fun w _ => h w, card_empty, Nat.cast_zero, zero_div]

/-- `text_answers` in the other form: the probability that one of the first `t ≤ n^B` operations gets a wrong answer is at most `n^(-B)`. -/
theorem _root_.RangeLIS.PaperText.text_wrong (B : ℝ) (hB : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n) (A : ℕ → ℤ) (adv : Adversary) (valid : ∀ seen, (adv seen).In n) (t : ℕ) (ht : (t : ℝ) ≤ (n : ℝ) ^ B) :
    prob univ (fun χ : Omega (QQ ⌈B⌉₊ n) (bits n) => ∃ s < t, ∃ l r, adv (play (textPar n) (num χ) A adv s).2.2 = .report l r ∧
      (play (textPar n) (num χ) A adv s).1.ask l r ≠ lisT (play (textPar n) (num χ) A adv s).2.1 l r) ≤ (n : ℝ) ^ (-B) := by
  have h := text_answers B hB hn A adv valid t ht
  have e := prob_not (univ_nonempty (α := Omega (QQ ⌈B⌉₊ n) (bits n))) fun χ => AllRight (textPar n) (num χ) A adv t
  refine le_trans (E.prob_up _ fun χ hχ hr => ?_) (e.le.trans (by linarith))
  obtain ⟨s, hs, l, r, h1, h2⟩ := hχ
  exact h2 (hr s hs l r h1)

/-- For `n ≥ 2` there are random numbers for which all answers are right. -/
theorem some_right (B : ℝ) (hB : 1 ≤ B) {n : ℕ} (hn : 2 ≤ n) (A : ℕ → ℤ) (adv : Adversary) (valid : ∀ seen, (adv seen).In n) (t : ℕ) (ht : (t : ℝ) ≤ (n : ℝ) ^ B) :
    ∃ χ : Omega (QQ ⌈B⌉₊ n) (bits n), AllRight (textPar n) (num χ) A adv t := by
  by_contra hno
  have h := text_answers B hB (by omega) A adv valid t ht
  rw [prob_none (not_exists.1 hno)] at h
  have : (n : ℝ) ^ (-B) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn) (by linarith)
  linarith

/-- the increasing array -/
theorem lisT_id {k : ℕ} : k ≤ lisT (fun i => (i : ℤ)) 1 k := by
  have : (Icc 1 k) ∈ (Icc 1 k).powerset.filter fun s => ∀ i ∈ s, ∀ j ∈ s, i < j → ((i : ℕ) : ℤ) < (j : ℤ) :=
    mem_filter.2 ⟨mem_powerset.2 Subset.rfl, fun i _ j _ h => by exact_mod_cast h⟩
  have h := Finset.le_sup (f := Finset.card) this
  rw [Nat.card_Icc] at h
  exact h

/-- **High rectangles do occur on the outer level**, with the sizes of the text: for `n = 2^27` and the increasing array the outer partition of the first epoch has one.  (a section of an earlier version of the text: "a high rectangle of the outer level needs `256H ≤ n ≤ R⁹`, so `R ≥ 8` and `n ≥ 2^26`".  More in one run: `all_occur`.) -/
theorem high_occurs {n : ℕ} (hn : n = 2 ^ 27) : let g := textPar n
    ∃ η ∈ terms (gridPts n g.X (E.cont (fileAt n (fun i => (i : ℤ)) []).slots)) 0 g.X (g.S ^ 2) g.H 0 n, η.isHigh := by
  intro g
  have R8 : g.R ≤ 8 := by
    have : Nat.find (exists_size n) ≤ 3 := Nat.find_min' _ ⟨by norm_num, by rw [hn]; norm_num⟩
    exact (Nat.pow_le_pow_right (by norm_num) this).trans_eq (by norm_num)
  have hS : g.S ^ 2 ≤ 2 ^ 24 := by
    calc g.S ^ 2 = (g.R * g.R ^ 3) ^ 2 := rfl
      _ ≤ (8 * 8 ^ 3) ^ 2 := by gcongr
      _ = 2 ^ 24 := by norm_num
  have hH : 256 * g.H ≤ 2 ^ 26 := by
    calc 256 * g.H = 256 * (g.R ^ 3) ^ 2 := rfl
      _ ≤ 256 * (8 ^ 3) ^ 2 := by gcongr
      _ = 2 ^ 26 := by norm_num
  have n1 : 1 ≤ n := by rw [hn]; exact Nat.one_le_two_pow
  have fact := ((file_facts n1 fun i => (i : ℤ)).2 [] fun _ h => by cases h).1
  set P₀ := gridPts n g.X (E.cont (fileAt n (fun i => (i : ℤ)) []).slots) with hP₀
  have up : ∀ k : ℕ, k ≤ n → k ≤ tr P₀ 0 g.X 0 k := by
    intro k hk
    have h1 := E.eq_below_answer fact.1 fact.2 le_rfl hk
    rw [ch_same] at h1
    refine lisT_id.trans (h1.le.trans_eq ?_)
    simp only [Nat.cast_one, sub_self]; rfl
  obtain ⟨k, hk, k1, k2⟩ : ∃ k : ℕ, mid 0 n = k ∧ 2 ^ 26 ≤ k ∧ k ≤ n := ⟨(n + 1) / 2, by unfold mid; push_cast; rw [zero_add], by omega, by omega⟩
  have h1 := up k k2
  have h3 : ¬ (btw P₀ (0, 0) (g.X, n)).card ≤ g.S ^ 2 := by
    have := (up n le_rfl).trans (ch_le_card _ _)
    intro h
    have := this.trans (h.trans hS)
    rw [hn] at this; norm_num at this
  have h4 : ¬ (tr P₀ 0 g.X 0 (mid 0 n) < 256 * g.H ∧ tr P₀ 0 g.X (mid 0 n) n < 256 * g.H) := by
    rw [hk]; intro h; omega
  exact ⟨_, mem_root n1 h3 (mem_highs.2 ⟨0, n, le_rfl, by rw [hk]; omega, by rw [hk]; omega, le_rfl, h4, rfl⟩), rfl⟩

end Whole
end RangeLIS.PaperText.Below
