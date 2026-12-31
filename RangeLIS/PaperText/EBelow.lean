import RangeLIS.PaperText.EBelowRun

/-!
# `E*.lean`, part 30: `thm:below` (a section of an earlier version of the text, `\bexp = 4/9` in a section of an earlier version of the text), from `RangeLIS.Headline.BelowHalf`
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.Steps RangeLIS.Headline
open RangeLIS.BelowHalf.Odds (tapes numBits numBits_le)

/-- the logarithm of the library against `log₂ n` -/
theorem lg_le_log {n : ℕ} (hn : 2 ≤ n) : ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ≤ 3 * Real.logb 2 n ∧ 1 ≤ Real.logb 2 n := by
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have one : 1 ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) n0, Real.rpow_one]; exact n2
  refine ⟨?_, one⟩
  have h1 : (Nat.log 2 (n + 2) : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 : Real.logb 2 ((n + 2 : ℕ) : ℝ) ≤ Real.logb 2 (2 * n) := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by push_cast; linarith)
  rw [Real.logb_mul (by norm_num) n0.ne', Real.logb_self_eq_one (by norm_num)] at h2
  push_cast; linarith

/-- the error of the library against `n^(-B)` -/
theorem error_le {n : ℕ} (hn : 2 ≤ n) {B : ℝ} {c : ℕ} (h : B ≤ c) : 1 / (64 * ((n : ℝ) + 2)) ^ (c + 1) ≤ (n : ℝ) ^ (-B) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rw [Real.rpow_neg (by linarith), ← one_div]
  refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _) ?_
  calc (n : ℝ) ^ B ≤ (n : ℝ) ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le n1 h
    _ = (n : ℝ) ^ c := Real.rpow_natCast _ _
    _ ≤ (n : ℝ) ^ (c + 1) := pow_le_pow_right₀ n1 (Nat.le_succ c)
    _ ≤ _ := pow_le_pow_left₀ (by linarith) (by linarith) _

theorem prob_up {Ω : Type*} (space : Finset Ω) {p q : Ω → Prop} (h : ∀ w, p w → q w) : prob space p ≤ prob space q := by
  classical
  unfold prob
  gcongr with w _
  exact h w

/-- averaging over the coins of an adversary: a bound for the tape that holds for every outcome `g` of the coins holds for the tape and the coins together -/
theorem prob_coins {Γ Ω : Type*} {coins : Finset Γ} (ne : coins.Nonempty) (space : Finset Ω) {p : Γ → Ω → Prop} {q : ℝ} (h : ∀ g ∈ coins, q ≤ prob space (p g)) :
    q ≤ prob (coins ×ˢ space) fun x => p x.1 x.2 := by
  classical
  have c0 : (0 : ℝ) < coins.card := by exact_mod_cast ne.card_pos
  have e : ((coins ×ˢ space).filter fun x => p x.1 x.2).card = ∑ g ∈ coins, (space.filter (p g)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun g _ => (Finset.card_filter _ _).symm
  have e' : prob (coins ×ˢ space) (fun x => p x.1 x.2) = (∑ g ∈ coins, prob space (p g)) / coins.card := by
    unfold prob
    rw [← Finset.sum_div, Finset.card_product, div_div, mul_comm (space.card : ℝ)]
    push_cast
    congr 1
    exact_mod_cast (by convert e)
  rw [e', le_div_iff₀ c0]
  calc q * coins.card = ∑ _g ∈ coins, q := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum h

/-- **`thm:below`**: "For every `B ≥ 1` the following holds, where `C` and the constants in `O(·)` depend on `B` only. Let `n ≥ 2`. There is a randomised structure for arrays of `n` integers with the operations
"assign an integer to a position" and "report `LIS(A[l..r])`". … It draws `O(log² n)` random bits once, in preprocessing.
(a) Consider any initial array, any adversary that chooses every operation from the answers reported so far, and any number `t ≤ n^B` of operations. With probability at least `1 - n^(-B)` all answers are right.
(b) For *every* outcome of the random bits, preprocessing takes `O(n log^C n)` time and the space is never more than `O(n log^C n)` words. Every single query takes `O(n^(4/9) log^C n)` time.
For every `t' ≤ n^B` the first `t'` assignments take `t' · O(n^(4/9) log^C n)` time together."

`B` is real. `log = log₂`. The structure is the counted program `rangeLisS K e a a` with `a = ⌈B⌉` of the library, one for all `n`; `bits n` is the number of the random bits, all in `S.start` (`assign` and `ask` do not get them).
`D` is the constant in all `O(·)`. The steps are those of the cost model of the library.
**The space is bounded by a number of steps.** `Stores … t M` says that `M` bounds this sum after `t` operations and at every moment of the next one: the cells of the file, of the mirror and of the random words,
plus the *steps* that made the sampled index, in its present epoch and in the one before; during an operation also the steps of the operation. So the theorem bounds the space in words only if a step makes
at most a constant number of words, arrays are written in place, and what is not in the sum any more is used again. This is by reading ("Memory" in `RangeLIS/Headline/BelowHalf.lean`), not in Lean.
In (b) `t` is any number of operations, so the first `t'` assignments are those of any run, and there is no limit for `t'`.
`Adversary` is a function of the answers so far. An adversary that also throws coins is `thm_below_coins`.
Differences: the space, as said; "It only compares and copies the values" is not in the statement (it holds by reading the program); the steps are an account in the program (`RangeLIS/CostModel.lean`), not of a machine. The rest is as in the text. -/
theorem _root_.RangeLIS.PaperText.thm_below (B : ℝ) (_ : 1 ≤ B) :
    ∃ (K e a : ℕ) (bits : ℕ → ℕ) (C : ℕ) (D : ℝ), let S := rangeLisS K e a a
      ∀ n : ℕ, 2 ≤ n → (bits n : ℝ) ≤ D * Real.logb 2 n ^ 2 ∧
        ∀ (A : ℕ → ℤ) (adv : Adversary), (∀ seen, (adv seen).In n) →
          let run := fun w t => play S adv t (S.start w (arr n A)).val A []
          (∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes (bits n)) fun w => AllRight (run w t)) ∧
          ∀ w ∈ tapes (bits n), ((S.start w (arr n A)).cost : ℝ) ≤ D * n * Real.logb 2 n ^ C ∧
            ∀ t : ℕ, (∃ M : ℕ, (M : ℝ) ≤ D * n * Real.logb 2 n ^ C ∧ Stores epochS K e a a w (arr n A) (policy adv) t M) ∧
              (∀ x ∈ run w t, ∀ l r, x.op = .report l r → (x.steps : ℝ) ≤ D * (n : ℝ) ^ (4 / 9 : ℝ) * Real.logb 2 n ^ C) ∧
              ∀ t' : ℕ, (((assignTimes (run w t)).take t').sum : ℝ) ≤ t' * (D * (n : ℝ) ^ (4 / 9 : ℝ) * Real.logb 2 n ^ C) := by
  set a := ⌈B⌉₊
  have Ba : B ≤ a := Nat.le_ceil B
  obtain ⟨K, e, C, p, main⟩ := BelowHalf a a
  refine ⟨K, e, a, numBits a a, p, (C * 3 ^ p + 128 * (2 * a + a + 12) * 9 : ℕ), ?_⟩
  intro S n hn
  obtain ⟨l1, l2⟩ := lg_le_log hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set lg := Real.logb 2 n
  set D : ℝ := ((C * 3 ^ p + 128 * (2 * a + a + 12) * 9 : ℕ) : ℝ) with hD
  have D0 : 0 ≤ D := Nat.cast_nonneg _
  have price : ((C * (Nat.log 2 (n + 2) + 1) ^ p : ℕ) : ℝ) ≤ D * lg ^ p := by
    calc ((C * (Nat.log 2 (n + 2) + 1) ^ p : ℕ) : ℝ) = C * ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ^ p := by push_cast; ring
      _ ≤ C * (3 * lg) ^ p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) l1 p) (Nat.cast_nonneg _)
      _ = ((C * 3 ^ p : ℕ) : ℝ) * lg ^ p := by rw [mul_pow]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right _ _)) (by positivity)
  refine ⟨?_, fun A adv valid => ?_⟩
  · calc ((numBits a a n : ℕ) : ℝ) ≤ ((128 * (2 * a + a + 12) * (Nat.log 2 (n + 2) + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_le.2 (numBits_le a a n)
      _ = 128 * (2 * a + a + 12) * ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
      _ ≤ 128 * (2 * a + a + 12) * (3 * lg) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) l1 2) (by positivity)
      _ = ((128 * (2 * a + a + 12) * 9 : ℕ) : ℝ) * lg ^ 2 := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_left _ _)) (by positivity)
  · intro run
    obtain ⟨-, m2, m3, -⟩ := main n (arr n A) (by omega) length_arr
    have same : ∀ w t, S.play w (arr n A) (policy adv) t = (run w t).map toEvent := fun w t => run_eq S adv t _ A []
    refine ⟨fun t ht => ?_, fun w _ => ⟨?_, fun t => ?_⟩⟩
    · have ta : t ≤ n ^ a := by
        have : (t : ℝ) ≤ ((n ^ a : ℕ) : ℝ) := by
          push_cast; rw [← Real.rpow_natCast]; exact ht.trans (Real.rpow_le_rpow_of_exponent_le n1 Ba)
        exact_mod_cast this
      refine le_trans (sub_le_sub_left (error_le hn Ba) 1) ((m3 (policy adv) (policy_valid valid)).trans (prob_up _ fun w ex => ?_))
      have := ex t ta
      unfold Exact at this
      rw [same] at this
      exact right_of_exact S valid t _ A [] this
    · have := (m2 w).1
      calc ((S.start w (arr n A)).cost : ℝ) ≤ ((C * (Nat.log 2 (n + 2) + 1) ^ p * n : ℕ) : ℝ) := Nat.cast_le.2 this
        _ = ((C * (Nat.log 2 (n + 2) + 1) ^ p : ℕ) : ℝ) * n := Nat.cast_mul ..
        _ ≤ D * lg ^ p * n := mul_le_mul_of_nonneg_right price (Nat.cast_nonneg _)
        _ = _ := by ring
    · obtain ⟨b1, -, b3⟩ := (m2 w).2 (policy adv) (policy_valid valid) t
      have x0 : (0 : ℝ) ≤ (n : ℝ) ^ (4 / 9 : ℝ) := by positivity
      have up : ((C * (Nat.log 2 (n + 2) + 1) ^ p : ℕ) : ℝ) * (n : ℝ) ^ (4 / 9 : ℝ) ≤ D * (n : ℝ) ^ (4 / 9 : ℝ) * lg ^ p :=
        (mul_le_mul_of_nonneg_right price x0).trans_eq (by ring)
      rw [same] at b1
      obtain ⟨c1, c2⟩ := times_of_below (mul_nonneg (Nat.cast_nonneg _) x0) b1
      refine ⟨⟨_, ?_, b3⟩, fun x hx l r hl => (c2 x hx l r hl).trans up, fun t' => (c1 t').trans (mul_le_mul_of_nonneg_left up (Nat.cast_nonneg _))⟩
      calc ((C * (Nat.log 2 (n + 2) + 1) ^ p * n : ℕ) : ℝ) = ((C * (Nat.log 2 (n + 2) + 1) ^ p : ℕ) : ℝ) * n := Nat.cast_mul ..
        _ ≤ D * lg ^ p * n := mul_le_mul_of_nonneg_right price (Nat.cast_nonneg _)
        _ = _ := by ring

/-- **`thm:below` (a) for an adversary with coins of its own**: it draws `g` from a finite set, independently of the tape, and then plays `adv g`. The same bound, by averaging over `g`; in the proof the structure is that of `thm_below`. (The text
says "any adversary"; (b) holds for every tape and every adversary, so for these, too.) -/
theorem _root_.RangeLIS.PaperText.thm_below_coins (B : ℝ) (hB : 1 ≤ B) : ∃ (K e a : ℕ) (bits : ℕ → ℕ), let S := rangeLisS K e a a
      ∀ n : ℕ, 2 ≤ n → ∀ (A : ℕ → ℤ) (Γ : Type) (coins : Finset Γ) (adv : Γ → Adversary), coins.Nonempty → (∀ g ∈ coins, ∀ seen, (adv g seen).In n) → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B →
        1 - (n : ℝ) ^ (-B) ≤ prob (coins ×ˢ tapes (bits n)) fun x => AllRight (play S (adv x.1) t (S.start x.2 (arr n A)).val A []) := by
  obtain ⟨K, e, a, bits, C, D, h⟩ := RangeLIS.PaperText.thm_below B hB
  refine ⟨K, e, a, bits, ?_⟩
  intro S n hn A Γ coins adv ne valid t ht
  refine prob_coins (p := fun g w => AllRight (play S (adv g) t (S.start w (arr n A)).val A [])) ne _ fun g hg => ?_
  exact ((h n hn).2 A (adv g) (valid g hg)).1 t ht

end E
end RangeLIS.PaperText
