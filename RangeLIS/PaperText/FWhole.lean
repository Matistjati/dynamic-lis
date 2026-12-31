import RangeLIS.PaperText.FWholeParts
import RangeLIS.PaperText.FWholeSame

/-!
# `thm:below` for the program of the text: one program with its answers and its times

`thm_below_program`: the counted program `textS` (`FWholeParts.lean`) answers right with probability at least `1 - n^(-B)`, and has the times of the theorem for every outcome.  In the same run it gives the answers of the algorithm of `text_answers`
(`FWholeSame.lean`).  The paragraphs *Epoch*, *Events*, *Queries* of a section of an earlier version of the text are in `FWholeEpoch.lean`, *All outcomes* is the part (b) here.
-/

namespace RangeLIS.PaperText.Below
open RangeLIS.BelowHalf RangeLIS.Steps
open RangeLIS.BelowHalf.Odds (tapes numBits numBits_le drawS)
open RangeLIS.Headline (prob Stores)
open RangeLIS.PaperText.E (Adversary arr length_arr policy policy_valid toEvent run_eq right_of_exact times_of_below assignTimes lg_le_log error_le prob_up Done)

/-- **`thm:below` for the program of the text** (a section of an earlier version of the text): "For every `B ≥ 1` the following holds, where `C` and the constants in `O(·)` depend on `B` only. Let `n ≥ 2`. There is a randomised structure for arrays of `n` integers with the
operations "assign an integer to a position" and "report `LIS(A[l..r])`". … It draws `O(log² n)` random bits once, in preprocessing.
(a) Consider any initial array, any adversary that chooses every operation from the answers reported so far, and any number `t ≤ n^B` of operations. With probability at least `1 - n^(-B)` all answers are right.
(b) For *every* outcome of the random bits, preprocessing takes `O(n log^C n)` time and the space is never more than `O(n log^C n)` words. Every single query takes `O(n^(4/9) log^C n)` time.
For every `t' ≤ n^B` the first `t'` assignments take `t' · O(n^(4/9) log^C n)` time together."

It is `thm_below` of `E*.lean` with the program `textS` in place of `rangeLisS`; its docstring explains `Adversary`, `play`, `assignTimes`, the real `B`, `D` as the constant of all `O(·)`, and `Stores` (the space is bounded by a number of steps).
The second of the three parts is not in the text: **the same answers as the algorithm of `text_answers`**, with probability at least `1 - 2n^(-B)`, when that algorithm (`Whole.play`) takes its random numbers from the same tape and has the same adversary.
So it does not say that the two are the same step for step: at five places `Whole.play` takes a value from its definition (top of `EAnswersDefs.lean`), `textS` computes it and pays for it.

**From the text:** `Route`, `Save`, `LowQuery` (`FTime*.lean`), the division of lem:tiling, the reading of a high rectangle, all as counted programs.
**From the library, not written again from the text:** the file (`buildS`, `assignS`), the search for the outer terms, for those of an event and for the one of a query (`partS`, `incidentS`, `findS`), ranks and layers (`layersS`), the small pieces, the leaves
(`leafTerms`), and the limits with the stopping rule.
**Differences of the program to the text:**
1. Slots and heights count in steps of two, so `2R` stands for `R` in the division: up to `24R` main pieces, not `12R`.
2. The outer partition is found by one patience pass for each node of the tree, not by lem:static and binary searches.
3. The points of a leaf come from a log of changes, not from a search tree.
4. An event looks at each piece of a route once, to find those with its slot; the text does not say how they are found.
5. The small pieces are those of the library, with the differences that `lem_piece_time` and the paper's list for `Headline.BelowHalf` name.
6. A computation under a limit takes three steps for each step of its own.
7. A query in a high rectangle is bounded by `Õ(S)` here, which is enough; the text's `Õ(R³)` is `high_query_time`.
**A later program, `textT` (`thm_below_text`, `LFinal.lean`), does not have the differences 1, 3, 5 and 7, and its file is that of the text, too.** What 2, 4 and 6 say is now in the text.
"It only compares and copies the values" is not in the statement. That the stored numbers are small ("Space" of a section of an earlier version of the text: each has `O(1)` words) is a theorem of its own for the same program, `text_stored_small` (`FSmall.lean`), also after every single event of an assignment (`text_stored_small_events`).  The lengths of the stored lists and arrays are bounded by the space in (b). -/
theorem thm_below_program (B : ℝ) (hB : 1 ≤ B) :
    ∃ (K e C : ℕ) (D : ℝ), let a := ⌈B⌉₊; let bits := numBits a a; let S := textS K e a a
      ∀ n : ℕ, 2 ≤ n → (bits n : ℝ) ≤ D * Real.logb 2 n ^ 2 ∧
        ∀ (A : ℕ → ℤ) (adv : Adversary), (∀ seen, (adv seen).In n) →
          let run := fun w t => E.play S adv t (S.start w (arr n A)).val A []
          (∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes (bits n)) fun w => E.AllRight (run w t)) ∧
          (∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - 2 * (n : ℝ) ^ (-B) ≤ prob (tapes (bits n)) fun w => E.AllRight (run w t) ∧
            ((run w t).map Done.ans).reverse = (Whole.play (Whole.textPar n) (chiOf (drawS a a n w).val) A adv t).2.2) ∧
          ∀ w ∈ tapes (bits n), ((S.start w (arr n A)).cost : ℝ) ≤ D * n * Real.logb 2 n ^ C ∧
            ∀ t : ℕ, (∃ M : ℕ, (M : ℝ) ≤ D * n * Real.logb 2 n ^ C ∧ Stores epochW K e a a w (arr n A) (policy adv) t M) ∧
              (∀ x ∈ run w t, ∀ l r, x.op = .report l r → (x.steps : ℝ) ≤ D * (n : ℝ) ^ (4 / 9 : ℝ) * Real.logb 2 n ^ C) ∧
              ∀ t' : ℕ, (((assignTimes (run w t)).take t').sum : ℝ) ≤ t' * (D * (n : ℝ) ^ (4 / 9 : ℝ) * Real.logb 2 n ^ C) := by
  set a := ⌈B⌉₊
  have Ba : B ≤ a := Nat.le_ceil B
  obtain ⟨K, e, C, p, main⟩ := text_below a a
  refine ⟨K, e, p, (C * 3 ^ p + 128 * (2 * a + a + 12) * 9 : ℕ), ?_⟩
  intro a' bits S n hn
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
    have right : ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes (numBits a a n)) fun w => E.AllRight (run w t) := by
      intro t ht
      have ta : t ≤ n ^ a := by
        have : (t : ℝ) ≤ ((n ^ a : ℕ) : ℝ) := by
          push_cast; rw [← Real.rpow_natCast]; exact ht.trans (Real.rpow_le_rpow_of_exponent_le n1 Ba)
        exact_mod_cast this
      refine le_trans (sub_le_sub_left (error_le hn Ba) 1) ((m3 (policy adv) (policy_valid valid)).trans (prob_up _ fun w ex => ?_))
      have := ex t ta
      unfold Exact at this
      rw [same] at this
      exact right_of_exact S valid t _ A [] this
    refine ⟨right, fun t ht => same_answers hB (by omega) A adv valid t ht _ (right t ht), fun w _ => ⟨?_, fun t => ?_⟩⟩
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

end RangeLIS.PaperText.Below
