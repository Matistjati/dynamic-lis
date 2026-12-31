import RangeLIS.PaperText.FHistory

/-!
# Lemma "All pairs" (a section of an earlier version of the text): the union bound, and why right answers follow
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.BelowHalf

/-- "So altogether there are at most `2·(N^(B+1))²·N²·N⁴ ≤ N^(2B+9)` cases", for at most `1 + 48 n·n^B` dates. -/
theorem cases_card {B n X M : ℕ} (hn : 1 ≤ n) (hX : X ≤ 12 * n) (hM : M ≤ 48 * n * n ^ B) :
    (cases X n M).card ≤ NN n ^ (2 * B + 9) := by
  have hN : NN n = 64 * (n + 2) := rfl
  have e : (cases X n M).card = 2 * (M + 1) ^ 2 * (X + 1) ^ 2 * (n + 1) ^ 4 := by
    simp only [cases, card_product, card_univ, Fintype.card_bool, card_range, Int.card_Icc]
    have e1 : ((X : ℤ) + 1 - 0).toNat = X + 1 := by omega
    have e2 : ((n : ℤ) + 1 - 0).toNat = n + 1 := by omega
    rw [e1, e2]; ring
  have p1 : 1 ≤ n ^ B := Nat.one_le_pow _ _ hn
  have p2 : n ^ B ≤ NN n ^ B := Nat.pow_le_pow_left (by omega) _
  have m1 : M + 1 ≤ NN n ^ (B + 1) := by
    have k1 : M + 1 ≤ NN n * n ^ B := by
      rw [hN]; nlinarith
    calc M + 1 ≤ NN n * n ^ B := k1
      _ ≤ NN n * NN n ^ B := Nat.mul_le_mul_left _ p2
      _ = NN n ^ (B + 1) := by ring
  have m2 : X + 1 ≤ NN n := by omega
  have m3 : n + 1 ≤ NN n := by omega
  rw [e]
  calc 2 * (M + 1) ^ 2 * (X + 1) ^ 2 * (n + 1) ^ 4
      ≤ NN n * (NN n ^ (B + 1)) ^ 2 * NN n ^ 2 * NN n ^ 4 := by gcongr; omega
    _ = NN n ^ (2 * B + 9) := by ring

/-- "By Lemma "One pair" each fails with probability at most … The sum is less than … ≤ n^(-B)": the numbers. -/
theorem sum_small {B n X M c b D : ℕ} (hn : 1 ≤ n) (hX : X ≤ 12 * n) (hM : M ≤ 48 * n * n ^ B)
    (hb : NN n ≤ 2 ^ b) (hD : 0 < D) (k1 : c * 8 ^ ((3 * B + 12) * b) ≤ (cases X n M).card * D) :
    (c : ℝ) / (D : ℕ) ≤ (n : ℝ) ^ (-(B : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have k2 : (cases X n M).card * n ^ B ≤ 8 ^ ((3 * B + 12) * b) := by
    calc (cases X n M).card * n ^ B ≤ NN n ^ (2 * B + 9) * NN n ^ B :=
          Nat.mul_le_mul (cases_card hn hX hM) (Nat.pow_le_pow_left (by unfold NN; omega) _)
      _ = NN n ^ (3 * B + 9) := by ring
      _ ≤ NN n ^ (3 * B + 12) := Nat.pow_le_pow_right (by unfold NN; omega) (by omega)
      _ ≤ (8 ^ b) ^ (3 * B + 12) :=
          Nat.pow_le_pow_left (hb.trans (Nat.pow_le_pow_left (by norm_num) _)) _
      _ = 8 ^ ((3 * B + 12) * b) := by rw [← pow_mul, Nat.mul_comm]
  have k3 : c * n ^ B * 8 ^ ((3 * B + 12) * b) ≤ D * 8 ^ ((3 * B + 12) * b) := by
    calc c * n ^ B * 8 ^ ((3 * B + 12) * b) = c * 8 ^ ((3 * B + 12) * b) * n ^ B := by ring
      _ ≤ (cases X n M).card * D * n ^ B := Nat.mul_le_mul_right _ k1
      _ = D * ((cases X n M).card * n ^ B) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ k2
  have k4 : c * n ^ B ≤ D := Nat.le_of_mul_le_mul_right k3 (by positivity)
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, div_le_iff₀ hD',
    inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast k4

/-- **Lemma "All pairs".**  "Let `t ≤ n^B`.  With probability at least `1 - n^(-B)`, in the true history of `t`
operations all high rectangles are good at all dates while they are in use."
The adversary `adv` is chosen before the probability, and it sees the answers only.  "In use" is `InUse.Ok`; the
rectangles may depend on the outcome `χ`, because the event speaks of all of them.
Difference: the file is any deterministic one with the properties of Lemma "File" (`World.Ok`). -/
theorem lem_below_history {Op Ans : Type} (B n X : ℕ) (hn : 1 ≤ n) (hX : X ≤ 12 * n)
    (W : World Op Ans) (hW : W.Ok X) (adv : List Ans → Op) (t : ℕ) (ht : t ≤ n ^ B) :
    1 - (n : ℝ) ^ (-(B : ℝ)) ≤ Pr {χ : Omega (QQ B n) (bits n) |
      ∀ u : InUse, u.Ok X n (W.pts W.init) (W.events adv t) →
        u.Good X n (W.pts W.init) (W.events adv t) (num χ)} := by
  classical
  obtain ⟨h1, -, h3⟩ := hW.hist (adv := adv) t
  set P := W.pts W.init
  set es := W.events adv t
  have hP : OneEach P := hW.one
  have hM : es.length ≤ 48 * n * n ^ B := by
    calc es.length ≤ 4 * X * t := h3
      _ ≤ 4 * (12 * n) * n ^ B := by gcongr
      _ = 48 * n * n ^ B := by ring
  set T := cases X n es.length
  obtain ⟨F, hF⟩ : ∃ F : Case → Omega (QQ B n) (bits n) → Prop, ∀ c χ, F c χ ↔
      Case.Ok X n P es c ∧ Case.Fails X n P es (num χ) c := ⟨_, fun _ _ => Iff.rfl⟩
  have small : ∀ c ∈ T, ((univ : Finset (Omega (QQ B n) (bits n))).filter (F c)).card * 8 ^ ((3 * B + 12) * bits n) ≤ (2 ^ bits n) ^ QQ B n := by
    rintro ⟨⟨g, d₀, d⟩, ⟨a, b⟩, ⟨x₁, z₂, x, z⟩⟩ -
    by_cases hc : Case.Ok X n P es ((g, d₀, d), (a, b), (x₁, z₂, x, z))
    · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := hc
      obtain ⟨r1, r2, r3⟩ := ptsAt_run (X := X) (n := n) h1 hP g c1
      have := one_pair_count B n c2 c3 c4 c5 (evsAt X n es g d₀ d) r1 r2 c6 c7 c8 c9 c10 c11
      rw [← r3] at this
      refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun χ hχ => ?_)) this
      rw [mem_filter, hF] at hχ
      exact mem_filter.2 ⟨hχ.1, hχ.2.2⟩
    · rw [filter_false_of_mem fun χ _ h => hc ((hF _ _).1 h).1]; simp
  have un := Odds.union (univ : Finset (Omega (QQ B n) (bits n))) T F small
  -- the good outcomes contain those in which no case fails
  rw [Pr_compl]
  have sub : {χ : Omega (QQ B n) (bits n) | ∀ u : InUse, u.Ok X n P es → u.Good X n P es (num χ)}ᶜ ⊆
      {χ | ∃ c ∈ T, F c χ} := by
    intro χ hχ
    by_contra hno
    refine hχ fun u hu => good_of_cases h1 hP (num χ) (fun h => hno ?_) u hu
    obtain ⟨c, hc, h⟩ := h
    exact ⟨c, hc, (hF c χ).2 h⟩
  have le1 := Pr_mono sub
  have le2 : Pr {χ : Omega (QQ B n) (bits n) | ∃ c ∈ T, F c χ} ≤
      (n : ℝ) ^ (-(B : ℝ)) := by
    rw [Pr_eq]
    refine sum_small hn hX hM (two_pow_bits n) (by positivity) ?_
    exact un
  exact sub_le_sub_left (le1.trans le2) 1

/-- "If all these rectangles are good, then all answers are right, by induction: as long as they have been right, the
operations are those of the true history, and … the next answer is right."
`alg` is the answer that the algorithm gives for a fixed outcome after a sequence of operations; the hypothesis says
that it is right after the operations of the true history.  Then the run against the adversary is the true history. -/
theorem right_answers {Op Ans : Type} (W : World Op Ans) (adv : List Ans → Op) (alg : List Op → Op → Ans)
    (run : ℕ → List Op × List Ans) (h0 : run 0 = ([], []))
    (hs : ∀ t, run (t + 1) = ((run t).1 ++ [adv (run t).2], (run t).2 ++ [alg (run t).1 (adv (run t).2)]))
    (ops : ℕ → List Op) (o0 : ops 0 = []) (os : ∀ t, ops (t + 1) = ops t ++ [adv (W.hist adv t).2])
    (T : ℕ) (hr : ∀ t < T, alg (ops t) (adv (W.hist adv t).2) = W.ans (W.hist adv t).1 (adv (W.hist adv t).2)) :
    ∀ t ≤ T, run t = (ops t, (W.hist adv t).2)
  | 0, _ => by rw [h0, o0]; rfl
  | t + 1, h => by
    have ih := right_answers W adv alg run h0 hs ops o0 os T hr t (by omega)
    rw [hs, ih, os, hr t (by omega)]; rfl

end RangeLIS.PaperText.Below
