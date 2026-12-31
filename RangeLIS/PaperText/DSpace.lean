import RangeLIS.Headline.CubeSpace
import RangeLIS.PaperText.DBackground

/-!
# `thm:space` (Section "Every single assignment: copies in the background", paragraph "Space")

Derived from the headline theorem `RangeLIS.Headline.CubeSpace`.
-/

namespace RangeLIS.PaperText

open RangeLIS.Headline DynLIS.CubeOuter DynLIS.Headline

/-- **thm:space.**  "There is a variant of the structure of Theorem "Whole array" with the same properties, for which in
the same event the space is at most `O(n log^C(n+U))` words after preprocessing and after each assignment."

The properties are written out: `C` is one constant; `K` (all constants in `O(·)`) depends on `B` only; the structure
draws `w·R = O(log² n)` random bits (`words`); it knows `U` in advance; the adversary `policy` sees the reported lengths
only; `t ≤ n^B`; with probability at least `1 - n^{-B}` *all* of these hold: every reported length is `LIS(A[1..n])`,
the bound for preprocessing, the bound for every single assignment, and the bound for the space at `0, …, t` assignments.

Differences:
* time is the number of steps in the library's cost model (`Run`), where numbers of any size cost the same;
* "words of space" is `cubeMemory`: the steps of preprocessing and of the last three periods.  `Space.Recent` (last line)
  says by *equations between values* that every field of the state is given by what preprocessing made, the array of a
  date fewer than `4M` assignments ago, and the assignments since; and that `cubeMemory` is at least the sum of the steps
  of preprocessing and since that date;
* by reading, not by a theorem: a step makes `O(1)` words; a job that is not finished holds only what its paid steps
  made; and no stored function keeps older data alive (a function that holds an old array and does not use it is *equal*
  to one that does not hold it, so no equation can exclude this);
* giving memory back costs nothing in Lean; the text gives the dropped structure back in parts and counts the time;
* the space *during* an assignment is not bounded, neither here nor in the text;
* the number `U` is a natural number, and the adversary is a function (`CubeSpace_coins` has one with coins);
* the policy may also name a position outside the array; such an assignment has no effect. -/
theorem thm_space : ∃ C : ℕ, ∀ B : ℝ, 1 ≤ B → ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → ∃ T M R w : ℕ,
    ((w * R : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    ∀ U : ℕ, 1 ≤ U → ∀ a₀ : Arr, a₀.length = n → (∀ y, some y ∈ a₀ → |y| ≤ U) →
    ∀ policy : List ℕ → ℕ × ℤ, (∀ seen, |(policy seen).2| ≤ U) →
    ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B →
      1 - (n : ℝ) ^ (-B) ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
        (∀ k < t, (cubeRun (cubeSpace T M R) U a₀ policy T words t).1[k]? =
          some (lis (vals (DynLIS.applyOps a₀
            (played policy (cubeRun (cubeSpace T M R) U a₀ policy T words t).1 (k + 1)))))) ∧
        (cubePrep (cubeSpace T M R) U a₀ T words : ℝ) ≤ K * (n * Real.log (n + U) ^ C) ∧
        (∀ x ∈ cubeCosts (cubeSpace T M R) U a₀ policy T words t,
          (x : ℝ) ≤ K * ((n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + U) ^ C)) ∧
        ∀ s ≤ t, (cubeMemory (cubeSpace T M R) U a₀ policy T words s : ℝ) ≤ K * (n * Real.log (n + U) ^ C) ∧
          Space.Recent (cubeSlow T M R) (cubeSpace T M R) policy (ranks T M words) U a₀ s := by
  refine ⟨46, fun B hB => ⟨2 ^ 671 * ((2 * ⌈B⌉₊ + 8 + ⌈B⌉₊ : ℕ) : ℝ) ^ 2, fun n hn => ?_⟩⟩
  obtain ⟨hbits, -⟩ := CubeSpace.1 ⌈B⌉₊ ⌈B⌉₊ (List.replicate n none) n (List.length_replicate ..) hn
  refine ⟨side (n + 3), side (n + 3) ^ 2, _, _, hbits, fun U _ a₀ hlen hval policy hpol t ht => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hBa : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
  have ht' : t ≤ n ^ ⌈B⌉₊ := by
    have h1 : (t : ℝ) ≤ (n : ℝ) ^ (⌈B⌉₊ : ℝ) := ht.trans (Real.rpow_le_rpow_of_exponent_le hn1 hBa)
    rw [Real.rpow_natCast] at h1
    exact_mod_cast h1
  have main := (CubeSpace.1 ⌈B⌉₊ ⌈B⌉₊ a₀ n hlen hn).2 U policy t hval hpol ht'
  have hp : 1 - (n : ℝ) ^ (-B) ≤ 1 - 1 / (n : ℝ) ^ ⌈B⌉₊ := by
    rw [Real.rpow_neg hn0.le, one_div]
    have h1 : (n : ℝ) ^ B ≤ (n : ℝ) ^ ⌈B⌉₊ := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn1 hBa
    have := inv_anti₀ (Real.rpow_pos_of_pos hn0 B) h1
    linarith
  refine hp.trans (main.trans (prob_mono fun words _ h => ?_))
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  refine ⟨fun k hk => ?_, ?_, fun x hx => ?_, fun s hs => ⟨?_, (h4 s hs).2⟩⟩
  · by_contra hne
    exact h1 ⟨k, hk, hne⟩
  · exact h2.trans (le_of_eq (mul_left_comm _ _ _))
  · exact (h3 x hx).trans (le_of_eq (mul_assoc _ _ _))
  · exact (h4 s hs).1.trans (le_of_eq (mul_left_comm _ _ _))

/-! ### The counts in the two proofs of the section -/

/-- *Correctness* of `thm:space`: "As `n' ≤ S ≤ M`, this gives at most `(t/(2M)+2)·2n'+12t ≤ 4n'+13t` pairs". -/
theorem space_pairs {n' S M t : ℕ} (h1 : n' ≤ S) (h2 : S ≤ M) (hM : 1 ≤ M) :
    ((t : ℚ) / (2 * M) + 2) * (2 * n') + 12 * t ≤ 4 * n' + 13 * t := by
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  have h : (n' : ℚ) ≤ M := by exact_mod_cast h1.trans h2
  have key : (t : ℚ) / (2 * M) * (2 * n') ≤ t := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h (show (0 : ℚ) ≤ t by positivity)]
  linarith

/-- *Correctness* of `thm:space`, the sum over the structures: structure `j` performs `t₀ j` assignments, so it has at
most `2n'+6·t₀ j` pairs; there are `k` structures and every assignment is performed on at most two of them. -/
theorem space_structures {n' t k : ℕ} (t₀ : ℕ → ℕ) (h : ∑ j ∈ Finset.range k, t₀ j ≤ 2 * t) :
    ∑ j ∈ Finset.range k, (2 * n' + 6 * t₀ j) ≤ k * (2 * n') + 12 * t := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum, smul_eq_mul]
  omega

/-- "During the other `M` it catches up: each assignment performs two logged assignments of this period on it, the last
time the present one and the one before."  Assignment `M+i` performs numbers `2i-1` and `2i`, and they are in the log. -/
theorem space_catch_up {M i : ℕ} (h : 1 ≤ i ∧ i ≤ M) :
    1 ≤ 2 * i - 1 ∧ 2 * i ≤ M + i ∧ (i = M → 2 * i - 1 = 2 * M - 1 ∧ 2 * i = M + i) := by omega

/-- *Proof of Theorem 1.1 of paper 1*: "`(V+X)G = Õ(S+M/S)` for the job": `V+X ≤ 5(S+M/S)`. -/
theorem local_rounds {S M : ℕ} (hS : 2 ≤ S) :
    Background.VV S M + Background.XX S M ≤ 5 * (S + M / S) := by
  have h : Background.XX S M ≤ 3 * (M / S) + 4 := by
    unfold Background.XX Background.qq
    have h1 : M < S * (M / S + 1) := Nat.lt_mul_div_succ M (by omega)
    have h2 : S * (M / S + 1) ≤ S / 2 * (3 * (M / S + 1)) := by
      rw [show S / 2 * (3 * (M / S + 1)) = 3 * (S / 2) * (M / S + 1) by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have h3 : (M + 1) / (S / 2) ≤ 3 * (M / S + 1) :=
      Nat.div_le_of_le_mul (by omega)
    omega
  unfold Background.VV
  omega

end RangeLIS.PaperText
