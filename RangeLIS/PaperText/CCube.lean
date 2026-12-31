import RangeLIS.PaperText.CCubeText
import RangeLIS.PaperText.CCubeList
import RangeLIS.Headline.CubeWorst
import RangeLIS.Headline.CubeTime

/-! # Theorem 1.1 of paper 1 and `thm:cube-amortised`, derived from the headline theorems of the library -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText DynLIS.CubeOuter RangeLIS.Headline

/-- The adversary in the form of the library: it gets the lengths with the latest first, and positions start at 0. -/
def policyOf (adv : List ℕ → ℕ × ℤ) (seen : List ℕ) : ℕ × ℤ := ((adv seen.reverse).1 - 1, (adv seen.reverse).2)

theorem prob_eq_Pr {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob Finset.univ E = Pr E := by
  classical
  rw [Pr_eq]; unfold prob; rw [Finset.card_univ]

theorem applyOps_played {n U : ℕ} {A : Arr} {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv n U adv) (r : List ℕ) (k : ℕ) :
    DynLIS.applyOps (toList n A) (DynLIS.Headline.played (policyOf adv) r k) = toList n (arrAt A adv r k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold DynLIS.Headline.played at ih ⊢; unfold DynLIS.applyOps at ih ⊢
    rw [List.range_succ, List.map_append, List.foldl_append, ih, arrAt, toList_update (hadv _).1]
    simp [policyOf]

theorem right_of_not_wrong {n U : ℕ} {A : Arr} {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv n U adv) {t : ℕ} {r : List ℕ}
    (h : ¬ DynLIS.Headline.SomeWrong (toList n A) (policyOf adv) t r) : ∀ i < t, r[i]? = some (lisArr n (arrAt A adv r (i+1))) := fun i hi => by
  have h1 := not_not.1 fun h2 => h ⟨i, hi, h2⟩
  rw [h1, applyOps_played hadv, lis_toList]

theorem small_list {n U : ℕ} {A : Arr} (hA : Small n U A) : ∀ y, some y ∈ toList n A → |y| ≤ U := fun y hy => by
  obtain ⟨i, h1, h2, h3⟩ := mem_toList hy; exact hA i y h1 h2 h3

/-- The exponent `B` of the text is a real number; the library has a natural one. -/
theorem ceil_exp {B : ℝ} {n t : ℕ} (hn : 2 ≤ n) (ht : (t : ℝ) ≤ (n : ℝ) ^ B) :
    t ≤ n ^ ⌈B⌉₊ ∧ 1 - (n : ℝ) ^ (-B) ≤ 1 - 1 / (n : ℝ) ^ ⌈B⌉₊ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h : (n : ℝ) ^ B ≤ (n : ℝ) ^ ⌈B⌉₊ := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn' (Nat.le_ceil B)
  refine ⟨by exact_mod_cast ht.trans h, ?_⟩
  rw [Real.rpow_neg (by linarith), ← one_div]
  have := one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) B) h
  linarith

end RangeLIS.PaperText.Cube

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube DynLIS.CubeOuter RangeLIS.Headline

/-- **Theorem 1.1 of paper 1** (§"Result for the whole array"): "There is a constant `C` such that for every `B ≥ 1` the following holds, where the constants in `O(·)`
depend on `B` only. Let `n ≥ 2` and `U ≥ 1`. There is a randomised structure for arrays of `n` positions in which all values … have absolute value at most
`U`. … The structure draws `O(log² n)` random bits once, in preprocessing. Consider any initial array, any adversary that chooses every assignment from
the lengths reported so far, and any number `t ≤ n^B` of assignments. With probability at least `1-n^{-B}` all of the following hold.
(a) After each of the `t` assignments the structure reports `LIS(A[1..n])`. (b) Preprocessing takes `O(n log^C(n+U))` time. (c) Every single assignment,
with its report, takes `O(n^{1/3} log^C(n+U))` time." Here `C = 46`.

`K` is the constant in all `O(·)`. The structure is the program `cubeSlow` with side `T`, `R` words of `w` bits, and the bound `U`; `T`, `R`, `w` depend on
`n` and `B` only: they are chosen before `U`. The numbers `words` are uniform. `cubePrep` counts one step for every random bit. (a) and the times are one event.
Difference: "time" is the number of steps in the cost model of the library, not on a word RAM (`RangeLIS.Machine` has theorems about a word RAM; not
used here), and the program is a variant of the algorithm that the text describes (appendix "formal"). -/
theorem thm_cube : ∃ C : ℕ, ∀ B : ℝ, 1 ≤ B → ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → ∃ T R w : ℕ, ((w * R : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    ∀ U : ℕ, 1 ≤ U → ∀ A, Small n U A → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B →
      1 - (n : ℝ) ^ (-B) ≤ Pr fun words : Fin R → Fin (2 ^ w) =>
        let r := (cubeRun (cubeSlow T (T ^ 2) R) U (toList n A) (policyOf adv) T words t).1
        (∀ i < t, r[i]? = some (lisArr n (arrAt A adv r (i+1)))) ∧
        (cubePrep (cubeSlow T (T ^ 2) R) U (toList n A) T words : ℝ) ≤ K * (n * Real.log (n + U) ^ C) ∧
        ∀ y ∈ cubeCosts (cubeSlow T (T ^ 2) R) U (toList n A) (policyOf adv) T words t, (y : ℝ) ≤ K * ((n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) := by
  refine ⟨46, fun B _ => ⟨2 ^ 662 * ((2 * ⌈B⌉₊ + 8 + ⌈B⌉₊ : ℕ) : ℝ) ^ 2, fun n hn => ⟨side (n + 3), DirectLIS.repetitions (n + 3) (2 * ⌈B⌉₊ + 8 + ⌈B⌉₊),
    DirectLIS.Shared.width (side (n + 3)) (side (n + 3) ^ 2), ?_, fun U _ A hA adv hadv t ht => ?_⟩⟩⟩
  · exact (CubeWorst.1 ⌈B⌉₊ ⌈B⌉₊ (toList n fun _ => none) n (length_toList _ _) hn).1
  · obtain ⟨h1, h2⟩ := ceil_exp hn ht
    have H := (CubeWorst.1 ⌈B⌉₊ ⌈B⌉₊ (toList n A) n (length_toList _ _) hn).2 U (policyOf adv) t (small_list hA) (fun seen => (hadv _).2.2) h1
    rw [prob_eq_Pr] at H
    refine h2.trans (H.trans (Pr_mono fun words h => ⟨right_of_not_wrong hadv h.1, h.2.1.trans (le_of_eq (by ring)), fun y hy => (h.2.2 y hy).trans (le_of_eq (by ring))⟩))

/-- **`thm:cube-amortised`** (§"The total cost, amortised"): "Theorem 1.1 of paper 1 holds with the following in place of (c): for every `t' ≤ t` the first `t'`
assignments, with their reports, take at most `t' · O(n^{1/3} log^C(n+U))` time together." The program is `cubeOps`, whose chain is that of this section: a
block is built again in one go after its local events. Difference: as in `thm_cube`, steps of the cost model, and `cubeOps` is a variant of the algorithm of
the text. -/
theorem thm_cube_amortised : ∃ C : ℕ, ∀ B : ℝ, 1 ≤ B → ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → ∃ T R w : ℕ, ((w * R : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    ∀ U : ℕ, 1 ≤ U → ∀ A, Small n U A → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B →
      1 - (n : ℝ) ^ (-B) ≤ Pr fun words : Fin R → Fin (2 ^ w) =>
        let r := (cubeRun (cubeOps T (T ^ 2) R) U (toList n A) (policyOf adv) T words t).1
        (∀ i < t, r[i]? = some (lisArr n (arrAt A adv r (i+1)))) ∧
        (cubePrep (cubeOps T (T ^ 2) R) U (toList n A) T words : ℝ) ≤ K * (n * Real.log (n + U) ^ C) ∧
        ∀ t' ≤ t, ((cubeRun (cubeOps T (T ^ 2) R) U (toList n A) (policyOf adv) T words t').2 : ℝ) ≤
          t' * (K * ((n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C)) := by
  refine ⟨46, fun B _ => ?_⟩
  obtain ⟨K, hK⟩ := CubeTime.1 ⌈B⌉₊ ⌈B⌉₊
  refine ⟨K, fun n hn => ⟨side (n + 3), DirectLIS.repetitions (n + 3) (2 * ⌈B⌉₊ + 8 + ⌈B⌉₊),
    DirectLIS.Shared.width (side (n + 3)) (side (n + 3) ^ 2), ?_, fun U _ A hA adv hadv t ht => ?_⟩⟩
  · exact (hK (toList n fun _ => none) n (length_toList _ _) hn).1
  · obtain ⟨h1, h2⟩ := ceil_exp hn ht
    have H := (hK (toList n A) n (length_toList _ _) hn).2 U (policyOf adv) t (small_list hA) (fun seen => (hadv _).2.2) h1
    rw [prob_eq_Pr] at H
    refine h2.trans (H.trans (Pr_mono fun words h => ⟨right_of_not_wrong hadv h.1, h.2.1.trans (le_of_eq (by ring)), fun t' ht' => (h.2.2 t' ht').trans (le_of_eq (by ring))⟩))

end RangeLIS.PaperText
