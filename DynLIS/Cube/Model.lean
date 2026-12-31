module

public import DynLIS.Cube.DirectLayout

/-!
# A run of the algorithm against a policy: the vocabulary of `DynLIS/HeadlineCube.lean`

Then the lemmas that connect them with `DirectLIS.Fixed.certified`, which counts expanded tapes and compares with the recursive
reference `DirectLIS.truth`.
-/

@[expose] public section

namespace DynLIS.Headline

/-- The first `k` assignments of a run in which the reported lengths are `answers`: assignment number `i` (from 0) is what the policy
chooses after the first `i` lengths, which it gets latest first. -/
def played (policy : List ℕ → ℕ × ℤ) (answers : List ℕ) (k : ℕ) : List (ℕ × ℤ) :=
  (List.range k).map fun i => policy (answers.take i).reverse

/-- For some `t < s` the length reported after assignment number `t` is missing, or it is not the length of a longest strictly
increasing subsequence of the array at that time: `a₀` with the assignments `0, …, t` of this run applied. -/
abbrev SomeWrong (a₀ : Arr) (policy : List ℕ → ℕ × ℤ) (s : ℕ) (answers : List ℕ) : Prop :=
  ∃ t < s, answers[t]? ≠ some (lis (vals (applyOps a₀ (played policy answers (t + 1)))))

/-- How the algorithm reads its random words. At scale `k` word `r` gives the rank `1 + (word mod 2^p)`, where `2^p` is the least power
of two that is at least `800 T 2^k`. -/
def ranks (T M : ℕ) {w R : ℕ} (words : Fin R → Fin (2 ^ w)) : DirectLIS.Tape (DirectLIS.Shared.Scale M) R :=
  fun k r => (words r : ℕ) % 2 ^ Nat.clog 2 (800 * (T * 2 ^ (k : ℕ))) + 1

/-- Every entry of the internal reference stream `DirectLIS.truth` is the LIS of the array at its time. -/
theorem truth_exact (policy : List ℕ → ℕ × ℤ) (s : ℕ) : ∀ (a : Arr) (h : List ℕ) (t : ℕ), t < s →
    (DirectLIS.truth policy a h s)[t]? = some (lis (vals (applyOps a ((List.range (t + 1)).map fun i =>
      policy (((DirectLIS.truth policy a h s).take i).reverse ++ h))))) := by
  induction s with
  | zero => intro a h t ht; omega
  | succ s ih =>
    intro a h t ht
    cases t with
    | zero => simp [DirectLIS.truth, DirectLIS.apply, applyOps]
    | succ t =>
      rw [List.range_succ_eq_map]
      simp only [DirectLIS.truth, List.getElem?_cons_succ]
      rw [ih _ _ t (by omega)]
      simp [applyOps, DirectLIS.apply, Function.comp_def]

/-- An answer stream equal to the internal reference `DirectLIS.truth` has no wrong answer. -/
theorem not_wrong_of_truth {a₀ : Arr} {policy : List ℕ → ℕ × ℤ} {s : ℕ} {answers : List ℕ}
    (h : answers = DirectLIS.truth policy a₀ [] s) : ¬ SomeWrong a₀ policy s answers := by
  rintro ⟨t, ht, hne⟩
  apply hne
  rw [h]
  simpa [played] using truth_exact policy s a₀ [] t ht

/-- Different words give different tapes: at the largest scale a rank is the word plus one. -/
theorem ranks_injective (T M R : ℕ) :
    Function.Injective (ranks T M : (Fin R → Fin (2 ^ DirectLIS.Shared.width T M)) → _) := by
  intro f g h
  funext r
  have e := congrFun (congrFun h (DirectLIS.Shared.largest M)) r
  have top (u : Fin R → Fin (2 ^ DirectLIS.Shared.width T M)) :
      ranks T M u (DirectLIS.Shared.largest M) r = (u r : ℕ) + 1 :=
    congrArg (· + 1) (Nat.mod_eq_of_lt (u r).isLt)
  rw [top, top] at e
  exact Fin.ext (Nat.add_right_cancel e)

/-- The tapes that `DirectLIS.Fixed.certified` counts are those read from words. -/
theorem ranks_mem (T M R : ℕ) (words : Fin R → Fin (2 ^ DirectLIS.Shared.width T M)) :
    ranks T M words ∈ DirectLIS.tapes (DirectLIS.Shared.P T M) (2 ^ DirectLIS.Shared.width T M) R := by
  simp only [DirectLIS.tapes, Finset.mem_image]
  exact ⟨fun r => (words r : ℕ), by simp [DirectLIS.raw], rfl⟩

end DynLIS.Headline
