module

public import RangeLIS.LowerWhole.TapesLimits
public import RangeLIS.LowerWhole.TapesCut

/-!
# Error of the fair-bit cutoff

Fix the stream and one answer. Cutting off a simulation loses at most `1/24` by Markov,
even if cost and errors are correlated. Independent repetitions reduce the resulting
`3/8` failure probability to at most `81/256`.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Tapes

open Counting

/-- Missing certifications at a fixed prefix can only be gained on exhausted tapes. -/
theorem mass_cut {f : List Bool → Result} (hf : Consistent f) (j r m k : ℕ) :
    mass f j r m ≤ mass f j r k + tail f k := by
  refine (mass_mono hf j r (Nat.le_add_left m k)).trans ?_
  unfold mass tail
  rw [prob_split _ k m, ← prob_first (β := Bits m) (fun w : Bits k => Cert f j r (List.ofFn w)),
    ← prob_first (β := Bits m) (fun w : Bits k => k ≤ (f (List.ofFn w)).2)]
  refine (Counting.mono ?_).trans (Counting.or_le _ _)
  intro w hw
  by_cases h : k ≤ (f (List.ofFn w.1)).2
  · exact Or.inr h
  have he : (f (List.ofFn w.1)).2 < (List.ofFn w.1).length := by rw [List.length_ofFn]; omega
  have e := (hf (List.ofFn w.1) (List.ofFn w.2)).2 he
  exact Or.inl ⟨he, by rw [← e]; exact hw.2⟩

theorem single_error {f : List Bool → Result} {E : ℝ} {out : List ℕ}
    (hf : Consistent f) (hc : Answers f out) (he : Expected f E) (j : ℕ) (hj : j < out.length)
    {k : ℕ} (hk : 24 * E ≤ k) :
    pr (fun w : Bits (k + 1) => (f (List.ofFn w)).1[j]? ≠ some out[j]) ≤ 3 / 8 := by
  have ht : tail f (k + 1) ≤ 1 / 24 :=
    Counting.markov (fun w => (f (List.ofFn w)).2) (he (k + 1)) hk
  have hp : 2 / 3 ≤ mass f j out[j] (k + 1) + tail f (k + 1) := by
    by_contra! h
    obtain ⟨m, hm⟩ := hc j hj ((2 / 3 - (mass f j out[j] (k + 1) + tail f (k + 1))) / 2)
      (by linarith)
    have hh := hm.trans (mass_cut hf j out[j] m (k + 1))
    linarith
  refine (Counting.mono (q := fun w => ¬Cert f j out[j] (List.ofFn w))
    (fun _ hw h => hw h.2)).trans ?_
  rw [Counting.compl]
  unfold mass at hp
  linarith

section

variable {α β : Type} [Fintype α] [Nonempty α] [Fintype β]

theorem prob_select (p : α → Prop) [DecidablePred p] (q s : β → Prop) :
    pr (fun w : α × β => if p w.1 then q w.2 else s w.2) =
      pr p * pr q + (1 - pr p) * pr s := by
  rw [prod_ex, ← avg_branch]
  apply congrArg ex
  funext x
  by_cases h : p x <;> simp only [h, ite_true, ite_false]

theorem majority_error {γ : Type} [DecidableEq γ] (f : α → γ) (r : γ)
    (h : pr (fun w => f w ≠ r) ≤ 3 / 8) :
    pr (fun w : Three α => majority3 (f w.1) (f w.2.1) (f w.2.2) ≠ r) ≤ 81 / 256 := by
  let p := fun w => f w ≠ r
  let q := fun w : α × α => if p w.1 then True else p w.2
  let s := fun w : α × α => if p w.1 then p w.2 else False
  refine (Counting.mono (q := fun w => if p w.1 then q w.2 else s w.2) ?_).trans ?_
  · intro w hw
    simp only [p, q, s, majority3] at *
    split_ifs at * <;> grind
  have ht : pr (fun _ : α => True) = 1 := all_true (fun _ => trivial)
  have he : pr (fun _ : α => False) = 0 := by rw [pr_eq]; simp
  rw [prob_select p q s, show pr q = _ from prob_select p (fun _ : α => True) p,
    show pr s = _ from prob_select p p (fun _ : α => False), ht, he]
  have hu : pr p ≤ 3 / 8 := h
  have hl := Counting.nn p
  have hh : 0 ≤ (3 / 8 - pr p) * (27 / 32 + pr p * (9 / 4 - 2 * pr p)) :=
    mul_nonneg (by linarith) (add_nonneg (by norm_num) (mul_nonneg hl (by linarith)))
  linarith

end

end Tapes
end RangeLIS.Lower.Whole
