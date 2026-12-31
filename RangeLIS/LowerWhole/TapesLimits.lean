module

public import RangeLIS.LowerWhole.TapesAverage

/-!
# Unbounded success and expected time as limits

Uniform bit prefixes give monotone sequences for the probability of certified success and
for the expected truncated work. The chance of running out of tape tends to zero whenever
the latter sequence is bounded. In particular requiring completion of the full stream in
`Answers` does not discard an event of positive probability.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Tapes

open Counting Filter

noncomputable def mass (f : List Bool → Result) (j r m : ℕ) :=
  pr (fun w : Bits m => Cert f j r (List.ofFn w))

noncomputable def mean (f : List Bool → Result) (m : ℕ) :=
  ex (fun w : Bits m => ((f (List.ofFn w)).2 : ℝ))

noncomputable def tail (f : List Bool → Result) (m : ℕ) :=
  pr (fun w : Bits m => m ≤ (f (List.ofFn w)).2)

variable {f : List Bool → Result} {E : ℝ}

theorem mass_mono (hf : Consistent f) (j r : ℕ) : Monotone (mass f j r) := by
  intro m n h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold mass
  rw [prob_split _ m k, ← prob_first (β := Bits k)]
  exact Counting.mono fun w h => hf.cert (List.ofFn w.1) (List.ofFn w.2) h

theorem mean_mono (hf : Consistent f) : Monotone (mean f) := by
  intro m n h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold mean
  rw [avg_split (fun u => ((f u).2 : ℝ)) m k, ← avg_first (β := Bits k)]
  apply ex_mono
  intro w
  exact Nat.cast_le.mpr ((hf (List.ofFn w.1) (List.ofFn w.2)).1.le.trans (min_le_right _ _))

theorem mass_bdd (f : List Bool → Result) (j r : ℕ) : BddAbove (Set.range (mass f j r)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨m, rfl⟩
  unfold mass
  have h := nn (fun w : Bits m => ¬ Cert f j r (List.ofFn w))
  rw [Counting.compl] at h
  linarith

theorem answers_limit (hf : Consistent f) (out : List ℕ) : Answers f out ↔
    ∀ (j : ℕ) (hj : j < out.length), ∃ p : ℝ, 2 / 3 ≤ p ∧
      Tendsto (mass f j out[j]) atTop (nhds p) := by
  constructor
  · intro h j hj
    have hb := mass_bdd f j out[j]
    refine ⟨_, ?_, tendsto_atTop_ciSup (mass_mono hf j out[j]) hb⟩
    by_contra! hlt
    obtain ⟨m, hm⟩ := h j hj ((2 / 3 - ⨆ m, mass f j out[j] m) / 2) (by linarith)
    linarith [show 2 / 3 - (2 / 3 - ⨆ m, mass f j out[j] m) / 2 ≤ mass f j out[j] m
      from hm, le_ciSup hb m]
  · intro h j hj ε hε
    obtain ⟨p, hp, t⟩ := h j hj
    obtain ⟨m, hm⟩ := (t.eventually (lt_mem_nhds (show 2 / 3 - ε < p by linarith))).exists
    exact ⟨m, le_of_lt hm⟩

theorem expected_limit (hf : Consistent f) : Expected f E ↔
    ∃ c : ℝ, c ≤ E ∧ Tendsto (mean f) atTop (nhds c) := by
  constructor
  · intro h
    have he : ∀ m, mean f m ≤ E := h
    have hb : BddAbove (Set.range (mean f)) := ⟨E, by rintro _ ⟨m, rfl⟩; exact he m⟩
    exact ⟨_, ciSup_le he, tendsto_atTop_ciSup (mean_mono hf) hb⟩
  · rintro ⟨c, hc, t⟩ m
    exact ((mean_mono hf).ge_of_tendsto t m).trans hc

end Tapes
end RangeLIS.Lower.Whole
