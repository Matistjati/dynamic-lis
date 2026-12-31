module

public import RangeLIS.LowerWhole.TapesCylinders

/-!
# Equivalence with an infinite sequence of fair bits

`Machine.infinite_tape` applies to every fixed input and stream. The per-answer
probabilities are product measures of increasing unions of cylinders. The expected
time is the integral of the supremum of the truncated times. A finite bound implies
almost-sure completion. No probability conditioning on a successful run is used.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole.Tapes

open RangeLIS.Lower.Rand MeasureTheory Filter
open scoped ENNReal Topology

namespace FairTape

variable {f : List Bool → Result}

theorem success_limit (hf : Consistent f) (j r : ℕ) :
    Tendsto (mass f j r) atTop (𝓝 (law.real (success f j r))) := by
  let S := fun n => {u : Tape | Cert f j r (segment n u)}
  have hm : Monotone S := by
    intro m n h u hu
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    change Cert _ _ _ (segment (m + k) u)
    rw [segment_add]
    exact hf.cert _ _ hu
  have he : success f j r = ⋃ n, S n := by ext; simp [success, S]
  have ht : Tendsto (law ∘ S) atTop (𝓝 (law (success f j r))) := by
    rw [he]
    exact tendsto_measure_iUnion_atTop hm
  have h := (ENNReal.tendsto_toReal (measure_ne_top law _)).comp ht
  exact h.congr' (Eventually.of_forall fun n => event n (fun x => Cert f j r (List.ofFn x)))

theorem replies_iff (hf : Consistent f) (out : List ℕ) : Answers f out ↔ Replies f out := by
  rw [answers_limit hf]
  constructor
  · intro h j hj
    obtain ⟨p, hp, t⟩ := h j hj
    rwa [← tendsto_nhds_unique t (success_limit hf j out[j])]
  · intro h j hj
    exact ⟨_, h j hj, success_limit hf j out[j]⟩

noncomputable def elapsed (f : List Bool → Result) (n : ℕ) (u : Tape) : ℝ≥0∞ :=
  (f (segment n u)).2

theorem elapsed_measurable (f : List Bool → Result) (n : ℕ) : Measurable (elapsed f n) :=
  (measurable_of_countable (fun x : Bits n => ((f (List.ofFn x)).2 : ℝ≥0∞))).comp
    (measurable_first n)

theorem elapsed_mono (hf : Consistent f) : Monotone (elapsed f) := by
  intro m n h u
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold elapsed
  rw [segment_add]
  exact Nat.cast_le.mpr ((hf _ _).1.le.trans (min_le_right _ _))

theorem integral_time (hf : Consistent f) :
    (∫⁻ u, time f u ∂law) = ⨆ n, ENNReal.ofReal (mean f n) := by
  change (∫⁻ u, ⨆ n, elapsed f n u ∂law) = _
  rw [lintegral_iSup (elapsed_measurable f) (elapsed_mono hf)]
  exact iSup_congr fun n => average n (fun x => (f (List.ofFn x)).2)

/-- The upper bound is applied to the full extended integral. -/
theorem budget_iff (hf : Consistent f) (E : ℝ) : Expected f E ↔ Budget f E := by
  rw [Budget, integral_time hf, iSup_le_iff]
  constructor
  · intro h
    have h₀ : 0 ≤ mean f 0 := by unfold mean ex; positivity
    exact ⟨h₀.trans (h 0), fun n => ENNReal.ofReal_le_ofReal (h n)⟩
  · exact fun h n => (ENNReal.ofReal_le_ofReal_iff h.1).mp (h.2 n)

/-- A finite expected charge excludes divergence except on a null event. -/
theorem completes (hf : Consistent f) (E : ℝ) (h : Expected f E) :
    ∀ᵐ u ∂law, ∃ n, (f (segment n u)).2 < n := by
  have hm : Measurable (time f) := Measurable.iSup (elapsed_measurable f)
  have he := ((budget_iff hf E).mp h).2
  filter_upwards [ae_lt_top hm (he.trans_lt ENNReal.ofReal_lt_top).ne] with u hu
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hu.ne
  have hb : ((f (segment n u)).2 : ℝ≥0∞) ≤ time f u :=
    le_iSup (fun k => elapsed f k u) n
  exact ⟨n, Nat.cast_lt.mp (hb.trans_lt hn)⟩

end FairTape

/-- The semantics of every fixed stream, for all three interfaces. -/
theorem Machine.infinite_tape (D : Machine) (K : ℕ) (a : List ℤ) (automatic : Bool)
    (ops : List WOp) : FairTape.Agrees (D.trace K a automatic ops) := by
  have h := D.consistent K a automatic ops
  exact ⟨FairTape.replies_iff h, FairTape.budget_iff h, FairTape.completes h⟩

end RangeLIS.Lower.Whole.Tapes
