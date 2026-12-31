module

public import RangeLIS.LowerWhole.TapesAdapters

/-!
# From unbounded fair bits to finite seeds

For every rate envelope the clock lemma supplies a single pair of natural numbers
`W, d`. Below that clock, three independent simulations implement the hypotheses
of the finite-seed lower bounds with the same rates.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Tapes.Machine

variable {D : Tapes.Machine} {W d h : ℕ} {cP KP : ℝ} {U Q : ℕ → ℝ}

theorem correct_on {K : ℕ} {a : List ℤ} {automatic : Bool} {ops : List WOp}
    {xs : List ℕ} {E : ℝ} {f : ℕ → ℕ} (g : ℕ → ℕ) (hg : ∀ l, g (f l) = f l)
    (hc : Answers (D.trace K a automatic ops) (xs.map f))
    (he : Expected (D.trace K a automatic ops) E)
    (ht : E ≤ ((W * (h + 1) ^ d : ℕ) : ℝ))
    (recv : Coin W d h → List ℕ) (eq : ∀ w, recv w = (D.trace3 K a automatic ops w).1)
    (j : ℕ) (hj : j < xs.length) :
    2 / 3 ≤ pr (fun w => ((recv w)[j]?).map g = (xs[j]?).map f) := by
  refine (correct_three hc he (W := W) (d := d) (h := h) ht j
    (by rw [List.length_map]; exact hj)).trans (Counting.mono ?_)
  intro w hw
  rw [eq, hw, List.getElem_map, Option.map_some, hg, List.getElem?_eq_getElem hj]
  rfl

theorem auto_correct (hc : D.AutoCorrect) (he : D.AutoCost cP KP U)
    (ht : Clock W d cP KP U (fun _ => 0)) : (D.auto W d).RCorrectUpTo (· % 2) := by
  intro h a ws hn hs hl ho hv j hj
  exact correct_on (· % 2) (fun _ => Nat.mod_mod _ _)
    (hc a ws hn hs hv) (he a ws hn hs hv) (ht.writes (List.length_pos_iff.mpr hn) hl ho)
    _ (fun w : Coin W d h => D.auto_out a ws w) j (by rw [lengthsA_length]; exact hj)

theorem fixed_correct (hc : D.FixedCorrect) (he : D.FixedCost cP KP U)
    (ht : Clock W d cP KP U (fun _ => 0)) : (D.fixed W d).RCorrect := by
  intro K h a ws hk hs hl ho hv j hj
  have hp := correct_on (f := indicatorK K) id (fun _ => rfl)
    (hc K a ws hk hs hv) (he K a ws hk hs hv)
    (ht.writes (hk.1.trans hk.2.1) hl ho) _ (fun w : Coin W d h => D.writes_out K a ws w) j
    (by rw [lengthsA_length]; exact hj)
  simp only [Option.map_id_fun, id] at hp
  exact hp

theorem paid_correct (hc : D.PaidCorrect) (he : D.PaidCost cP KP U Q)
    (ht : Clock W d cP KP U Q) : (D.paid W d).RCorrectUpTo (· % 2) := by
  intro h a ops hn hs hl ho hv j hj
  have hw := length_eq_nums ops
  exact correct_on (· % 2) (fun _ => Nat.mod_mod _ _)
    (hc a ops hn hs hv) (he a ops hn hs hv)
    (ht h _ _ _ (List.length_pos_iff.mpr hn) hl (by omega) (by omega))
    _ (fun w : Coin W d h => D.paid_out a ops w) j (by rw [lengths_length]; exact hj)

variable {a b : ℝ}

/-- The automatic parity interface. -/
theorem finite_auto (hc : D.AutoCorrect) (he : D.AutoCost cP KP U) (hu : Rate U a) :
    ∃ W d : ℕ, (D.auto W d).RCorrectUpTo (· % 2) ∧
      (D.auto W d).RCostA (max cP 0) (3 * |KP| + 1) (overhead U) := by
  obtain ⟨W, d, h⟩ := clock_exists hu (rate_zero (a := 0)) cP KP
  exact ⟨W, d, auto_correct hc he h, auto_cost he W d⟩

/-- All lengths of each legal stream must lie in the two-element promise. -/
theorem finite_fixed (hc : D.FixedCorrect) (he : D.FixedCost cP KP U) (hu : Rate U a) :
    ∃ W d : ℕ, (D.fixed W d).RCorrect ∧
      (D.fixed W d).RCost (max cP 0) (3 * |KP| + 1) (overhead U) := by
  obtain ⟨W, d, h⟩ := clock_exists hu (rate_zero (a := 0)) cP KP
  exact ⟨W, d, fixed_correct hc he h, fixed_cost he W d⟩

/-- Paid reports preserve separate update and query rates. -/
theorem finite_paid (hc : D.PaidCorrect) (he : D.PaidCost cP KP U Q)
    (hu : Rate U a) (hq : Rate Q b) :
    ∃ W d : ℕ, (D.paid W d).RCorrectUpTo (· % 2) ∧
      (D.paid W d).RCostW (max cP 0) (3 * |KP| + 1) (overhead U) (overhead Q) := by
  obtain ⟨W, d, h⟩ := clock_exists hu hq cP KP
  exact ⟨W, d, paid_correct hc he h, paid_cost he W d⟩

end Tapes.Machine
end RangeLIS.Lower.Whole
