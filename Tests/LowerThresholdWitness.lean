module

public import Tests.LowerMasksWitness
public import Tests.LowerThreshold
public import RangeLIS.LowerWhole.ThresholdMain
public meta import Tests.LowerMasksWitness
public meta import Tests.LowerThreshold
public meta import RangeLIS.LowerWhole.ThresholdMain

/-!
# A randomised structure satisfying the threshold hypotheses

The structure recomputes from scratch at unit declared cost. This tests that the hypotheses
on the structure have a model. It makes no claim about RAM time.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

theorem thresholdBit_exec (K h : ℕ) (ω c : Fin 3) : ∀ (ws : Writes) (s : List ℤ),
    ((thresholdBit.inst K h ω).exec (c, K, s) ws).1 =
      (lengthsA s ws).map (fun l => if c = 0 then 1 - indicatorK K l else indicatorK K l) ∧
    ((thresholdBit.inst K h ω).exec (c, K, s) ws).2 = ws.length
  | [], _ => ⟨rfl, rfl⟩
  | (p, y) :: ws, s => by
    obtain ⟨hl, ht⟩ := thresholdBit_exec K h ω c ws (s.set p y)
    constructor
    · change (if c = 0 then 1 - indicatorK K (fast (s.set p y)) else
        indicatorK K (fast (s.set p y))) ::
          ((thresholdBit.inst K h ω).exec (c, K, s.set p y) ws).1 = _
      rw [fast_eq, hl]; rfl
    · change 1 + ((thresholdBit.inst K h ω).exec (c, K, s.set p y) ws).2 = _
      rw [ht, List.length_cons, Nat.add_comm]

theorem thresholdBit_hyps : thresholdBit.RCorrect ∧ thresholdBit.RCost 1 1 (fun _ => 1) := by
  constructor
  · intro K h a ws _ _ _ _ _ j _
    refine two_good.trans (Counting.mono ?_)
    intro ω hω
    change ((thresholdBit.inst K h ω).exec (ω, K, a) ws).1[j]? = _
    rw [(thresholdBit_exec K h ω ω ws a).1]
    simp only [hω, ite_false, List.getElem?_map]
  · intro K h a ws _ _ _ _ _
    have e : (fun ω : thresholdBit.Coin h => ((thresholdBit.build K h ω a).2 : ℝ) +
        (((thresholdBit.inst K h ω).exec (thresholdBit.build K h ω a).1 ws).2 : ℝ)) =
        fun _ => (a.length : ℝ) + (ws.length : ℝ) := by
      funext ω
      exact congrArg (fun k : ℕ => (a.length : ℝ) + (k : ℝ)) (thresholdBit_exec K h ω ω ws a).2
    rw [e, Counting.avg_const, Real.rpow_one, one_mul, mul_one]

example (kb : ℕ) :=
  threshold_reduction kb thresholdBit thresholdBit_hyps.1 1 1 0 _ thresholdBit_hyps.2
    rate_one le_rfl (by norm_num)

end RangeLIS.Lower.Whole
