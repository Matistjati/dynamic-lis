module

public import Tests.LowerTapesGeometric
public import RangeLIS.Headline.WholeLowerMore
public meta import Tests.LowerTapesGeometric
public meta import RangeLIS.Headline.WholeLowerMore

/-!
# An unbounded-bit witness for each reduction

The machine waits for heads on every request. It computes a full LIS in one declared
tick on success. Its cost and correctness hypotheses hold for all finite streams,
including duplicates, empty streams, and arbitrarily many no-ops.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Tapes.Geometric

theorem success (K : ℕ) (a : List ℤ) (b : Bool) (ops : List WOp) :
    Answers (geometric.trace K a b ops) (answers K b a ops) := by
  intro j hj ε hε
  let k := 48 * (ops.length + 1)
  let t := fun w : Bits (k + 1) => (geometric.trace K a b ops (List.ofFn w)).2
  have hm := Counting.markov (B := k) t (expected K a b ops (k + 1)) (by
    unfold k
    push_cast
    linarith)
  refine ⟨k + 1, le_trans ?_
    (Counting.mono (p := fun w : Bits (k + 1) => ¬ k < t w) ?_)⟩
  · rw [Counting.compl]; linarith
  · intro w hw
    have hc : (geometric.trace K a b ops (List.ofFn w)).2 < (List.ofFn w).length := by
      rw [List.length_ofFn]
      exact Nat.lt_succ_of_le (not_lt.mp hw)
    exact ⟨hc, by rw [replied _ _ _ _ _ hc, List.getElem?_eq_getElem hj]⟩

theorem write_answers (K : ℕ) : ∀ (ws : Writes) (a : List ℤ),
    answers K true a (writeOps ws) = (lengthsA a ws).map (targetBit K)
  | [], _ => rfl
  | (p, y) :: ws, a => congrArg (targetBit K (lis (a.set p y)) :: ·)
      (write_answers K ws (a.set p y))

theorem paid_answers : ∀ (ops : List WOp) (a : List ℤ),
    answers 0 false a ops = (lengths a ops).map (· % 2)
  | [], _ => rfl
  | WOp.assign p y :: ops, a => paid_answers ops (a.set p y)
  | WOp.report :: ops, a => congrArg (lis a % 2 :: ·) (paid_answers ops a)

theorem write_time (K : ℕ) (a : List ℤ) (ws : Writes) :
    Expected (geometric.trace K a true (writeOps ws))
      (2 * (a.length : ℝ) ^ (0 : ℝ) + ws.length * 2) := by
  have h := expected K a true (writeOps ws)
  rw [show (writeOps ws).length = ws.length by simp [writeOps]] at h
  rw [Real.rpow_zero, show 2 * (1 : ℝ) + ws.length * 2 = 2 * ((ws.length : ℝ) + 1) by ring]
  exact h

theorem auto_hyps : geometric.AutoCorrect ∧ geometric.AutoCost 0 2 (fun _ => 2) := by
  refine ⟨?_, fun a ws _ _ _ => write_time 0 a ws⟩
  intro a ws _ _ _
  have h := success 0 a true (writeOps ws)
  rw [write_answers] at h
  exact h

theorem paid_hyps : geometric.PaidCorrect ∧
    geometric.PaidCost 0 2 (fun _ => 2) (fun _ => 2) := by
  constructor
  · intro a ops _ _ _
    have h := success 0 a false ops
    rwa [paid_answers] at h
  · intro a ops _ _ _
    have h := expected 0 a false ops
    rw [length_eq_nums, Nat.cast_add] at h
    rw [Real.rpow_zero, show 2 * (1 : ℝ) + nAssign ops * 2 + nReport ops * 2 =
      2 * (((nAssign ops : ℝ) + nReport ops) + 1) by ring]
    exact h

theorem fixed_hyps : geometric.FixedCorrect ∧ geometric.FixedCost 0 2 (fun _ => 2) := by
  refine ⟨?_, fun K a ws _ _ _ => write_time K a ws⟩
  intro K a ws ht _ _
  have h := success K a true (writeOps ws)
  have he : targetBit K = indicatorK K := by
    funext l
    rw [targetBit, ite_eq_right (by have := ht.1; omega)]
  rwa [write_answers, he] at h

theorem rate_two : Rate (fun _ => 2) 0 := by
  simpa only [Real.rpow_zero, mul_one] using rate_rpow 2 0

open RangeLIS.Headline

example (kb : ℕ) :=
  WholeLowerTapes_reduction kb geometric auto_hyps.1 0 2 0 _ auto_hyps.2
    rate_two le_rfl (by norm_num)

example (kb : ℕ) :=
  WholeLowerPaidParityTapes_reduction kb geometric paid_hyps.1 0 2 0 0 _ _ paid_hyps.2
    rate_two rate_two le_rfl le_rfl (by norm_num) (by norm_num)

example (kb : ℕ) :=
  WholeLowerThresholdTapes_reduction kb geometric fixed_hyps.1 0 2 0 _ fixed_hyps.2
    rate_two le_rfl (by norm_num)

end Tapes.Geometric
end RangeLIS.Lower.Whole
