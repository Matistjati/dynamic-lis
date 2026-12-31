module

public import Tests.LowerTapes
public import RangeLIS.LowerWhole.TapesMain
public meta import Tests.LowerTapes
public meta import RangeLIS.LowerWhole.TapesMain

/-!
# Geometric waiting on every request

At each tick the current request completes with probability one half. Preprocessing
and every subsequent request have expected charge at most two, even with no clock.
The example has no finite worst-case bound, even for one fixed stream.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Tapes.Geometric

variable (K : ℕ) (a : List ℤ) (b : Bool) (ops : List WOp)

theorem stopped : (play geometric.next b none ops).2 = 0 := by
  induction ops with
  | nil => rfl
  | cons o os ih => exact (Nat.zero_add _).trans ih

theorem no_bits : (geometric.trace K a b ops []).2 = 0 :=
  (Nat.zero_add _).trans (stopped b ops)

theorem heads (o : WOp) (u : List Bool) :
    (geometric.trace K a b (o :: ops) (true :: u)).2 =
      1 + (geometric.trace K (update a o) b ops u).2 := rfl

theorem tails (u : List Bool) :
    (geometric.trace K a b ops (false :: u)).2 = 1 + (geometric.trace K a b ops u).2 := by
  let r := geometric.simulate (K, a) u
  let t := play geometric.next b r.1.2 ops
  change r.2 + 1 + t.2 = 1 + (r.2 + t.2)
  omega

/-- Prefixes of arbitrarily long runs at fixed input, ending in successful builds. -/
theorem long_build (m : ℕ) :
    (geometric.trace K a true [] (List.replicate m false ++ [true])).2 = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.cons_append, tails, ih]; omega

/-- Every length of the all-false tape times out. -/
theorem no_heads (m : ℕ) :
    (geometric.trace K a b ops (List.replicate m false)).2 = m := by
  induction m with
  | zero => exact no_bits K a b ops
  | succ m ih => rw [List.replicate_succ, tails, ih]; omega

theorem mean_tails (n : ℕ) :
    ex (fun w : Bits n => ((geometric.trace K a b ops (false :: List.ofFn w)).2 : ℝ)) =
      1 + mean (geometric.trace K a b ops) n := by
  simp only [tails, Nat.cast_add, Nat.cast_one, avg_add, Counting.avg_const, mean]

theorem expected : Expected (geometric.trace K a b ops) (2 * ((ops.length : ℝ) + 1)) := by
  intro n
  induction n generalizing a ops with
  | zero =>
    simp only [List.ofFn_zero, no_bits, Nat.cast_zero, Counting.avg_const]
    positivity
  | succ n ih =>
    rw [avg_cons (fun u => ((geometric.trace K a b ops u).2 : ℝ)) n, mean_tails]
    have h₀ : mean (geometric.trace K a b ops) n ≤ 2 * ((ops.length : ℝ) + 1) := ih a ops
    have h₁ : ex (fun w : Bits n =>
        ((geometric.trace K a b ops (true :: List.ofFn w)).2 : ℝ)) ≤
        1 + 2 * (ops.length : ℝ) := by
      cases ops with
      | nil =>
        change ex (fun _ : Bits n => ((1 : ℕ) : ℝ)) ≤ _
        rw [Counting.avg_const]
        norm_num
      | cons o os =>
        simp only [heads, Nat.cast_add, Nat.cast_one, avg_add, Counting.avg_const,
          List.length_cons]
        exact add_le_add_right (ih (update a o) os) _
    linarith

def answers (K : ℕ) (b : Bool) : List ℤ → List WOp → List ℕ
  | _, [] => []
  | a, o :: os =>
    let t := answers K b (update a o) os
    if emits b o then targetBit K (lis (update a o)) :: t else t

theorem reply_bit (u : List Bool) (h : (geometric.trace K a b ops u).2 < u.length) :
    (geometric.simulate (K, a) u).1.1 = targetBit K (lis a) := by
  induction u with
  | nil => cases h
  | cons x u ih =>
    cases x with
    | false =>
      rw [tails, List.length_cons] at h
      exact ih (by omega)
    | true =>
      change (decide (targetBit K (fast a) = 1)).toNat = _
      rw [fast_eq]
      have h₁ : targetBit K (lis a) ≤ 1 := by
        unfold targetBit indicatorK
        split_ifs <;> omega
      rcases Nat.eq_zero_or_pos (targetBit K (lis a)) with e | e
      · rw [e]; rfl
      · rw [show targetBit K (lis a) = 1 by omega]; rfl

theorem replied (u : List Bool) (h : (geometric.trace K a b ops u).2 < u.length) :
    (geometric.trace K a b ops u).1 = answers K b a ops := by
  induction u generalizing a ops with
  | nil => cases h
  | cons x u ih =>
    cases x with
    | false =>
      rw [tails, List.length_cons] at h
      exact ih a ops (by omega)
    | true =>
      cases ops with
      | nil => rfl
      | cons o os =>
        rw [heads, List.length_cons] at h
        have ht := ih (update a o) os (by omega)
        let r := geometric.simulate (K, update a o) u
        have hr : r.1.1 = targetBit K (lis (update a o)) :=
          reply_bit K (update a o) b os u (by omega)
        change (if emits b o then r.1.1 :: (geometric.trace K (update a o) b os u).1
          else (geometric.trace K (update a o) b os u).1) = _
        rw [hr, ht, answers]

end Tapes.Geometric
end RangeLIS.Lower.Whole
