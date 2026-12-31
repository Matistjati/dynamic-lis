module

public import RangeLIS.LowerWhole.TapesBudget

/-!
# Interaction with the finite-seed structures

For the three interfaces, the algorithm executed by the OMv reduction is exactly the
three-copy run. The same charge includes the build and every request, even silent ones.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Tapes.Machine

variable (D : Tapes.Machine) {W d h : ℕ}

theorem exec_writes (K : ℕ) (w : Coin W d h) : ∀ (ws : Writes) (s : Three D.Live),
    ((D.fixed W d).inst K h w).exec s ws = play D.ask3 true s (writeOps ws)
  | [], _ => rfl
  | (p, y) :: ws, s => by
    let r := D.ask3 s (.assign p y)
    exact congrArg (fun t : Result => (r.1.1 :: t.1, r.2 + t.2)) (exec_writes K w ws r.1.2)

theorem exec_paid (w : Coin W d h) : ∀ (ops : List WOp) (s : Three D.Live),
    (((D.paid W d).inst h w).exec s ops).2 = play D.ask3 false s ops
  | [], _ => rfl
  | WOp.assign p y :: ops, s => by
    let r := D.ask3 s (.assign p y)
    exact congrArg (fun t : Result => (t.1, r.2 + t.2)) (exec_paid w ops r.1.2)
  | WOp.report :: ops, s => by
    let r := D.ask3 s .report
    exact congrArg (fun t : Result => (r.1.1 :: t.1, r.2 + t.2)) (exec_paid w ops r.1.2)

theorem writes_out (K : ℕ) (a : List ℤ) (ws : Writes) (w : Coin W d h) :
    (((D.fixed W d).inst K h w).exec ((D.fixed W d).build K h w a).1 ws).1 =
      (D.trace3 K a true (writeOps ws) w).1 := by
  have e := congrArg Prod.fst (D.exec_writes K w ws (D.start3 K a w).1)
  exact e

theorem paid_out (a : List ℤ) (ops : List WOp) (w : Coin W d h) :
    (((D.paid W d).inst h w).exec ((D.paid W d).build h w a).1 ops).2.1 =
      (D.trace3 0 a false ops w).1 := by
  have e := congrArg Prod.fst (D.exec_paid w ops (D.start3 0 a w).1)
  exact e

theorem auto_out (a : List ℤ) (ws : Writes) (w : Coin W d h) :
    (((D.auto W d).inst h w).exec ((D.auto W d).build h w a).1 ws).1 =
      (D.trace3 0 a true (writeOps ws) w).1 := D.writes_out 0 a ws w

theorem writes_time (K : ℕ) (a : List ℤ) (ws : Writes) (w : Coin W d h) :
    (((D.fixed W d).build K h w a).2 : ℝ) +
      ((((D.fixed W d).inst K h w).exec ((D.fixed W d).build K h w a).1 ws).2 : ℝ) =
    ((D.trace3 K a true (writeOps ws) w).2 : ℝ) := by
  have e := congrArg Prod.snd (D.exec_writes K w ws (D.start3 K a w).1)
  rw [← Nat.cast_add]
  exact congrArg (fun u => (((D.start3 K a w).2 + u : ℕ) : ℝ)) e

theorem paid_time (a : List ℤ) (ops : List WOp) (w : Coin W d h) :
    (((D.paid W d).build h w a).2 : ℝ) +
      ((((D.paid W d).inst h w).exec ((D.paid W d).build h w a).1 ops).2.2 : ℝ) =
    ((D.trace3 0 a false ops w).2 : ℝ) := by
  have e := congrArg Prod.snd (D.exec_paid w ops (D.start3 0 a w).1)
  rw [← Nat.cast_add]
  exact congrArg (fun u => (((D.start3 0 a w).2 + u : ℕ) : ℝ)) e

theorem auto_time (a : List ℤ) (ws : Writes) (w : Coin W d h) :
    (((D.auto W d).build h w a).2 : ℝ) +
      ((((D.auto W d).inst h w).exec ((D.auto W d).build h w a).1 ws).2 : ℝ) =
    ((D.trace3 0 a true (writeOps ws) w).2 : ℝ) := D.writes_time 0 a ws w

variable {D} {cP KP : ℝ} {U Q : ℕ → ℝ} {a : List ℤ}

theorem writes_bound {K : ℕ} {ws : Writes}
    (ht : Expected (D.trace K a true (writeOps ws)) (KP * (a.length : ℝ) ^ cP +
      ws.length * U a.length)) (hn : 1 ≤ a.length) (m : ℕ) :
    ex (fun w : Three (Bits m) => ((D.trace3 K a true (writeOps ws) w).2 : ℝ)) ≤
      (3 * |KP| + 1) * (a.length : ℝ) ^ max cP 0 + ws.length * overhead U a.length := by
  refine (cost_three ht m).trans ?_
  rw [writeOps, List.length_map]
  exact write_charge hn cP KP U

theorem auto_cost (ht : D.AutoCost cP KP U) (W d : ℕ) :
    (D.auto W d).RCostA (max cP 0) (3 * |KP| + 1) (overhead U) := by
  intro h a ws hn hs _ _ hv
  exact (le_of_eq (congrArg ex (funext fun w : Coin W d h => D.auto_time a ws w))).trans
    (writes_bound (ht a ws hn hs hv) (List.length_pos_iff.mpr hn) _)

theorem fixed_cost (ht : D.FixedCost cP KP U) (W d : ℕ) :
    (D.fixed W d).RCost (max cP 0) (3 * |KP| + 1) (overhead U) := by
  intro K h a ws hk hs _ _ hv
  exact (le_of_eq (congrArg ex (funext fun w : Coin W d h => D.writes_time K a ws w))).trans
    (writes_bound (ht K a ws hk hs hv) (hk.1.trans hk.2.1) _)

theorem paid_cost (ht : D.PaidCost cP KP U Q) (W d : ℕ) :
    (D.paid W d).RCostW (max cP 0) (3 * |KP| + 1) (overhead U) (overhead Q) := by
  intro h a ops hn hs _ _ hv
  refine (le_of_eq (congrArg ex (funext fun w : Coin W d h => D.paid_time a ops w))).trans
    ((cost_three (ht a ops hn hs hv) _).trans ?_)
  rw [length_eq_nums]
  exact paid_charge (List.length_pos_iff.mpr hn) cP KP U Q

end Tapes.Machine
end RangeLIS.Lower.Whole
