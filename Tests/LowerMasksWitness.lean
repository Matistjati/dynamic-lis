module

public import RangeLIS.LowerWhole.MasksMain
public import Tests.LowerMasks
public meta import RangeLIS.LowerWhole.MasksMain
public meta import Tests.LowerMasks

/-!
# A randomised structure satisfying the paid-bit hypotheses

For the logical consistency test only, `paidBit` declares one step for a full recomputation.
Its answers on seed zero are always wrong.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

theorem two_good : (2 : ℝ) / 3 ≤ pr (fun x : Fin 3 => x ≠ 0) := by
  rw [pr_eq, Fintype.card_fin, show (univ.filter (fun x : Fin 3 => x ≠ 0)).card = 2 by decide]
  norm_num

theorem paidBit_exec (h : ℕ) (ω c : Fin 3) : ∀ (ops : List WOp) (s : List ℤ),
    ((paidBit.inst h ω).exec (c, s) ops).2.1 =
      (lengths s ops).map (fun x => (if c = 0 then x + 1 else x) % 2) ∧
    ((paidBit.inst h ω).exec (c, s) ops).2.2 = nAssign ops + nReport ops
  | [], _ => ⟨rfl, rfl⟩
  | WOp.assign p y :: ops, s => by
    obtain ⟨h1, h2⟩ := paidBit_exec h ω c ops (s.set p y)
    refine ⟨h1, ?_⟩
    change 1 + ((paidBit.inst h ω).exec (c, s.set p y) ops).2.2 = _
    rw [h2, nAssign, nReport]; omega
  | WOp.report :: ops, s => by
    obtain ⟨h1, h2⟩ := paidBit_exec h ω c ops s
    refine ⟨?_, ?_⟩
    · change (if c = 0 then fast s + 1 else fast s) % 2 ::
        ((paidBit.inst h ω).exec (c, s) ops).2.1 = _
      rw [h1, fast_eq]; rfl
    · change 1 + ((paidBit.inst h ω).exec (c, s) ops).2.2 = _
      rw [h2, nAssign, nReport]; omega

theorem paidBit_hyps : paidBit.RCorrectUpTo (· % 2) ∧
    paidBit.RCostW 1 1 (fun _ => 1) (fun _ => 1) := by
  constructor
  · intro h a ops _ _ _ _ _ j _
    refine two_good.trans (Counting.mono ?_)
    intro ω hω
    change (((paidBit.inst h ω).exec (ω, a) ops).2.1[j]?).map (· % 2) = _
    rw [(paidBit_exec h ω ω ops a).1]
    simp only [hω, ite_false, List.getElem?_map, Option.map_map, Function.comp_def, Nat.mod_mod]
  · intro h a ops _ _ _ _ _
    have e : (fun ω : paidBit.Coin h => ((paidBit.build h ω a).2 : ℝ) +
        (((paidBit.inst h ω).exec ((paidBit.inst h ω).build a).1 ops).2.2 : ℝ)) =
        fun _ => (a.length : ℝ) + ((nAssign ops + nReport ops : ℕ) : ℝ) := by
      funext ω
      exact congrArg (fun k : ℕ => (a.length : ℝ) + (k : ℝ)) (paidBit_exec h ω ω ops a).2
    rw [e, Counting.avg_const, Real.rpow_one]
    push_cast; linarith

example (kb : ℕ) :=
  masks_reduction kb paidBit paidBit_hyps.1 1 1 0 0 _ _ paidBit_hyps.2
    rate_one rate_one le_rfl le_rfl (by norm_num) (by norm_num)

end RangeLIS.Lower.Whole
