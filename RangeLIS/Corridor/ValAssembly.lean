module

public import RangeLIS.Corridor.ValFacts

/-!
# Deterministic range-LIS by corridors: the procedures of every height are right (assembly of the files `Val*.lean`)

Induction over the height. The parts are hypotheses here; `Corridor/Val.lean` puts their proofs in.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

/-- A node is right if its children are. -/
theorem opsNode_good (hB : BisectStmt) (hS : SweepStmt) (hC : NodeCertsStmt) (hR : ScreenStmt) (hA : AnswerStmt) {B : Type} {n : ℕ}
    {S : B → View → Prop} {O : Ops B} (h : OpsGood n S O) : OpsGood n (NodeIs n S) (opsNode n O) := by
  have hV : LvlGood n (NodeIs n S) (lvlNode O n) :=
    ⟨fun _ _ hb => hb.1, (hS B n S O h).1, (hS B n S O h).2, hC B n S O h.screen⟩
  have hP := hB _ n _ _ hV
  exact hA _ n _ _ _ hV hP (hR _ n _ _ hV hP)

theorem opsStmt_of (hL : LeafStmt) (hB : BisectStmt) (hS : SweepStmt) (hC : NodeCertsStmt) (hR : ScreenStmt) (hA : AnswerStmt) :
    OpsStmt := by
  intro n j
  induction j with
  | zero => exact hA _ n _ _ _ (hL n).1 (hB _ n _ _ (hL n).1) (hL n).2
  | succ j ih => exact opsNode_good hB hS hC hR hA ih

/-- **Every query of the corridor structure is exact.** -/
theorem corridor_exact_of (hO : OpsStmt) (hQ : AskStmt) (a : Arr) (ch : List (ℕ × Option ℤ)) (h : (ch.map Prod.fst).Nodup)
    (h' : ∀ c ∈ ch, c.1 < a.length) (l r : ℕ) :
    (corridor.ask (corridor.build a).val ch l r).val = rangeLis (opsApply a ch) l r :=
  hQ hO a ch h h' l r

end RangeLIS.Corridor.Alg
