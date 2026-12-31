import RangeLIS.Short.QueryPay

/-!
# lem:query: the bill of all commands

**Paper:** `lem:query`, "Selectors on level 0".

**`bill`**: the new records are paid by the weights of the new terms (`gprice`), one look at all terms is paid at each save, and a rebuild of all records by the `ℓ_*` events before it (the potential `M · cnt`).
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query

open Steps
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

variable {E : Env} {b ω K ℓ N M : ℕ} {A : GMaker} {W : Truth} {r : Life} {k : ℕ}

/-- The price of a save, for each pivot. -/
def saveC (n ω : ℕ) : ℕ := recC n ω + 4 * ω + 3

theorem act_event (q : St A.State) (s s' : A.State) (D : ℕ) (v : PaperText.Below.Ev) : ((theAsker A).act q s s' D (.event v)).cost = 1 ∧ ((theAsker A).act q s s' D (.event v)).val.cnt = q.cnt + 1 := ⟨rfl, rfl⟩

theorem act_finish (q : St A.State) (s s' : A.State) (D : ℕ) :
    ((theAsker A).act q s s' D .finish).cost = 1 + ((A.view s').all.cost + ((scanT q.n q.ℓ q.count false (A.view s) (A.view s') (A.view s').all.val q.tab).cost + 0)) ∧ ((theAsker A).act q s s' D .finish).val.cnt = q.cnt := ⟨rfl, rfl⟩

theorem act_renew (q : St A.State) (s s' : A.State) (D : ℕ) :
    (q.ℓ ≤ q.cnt → ((theAsker A).act q s s' D .renew).cost = 1 + ((A.view s').all.cost + ((scanT q.n q.ℓ 0 true (A.view s) (A.view s') (A.view s').all.val .nil).cost + 0)) ∧ ((theAsker A).act q s s' D .renew).val.cnt = 0) ∧
    (¬ q.ℓ ≤ q.cnt → ((theAsker A).act q s s' D .renew).cost = 1 + ((A.view s').all.cost + ((scanT q.n q.ℓ q.count false (A.view s) (A.view s') (A.view s').all.val q.tab).cost + 0)) ∧ ((theAsker A).act q s s' D .renew).val.cnt = q.cnt) := by
  constructor <;> intro h
  · constructor <;> (simp only [theAsker, val_bind, cost_bind, cost_tick, if_pos h]; rfl)
  · constructor <;> (simp only [theAsker, val_bind, cost_bind, cost_tick, if_neg h]; rfl)

section
variable (H : Sight E b ω K ℓ A W r)
include H

theorem Sight.reads (hk : k ≤ r.cs.length) (j : ℕ) : ((A.view (r.gplay A k)).term j).cost ≤ ω := by
  obtain ⟨κ, cφ, cρ, V⟩ := H.view hk
  exact (V.term j).1

/-- A save without a rebuild. -/
theorem save_cost {c : ℕ × Cmd} (hc : r.cs[k]? = some c) (N1 : 1 ≤ N) (hN : ((names (A.view (r.gplay A (k + 1)))).map (sizeIn (A.view (r.gplay A (k + 1))))).sum ≤ N) (born : ℕ) (T : Dic Rec) :
    1 + ((A.view (r.gplay A (k + 1))).all.cost + ((scanT W.n ℓ born false (A.view (r.gplay A k)) (A.view (r.gplay A (k + 1))) (A.view (r.gplay A (k + 1))).all.val T).cost + 0)) ≤ saveC W.n ω * (N + r.gprice A k) := by
  have hk : k + 1 ≤ r.cs.length := (List.getElem?_eq_some_iff.1 hc).1
  have s := H.scan_new hc hN born T
  have a := (H.base hk hN).2.1
  have e : saveC W.n ω * (N + r.gprice A k) = recC W.n ω * r.gprice A k + recC W.n ω * N + (4 * ω + 3) * r.gprice A k + (4 * (ω * N) + 3 * N) := by unfold saveC; ring
  have o : ω ≤ ω * N := Nat.le_mul_of_pos_right _ N1
  have e1 : ω * (1 + N) = ω + ω * N := by ring
  have e2 : (2 * ω + 1) * N = 2 * (ω * N) + N := by ring
  rw [e]; omega

/-- A rebuild, or the birth. -/
theorem all_cost (hk : k ≤ r.cs.length) (N1 : 1 ≤ N) (hN : ((names (A.view (r.gplay A k))).map (sizeIn (A.view (r.gplay A k)))).sum ≤ N) {V : GView} (hV : ∀ j, (V.term j).cost ≤ ω) (born : ℕ) (T : Dic Rec) :
    1 + ((A.view (r.gplay A k)).all.cost + ((scanT W.n ℓ born true V (A.view (r.gplay A k)) (A.view (r.gplay A k)).all.val T).cost + 0)) ≤ saveC W.n ω * (N + paid A r k / ℓ) := by
  have s := H.scan_all hk hN hV born T
  have a := (H.base hk hN).2.1
  have e : saveC W.n ω * (N + paid A r k / ℓ) = recC W.n ω * (N + paid A r k / ℓ) + (4 * ω + 3) * (paid A r k / ℓ) + (4 * (ω * N) + 3 * N) := by unfold saveC; ring
  have o : ω ≤ ω * N := Nat.le_mul_of_pos_right _ N1
  have e1 : ω * (1 + N) = ω + ω * N := by ring
  have e2 : (2 * ω + 1) * N = 2 * (ω * N) + N := by ring
  rw [e]; omega

/-- **The bill.** -/
theorem bill (hr : (rootT W.n r.G.N.S).val = ℓ) (N1 : 1 ≤ N) (hN : ∀ k ≤ r.cs.length, ((names (A.view (r.gplay A k))).map (sizeIn (A.view (r.gplay A k)))).sum ≤ N)
    (hM : ∀ k ≤ r.cs.length, saveC W.n ω * (paid A r k / ℓ) ≤ M * ℓ) : ∀ {k : ℕ}, k ≤ r.cs.length →
    ∑ i ∈ Finset.range k, r.qprice (theAsker A) i + M * (r.qplay (theAsker A) k).cnt ≤ (M + 1) * r.events k + saveC W.n ω * N * (r.finishes k + r.renews k) + saveC W.n ω * ∑ i ∈ Finset.range k, r.gprice A i := by
  intro k   -- `induction`, not a recursion of the theorem: with that the kernel con-leche needs more than 30 GB
  induction k with
  | zero =>
    intro _
    have : (r.qplay (theAsker A) 0).cnt = 0 := rfl
    rw [this]; simp
  | succ k ih0 =>
    intro hk
    have ih := ih0 (by omega)
    obtain ⟨⟨D, c⟩, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨i1, i2, -⟩ := inv_ok H hr (k := k) (by omega)
    have e : r.qplay (theAsker A) (k + 1) = ((theAsker A).act (r.qplay (theAsker A) k) (r.gplay A k) (r.gplay A (k + 1)) D c).val := by rw [Life.qplay, hc]
    have e' : r.qprice (theAsker A) k = ((theAsker A).act (r.qplay (theAsker A) k) (r.gplay A k) (r.gplay A (k + 1)) D c).cost := by rw [Life.qprice, hc]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, e, e', Life.events_succ hc, cross_renews_succ hc, cross_finishes_succ hc]
    generalize r.qplay (theAsker A) k = q at ih i1 i2 ⊢
    obtain ⟨X, hX⟩ : ∃ X, X = saveC W.n ω := ⟨_, rfl⟩
    cases c with
    | event v =>
      obtain ⟨a1, a2⟩ := act_event q (r.gplay A k) (r.gplay A (k + 1)) D v
      rw [a1, a2]
      simp only [Cmd.event?, Cmd.isFinish, Cmd.isRenew, Option.isSome_some, Bool.false_eq_true, if_true, if_false, Nat.add_zero]
      rw [← hX] at ih ⊢
      nlinarith [Nat.zero_le (X * r.gprice A k)]
    | finish =>
      obtain ⟨a1, a2⟩ := act_finish q (r.gplay A k) (r.gplay A (k + 1)) D
      rw [i1, i2] at a1
      have s := save_cost H hc N1 (hN _ hk) q.count q.tab
      rw [a1, a2]
      simp only [Cmd.event?, Cmd.isFinish, Cmd.isRenew, Option.isSome_none, Bool.false_eq_true, if_true, if_false, Nat.add_zero]
      rw [← hX] at ih s ⊢
      nlinarith
    | renew =>
      by_cases f : q.ℓ ≤ q.cnt
      · obtain ⟨a1, a2⟩ := (act_renew q (r.gplay A k) (r.gplay A (k + 1)) D).1 f
        rw [i1, i2] at a1
        rw [i2] at f
        have s := all_cost H hk N1 (hN _ hk) (V := A.view (r.gplay A k)) (H.reads (by omega)) 0 .nil
        have m := (hM _ hk).trans (Nat.mul_le_mul_left M f)
        rw [a1, a2]
        simp only [Cmd.event?, Cmd.isFinish, Cmd.isRenew, Option.isSome_none, Bool.false_eq_true, if_true, if_false, Nat.add_zero]
        rw [← hX] at ih s m ⊢
        nlinarith [Nat.zero_le (X * r.gprice A k)]
      · obtain ⟨a1, a2⟩ := (act_renew q (r.gplay A k) (r.gplay A (k + 1)) D).2 f
        rw [i1, i2] at a1
        have s := save_cost H hc N1 (hN _ hk) q.count q.tab
        rw [a1, a2]
        simp only [Cmd.event?, Cmd.isFinish, Cmd.isRenew, Option.isSome_none, Bool.false_eq_true, if_true, if_false, Nat.add_zero]
        rw [← hX] at ih s ⊢
        nlinarith
end

end RangeLIS.Short.Query
