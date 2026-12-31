import RangeLIS.PaperText.KRepair
import RangeLIS.BelowHalf.PieceBApply

/-!
# The small piece of the text: a ticket is applied to one input

**`apply_doesT`**: the new version is right, and the returned interval is the one on which `g_i` changes: `J = ⋃ (J_η ∩ E_η)` (`gain_ties`, `lem:union`), an interval (`gain_hull`).
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece
open RangeLIS.Steps WaveLIS RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins Edit)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock

variable {σs σl : Type}

section Apply

variable {K : Piece.Inner σs σl} {A : Setup} {κ : ℕ} {s : Inst σs σl} {i : ℤ} {Q P Pt Pv : Price} {β : ℤ → ℤ} {Z Z' : List Point} {v : NameT} {t : Ticket σs σl} {up : Bool}

/-- **A ticket for one input.** -/
theorem apply_doesT (T : ToolsT Q P Pt Pv) (H : Scene K A κ s i) (hv : NameAtT K Q A κ s i β Z v) (D : Brings K A κ s t up Z Z') (hc : Covered A.q A.Z₀ Z)
    (hc' : Covered A.q A.Z₀ Z') : let r := ticketT K A.q A.I s t v
    r.cost ≤ applyC P Pt Pv A.q κ ∧ NameAtT K Q A κ s i β Z' r.val.1 ∧ A.q.Moves (A.W.lo i) up Z Z' β β r.val.2 := by
  intro r
  have hq := H.good.spot.cols.1
  obtain ⟨hZ, hZ'⟩ := D.holds
  obtain ⟨y, hy⟩ := D.turns
  have hed := turn_edit (q := A.q) (l := A.W.lo i) hy hZ.sorted hZ'.sorted
  obtain ⟨G, hG⟩ := whole_exists H.low.2 β (A.q.H Z)
  obtain ⟨G', hG'⟩ := whole_exists H.low.2 β (A.q.H Z')
  obtain ⟨a1, a2, a3, a4, a5⟩ := repairedT T H hv D hc hc'
  generalize hR : repairAllT K A.q A.I s t v t.ts v.t = R at a1 a2 a3 a4 a5
  have now : NowT K Q A κ s i t.g Z β v := ⟨hZ, D.old, hv, hc⟩
  have now' : NowT K Q A κ s i t.g' Z' β ⟨v.i, v.lo, v.b, R.val.1⟩ := ⟨hZ', D.new, a3, hc'⟩
  have ins : ∀ p ∈ R.val.2, Inside A s i p := fun p hp => ⟨(a4 p hp).1, (a4 p hp).2.1, (a4 p hp).2.2.1⟩
  have len : unionC P Pt Pv A.q κ * R.val.2.length ≤ unionC P Pt Pv A.q κ * nearC A.q.n := Nat.mul_le_mul_left _ a2
  cases up with
  | true =>
    have rise : Rise A s i β Z Z' R.val.2 := by
      refine ⟨hed, ins, fun p hp V V' h h' x hx => ?_, fun e he hl hn V V' h h' x hx => still_top hq (H.lies he) (a5 e he hl hn) h h' hx⟩
      rw [(a4 p hp).2.2.2 V V' h h' x hx]
      simp only [bent, sign, if_true]
      split_ifs with c <;> simp [c]
    obtain ⟨u1, u2⟩ := uniteT_does T H now hG R.val.2 ins
    obtain ⟨m1, m2⟩ := gain_hull H rise hG hG' hq hZ'.sorted u2
    have ev : r.val = (⟨v.i, v.lo, v.b, R.val.1⟩, (uniteT K A.q A.I s t.g v R.val.2).val) := by
      simp only [r, ticketT, D.dir, val_bind, val_pure, hR, if_true]
    have ec : r.cost = R.cost + (uniteT K A.q A.I s t.g v R.val.2).cost := by
      simp only [r, ticketT, D.dir, cost_bind, cost_pure, hR, if_true, Nat.add_zero]
    rw [ev, ec]
    refine ⟨?_, a3, moves_low hG hG' m1 m2⟩
    unfold applyC; omega
  | false =>
    have rise : Rise A s i β Z' Z R.val.2 := by
      refine ⟨hed, ins, fun p hp V V' h h' x hx => ?_, fun e he hl hn V V' h h' x hx => (still_top hq (H.lies he) (a5 e he hl hn) h' h hx).symm⟩
      rw [(a4 p hp).2.2.2 V' V h' h x hx]
      simp only [bent, sign, Bool.false_eq_true, if_false]
      split_ifs with c <;> simp [c]
    obtain ⟨u1, u2⟩ := uniteT_does T H now' hG' R.val.2 ins
    obtain ⟨m1, m2⟩ := gain_hull H rise hG' hG hq hZ.sorted u2
    have ev : r.val = (⟨v.i, v.lo, v.b, R.val.1⟩, (uniteT K A.q A.I s t.g' ⟨v.i, v.lo, v.b, R.val.1⟩ R.val.2).val) := by
      simp only [r, ticketT, D.dir, val_bind, val_pure, hR, Bool.false_eq_true, if_false]
    have ec : r.cost = R.cost + (uniteT K A.q A.I s t.g' ⟨v.i, v.lo, v.b, R.val.1⟩ R.val.2).cost := by
      simp only [r, ticketT, D.dir, cost_bind, cost_pure, hR, Bool.false_eq_true, if_false, Nat.add_zero]
    rw [ev, ec]
    refine ⟨?_, a3, moves_low hG hG' m1 m2⟩
    unfold applyC; omega

end Apply

end RangeLIS.PaperText.Below
