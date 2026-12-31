import RangeLIS.PaperText.KTermGood
import RangeLIS.BelowHalf.PieceBState

/-!
# The small piece of the text: when a version of an input is right

`NameAtT`: "a search tree over those terms that have been changed since the birth, by an event or by a change of this input, … together with a store for `ω_i` itself".  For each term with a row of the input either the tree has its live maxima, right for the weights
`ω_i(s) - ω_i(s∘)`, or it has nothing, and then neither these weights nor the scores of the term have changed since the birth.

**`termOfT_does`**: "If a term is not in the tree, its live maxima are started when we need them."
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece
open RangeLIS.Steps WaveLIS RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel
open RangeLIS.BelowHalf.Ord (PMat)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins Edit)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock

variable {σs σl : Type}

/-! ### One term -/

section Terms

variable {K : Piece.Inner σs σl} {q : Spot} {I : Ink} {W : Inputs} {t : Term} {κ₀ κ Q : ℕ} {Z₀ Z Z' : List Point} {Ms : List (List Point)} {B : Birth σs σl} {i : ℤ}
  {b b' : ℤ → ℤ} {N : TermVerT}

/-- The state of a term depends on the weights of its rows only. -/
theorem TermAtT.congr (h : Fixed K q I W t κ₀ κ Z₀ Ms B) (H : TermAtT K q I W t Q Z i b B N) (e : ∀ z, (W.on q t).ok i z → b' z = b z) : TermAtT K q I W t Q Z i b' B N := by
  unfold TermAtT at H ⊢
  rcases hB : B.1 with T | Ls <;> rcases N with C | Cs <;> rw [hB] at H <;> simp only at H ⊢
  · obtain ⟨V, H⟩ := H
    exact ⟨V, H.congr (h.rowsS hB Z) (fun z hz _ => e z hz) fun _ _ => rfl⟩
  · intro k L hL
    have H := H k L hL
    rcases hC : Cs.getD k none with _ | C <;> rw [hC] at H <;> simp only at H ⊢
    · exact H
    · obtain ⟨U, V, H⟩ := H
      exact ⟨U, V, H.1.congr (h.layer hB hL).2.one.fam.okM (fun z hz _ => e z hz) fun _ _ => rfl, H.2⟩

/-- And on the scores of the term only. -/
theorem TermAtT.still (h : Fixed K q I W t κ₀ κ Z₀ Ms B) (H : TermAtT K q I W t Q Z i b B N) (S : Still q t Ms Z Z') : TermAtT K q I W t Q Z' i b B N := by
  unfold TermAtT at H ⊢
  rcases hB : B.1 with T | Ls <;> rcases N with C | Cs <;> rw [hB] at H <;> simp only at H ⊢
  · obtain ⟨V, H⟩ := H
    exact ⟨V, H.rests (h.rowsS hB Z) rfl S.1⟩
  · intro k L hL
    have H := H k L hL
    obtain ⟨m, F⟩ := h.layer hB hL
    obtain ⟨C, lo, -, two⟩ := F.two
    rcases hC : Cs.getD k none with _ | C <;> rw [hC] at H <;> simp only at H ⊢
    · exact H
    · obtain ⟨U, V, H⟩ := H
      exact ⟨U, V, H.1.rests F.one.fam.okM rfl (S.2 L.ps m).1, H.2.rests two.fam.okM rfl (S.2 L.ps m).2⟩

end Terms

/-! ### A name -/

/-- What the entry `o` of the table must be for the term `e`. -/
def KnownT (K : Piece.Inner σs σl) (Q : Price) (A : Setup) (κ : ℕ) (s : Inst σs σl) (i : ℤ) (β : ℤ → ℤ) (Z : List Point) (e : Entry) (o : Option TermVerT) : Prop :=
  A.W.lo i ≤ e.term.h → match o with
    | some N => ∀ B, (s.birth.get e.id).val = some B → TermAtT K A.q A.I A.W e.term (Q.unit A.q.n κ) Z i (fun z => β z - β (A.from i e.term)) B N
    | none => (∀ z, A.from i e.term ≤ z → z ≤ e.term.h → β z - β (A.from i e.term) = A.W.F i z - A.W.F i (A.from i e.term)) ∧ Still A.q e.term (A.layers e) A.Z₀ Z

/-- **The version `v` of the input `i` is right** for the vector `β` and the points `Z`. -/
structure NameAtT (K : Piece.Inner σs σl) (Q : Price) (A : Setup) (κ : ℕ) (s : Inst σs σl) (i : ℤ) (β : ℤ → ℤ) (Z : List Point) (v : NameT) : Prop where
  i_eq : v.i = i
  lo_eq : v.lo = A.W.lo i
  vec : Vec.Is False (A.W.F i) (A.W.lo i) A.q.b v.b β
  tab : ∃ F, Table.Is s.birth.lo s.birth.hi v.t F ∧ ∀ e ∈ s.p.entries, KnownT K Q A κ s i β Z e (F e.id)

variable {K : Piece.Inner σs σl} {A : Setup} {κ : ℕ} {s : Inst σs σl} {i : ℤ} (H : Scene K A κ s i)

include H

theorem coldT (v : NameT) (hv : v.i = i) : (v.cold A.I).Reads κ (A.W.lo i) A.q.b (A.W.F i) := by
  have r := H.good.reads.wt i
  refine ⟨fun z h1 h2 => ?_, fun z h1 h2 => ?_, fun _ _ _ _ _ => Nat.zero_le _⟩ <;> simp only [NameT.cold, Cold.points, hv]
  · exact (r z H.i0 H.i1 h1 h2).1
  · exact (r z H.i0 H.i1 h1 h2).2.trans H.le

variable {Q P Pt : Price} (hT : TermGoodT Q P) (hA : TableGood Table.Is Pt) {β : ℤ → ℤ} {Z : List Point} {v : NameT} {g : Geo σs σl} {e : Entry}

include hT hA

/-- **The state of a term.** -/
theorem termOfT_does (hv : NameAtT K Q A κ s i β Z v) (hg : Shows K A κ s g Z) (he : e ∈ s.p.entries) :
    (termOfT K A.q A.I s g v e).cost ≤ termC P Pt A.q κ ∧ (e.term.h < A.W.lo i → (termOfT K A.q A.I s g v e).val = none) ∧
      (A.W.lo i ≤ e.term.h → ∃ B G N, (termOfT K A.q A.I s g v e).val = some ⟨B, G, N⟩ ∧ (s.birth.get e.id).val = some B ∧ (geoAt s g e.id).val = some G ∧
        TermAtT K A.q A.I A.W e.term (Q.unit A.q.n κ) Z i (fun z => β z - β (A.from i e.term)) B N) := by
  have L := H.lies he
  have sl := L.sites
  by_cases hl : A.W.lo i ≤ e.term.h
  · obtain ⟨B, b1, b2, b3, b4⟩ := H.born he
    obtain ⟨g1, G, g2, g3⟩ := hg e he
    obtain ⟨F, t1, t2⟩ := hv.tab
    obtain ⟨r1, r2⟩ := H.laid.range e he
    obtain ⟨⟨a1, a2⟩, -⟩ := (hA TermVerT (tabN A.q) s.birth.lo s.birth.hi H.table.1 H.table.2).2 v.t F t1 e.id r1 r2
    have f1 : A.W.lo i ≤ A.from i e.term := le_max_left _ _
    have f2 : A.from i e.term ≤ e.term.h := max_le hl sl
    have f3 : A.from i e.term ≤ A.q.b := by have := L.right; have := L.top; omega
    obtain ⟨w1, w2⟩ := H.good.reads.wt i _ H.i0 H.i1 f1 f3
    have hn : ¬ e.term.h < max v.lo e.term.l := by rw [hv.lo_eq]; exact not_lt.2 f2
    have ef : max v.lo e.term.l = A.from i e.term := by rw [hv.lo_eq]; rfl
    have k := t2 e he hl
    have hn' : ¬ e.term.h < A.from i e.term := not_lt.2 f2
    rcases hF : F e.id with _ | N <;> rw [hF] at k a1
    · obtain ⟨m1, N, m2, m3⟩ := (hT σs σl K A.q A.I A.W e.term κ κ A.Z₀ (A.layers e) B H.good.spot.cols.1 (H.takes he) (H.layers_length he) b3 b4 i H.i0 H.i1 hl).1
        (A.W.F i (A.from i e.term))
      have c1 : (termOfT K A.q A.I s g v e).val = some ⟨B, G, N⟩ := by
        simp only [termOfT, val_bind, ef, ite_eq_right hn', b1, g2, a1, hv.i_eq, w1, m2, val_pure, Option.map_some]
      have c2 : (termOfT K A.q A.I s g v e).cost ≤ termC P Pt A.q κ := by
        have := H.le
        simp only [termOfT, cost_bind, cost_tick, ef, ite_eq_right hn', b1, g2, a1, hv.i_eq, w1, cost_pure, termC]
        omega
      exact ⟨c2, fun h => absurd h (not_lt.2 hl), fun _ => ⟨B, G, N, c1, b1, g2,
        (m3.still b4 k.2).congr b4 fun z hz => k.1 z (H.ok_iff.1 hz).1 (H.ok_iff.1 hz).2⟩⟩
    · have c1 : (termOfT K A.q A.I s g v e).val = some ⟨B, G, N⟩ := by
        simp only [termOfT, val_bind, ite_eq_right hn, b1, g2, a1, val_pure]
      have c2 : (termOfT K A.q A.I s g v e).cost ≤ termC P Pt A.q κ := by
        simp only [termOfT, cost_bind, cost_tick, ite_eq_right hn, b1, g2, a1, cost_pure, termC]
        omega
      exact ⟨c2, fun h => absurd h (not_lt.2 hl), fun _ => ⟨B, G, N, c1, b1, g2, k B b1⟩⟩
  · have hn : e.term.h < max v.lo e.term.l := by rw [hv.lo_eq]; exact lt_max_of_lt_left (not_le.1 hl)
    refine ⟨?_, fun _ => ?_, fun h => absurd h hl⟩
    · simp only [termOfT, cost_bind, cost_tick, ite_eq_left hn, cost_pure, termC]; omega
    · simp only [termOfT, val_bind, ite_eq_left hn, val_pure]

end RangeLIS.PaperText.Below
