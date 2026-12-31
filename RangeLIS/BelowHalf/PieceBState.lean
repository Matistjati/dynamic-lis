module

public import RangeLIS.BelowHalf.PieceBPart
public import RangeLIS.BelowHalf.StoreArr

/-!
# Part 7, the names: when a version of a name is right

`NameAt`: the vector stands for `β`; for each term with a site of the name, either the table has its state, right for the weights `β z - β f` (`f` the first site there), or it
has nothing, and then neither these weights nor the scores of the term have changed since the installation.

* `TermAt.congr`, `TermAt.still`: the state of a term serves for equal weights, and for points with equal scores.
* **`termOf_does`**: `termOf` finds or makes the state.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open Ord (PMat)
open Meet (Shape Mat Rising Top Wins Edit)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock

variable {σs σl : Type}

/-! ### One term -/

section Terms

variable {K : Inner σs σl} {q : Spot} {I : Ink} {W : Inputs} {t : Term} {κ₀ κ Q : ℕ} {Z₀ Z Z' : List Point} {Ms : List (List Point)} {B : Birth σs σl} {i : ℤ}
  {b b' : ℤ → ℤ} {N : TermName}

theorem Fixed.rowsS {T : Tree} (h : Fixed K q I W t κ₀ κ Z₀ Ms B) (e : B.1 = .short T) (Z : List Point) : Rows (ctxS K q I t B.2 T) (q.matS Z t) (max t.v) := by
  unfold Fixed at h; rw [e] at h; exact h.2.fam.okM

theorem Fixed.layer {Ls : Array (Option LayerSt)} (h : Fixed K q I W t κ₀ κ Z₀ Ms B) (e : B.1 = .high Ls) {k : ℕ} {L : LayerSt} (hL : Ls.getD k none = some L) :
    L.ps.toList ∈ Ms ∧ LayerFixed K q I W t B.2 κ₀ κ Z₀ k L := by
  unfold Fixed at h; rw [e] at h
  have := h.2 k; rw [hL] at this
  refine ⟨?_, this.2⟩
  rw [this.1]
  have pos : 0 < (Ms.getD k []).length := by rw [← this.1]; simpa using this.2.size.1
  by_cases hk : k < Ms.length
  · rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  · rw [List.getD_eq_default _ _ (not_lt.1 hk)] at pos; simp at pos

/-- The state of a term depends on the weights of its sites only. -/
theorem TermAt.congr (h : Fixed K q I W t κ₀ κ Z₀ Ms B) (H : TermAt K q I W t Q Z i b B N) (e : ∀ z, (W.on q t).ok i z → b' z = b z) : TermAt K q I W t Q Z i b' B N := by
  unfold TermAt at H ⊢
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
theorem TermAt.still (h : Fixed K q I W t κ₀ κ Z₀ Ms B) (H : TermAt K q I W t Q Z i b B N) (S : Still q t Ms Z Z') : TermAt K q I W t Q Z' i b B N := by
  unfold TermAt at H ⊢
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

theorem Still.trans {Z'' : List Point} (h : Still q t Ms Z Z') (h' : Still q t Ms Z' Z'') : Still q t Ms Z Z'' :=
  ⟨fun z x o => (h'.1 z x o).trans (h.1 z x o), fun ps hp => ⟨fun z x o => ((h'.2 ps hp).1 z x o).trans ((h.2 ps hp).1 z x o),
    fun z x o => ((h'.2 ps hp).2 z x o).trans ((h.2 ps hp).2 z x o)⟩⟩

theorem Still.refl : Still q t Ms Z Z := ⟨fun _ _ _ => rfl, fun _ _ => ⟨fun _ _ _ => rfl, fun _ _ => fun _ => rfl⟩⟩

end Terms

/-! ### A name -/

/-- The first site of the name `i` in the term. -/
def Setup.from (A : Setup) (i : ℤ) (t : Term) : ℤ := max (A.W.lo i) t.l

/-- What the entry `o` of the table must be for the term `e`. -/
def Known (K : Inner σs σl) (Q : Price) (A : Setup) (κ : ℕ) (s : Inst σs σl) (i : ℤ) (β : ℤ → ℤ) (Z : List Point) (e : Entry) (o : Option TermName) : Prop :=
  A.W.lo i ≤ e.term.h → match o with
    | some N => ∀ B, (s.birth.get e.id).val = some B → TermAt K A.q A.I A.W e.term (Q.unit A.q.n κ) Z i (fun z => β z - β (A.from i e.term)) B N
    | none => (∀ z, A.from i e.term ≤ z → z ≤ e.term.h → β z - β (A.from i e.term) = A.W.F i z - A.W.F i (A.from i e.term)) ∧ Still A.q e.term (A.layers e) A.Z₀ Z

/-- **The version `v` of the name `i` is right** for the vector `β` and the points `Z`. -/
structure NameAt (K : Inner σs σl) (Q : Price) (A : Setup) (κ : ℕ) (s : Inst σs σl) (i : ℤ) (β : ℤ → ℤ) (Z : List Point) (v : Name) : Prop where
  i_eq : v.i = i
  lo_eq : v.lo = A.W.lo i
  vec : Vec.Is False (A.W.F i) (A.W.lo i) A.q.b v.b β
  tab : ∃ F, Table.Is s.birth.lo s.birth.hi v.t F ∧ ∀ e ∈ s.p.entries, Known K Q A κ s i β Z e (F e.id)

namespace Scene

variable {K : Inner σs σl} {A : Setup} {κ : ℕ} {s : Inst σs σl} {i : ℤ} (H : Scene K A κ s i)
include H

theorem born {e : Entry} (he : e ∈ s.p.entries) : ∃ B, (s.birth.get e.id).val = some B ∧ (s.birth.get e.id).cost ≤ κ ∧
    (e.term.kind = .high ↔ ∃ Ls, B.1 = .high Ls) ∧ Fixed K A.q A.I A.W e.term κ κ A.Z₀ (A.layers e) B := by
  obtain ⟨h1, B, h2, h3⟩ := H.laid.births e he
  exact ⟨B, h2, h1, h3⟩

/-- A site of the name in the term. -/
theorem ok_iff {t : Term} {z : ℤ} : (A.W.on A.q t).ok i z ↔ A.from i t ≤ z ∧ z ≤ t.h := by
  have e : (A.W.on A.q t).ok i z ↔ (A.q.n0 ≤ i ∧ i ≤ A.q.n1) ∧ (t.l ≤ z ∧ z ≤ t.h) ∧ A.W.lo i ≤ z := Iff.rfl
  have := H.i0; have := H.i1
  rw [e, Setup.from]; omega

theorem cold (v : Name) (hv : v.i = i) : (v.cold A.I).Reads κ (A.W.lo i) A.q.b (A.W.F i) := by
  have r := H.good.reads.wt i
  refine ⟨fun z h1 h2 => ?_, fun z h1 h2 => ?_, fun _ _ _ _ _ => Nat.zero_le _⟩ <;> simp only [Name.cold, Cold.points, hv]
  · exact (r z H.i0 H.i1 h1 h2).1
  · exact (r z H.i0 H.i1 h1 h2).2.trans H.le

variable {Q P Pt : Price} (hT : TermGood Q P) (hA : TableGood Table.Is Pt) {β : ℤ → ℤ} {Z : List Point} {v : Name} {g : Geo σs σl} {e : Entry}
include hT hA

/-- The steps of `termOf`. -/
def _root_.RangeLIS.BelowHalf.Piece.termC (P Pt : Price) (q : Spot) (κ : ℕ) : ℕ := 3 * κ + Pt.unit (tabN q) 0 + q.unit P κ + 1

/-- **The state of a term.** -/
theorem termOf_does (hv : NameAt K Q A κ s i β Z v) (hg : Shows K A κ s g Z) (he : e ∈ s.p.entries) :
    (termOf K A.q A.I s g v e).cost ≤ termC P Pt A.q κ ∧ (e.term.h < A.W.lo i → (termOf K A.q A.I s g v e).val = none) ∧
      (A.W.lo i ≤ e.term.h → ∃ B G N, (termOf K A.q A.I s g v e).val = some ⟨B, G, N⟩ ∧ (s.birth.get e.id).val = some B ∧ (geoAt s g e.id).val = some G ∧
        TermAt K A.q A.I A.W e.term (Q.unit A.q.n κ) Z i (fun z => β z - β (A.from i e.term)) B N) := by
  have L := H.lies he
  have sl := L.sites
  by_cases hl : A.W.lo i ≤ e.term.h
  · obtain ⟨B, b1, b2, b3, b4⟩ := H.born he
    obtain ⟨g1, G, g2, g3⟩ := hg e he
    obtain ⟨F, t1, t2⟩ := hv.tab
    obtain ⟨r1, r2⟩ := H.laid.range e he
    obtain ⟨⟨a1, a2⟩, -⟩ := (hA TermName (tabN A.q) s.birth.lo s.birth.hi H.table.1 H.table.2).2 v.t F t1 e.id r1 r2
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
      have c1 : (termOf K A.q A.I s g v e).val = some ⟨B, G, N⟩ := by
        simp only [termOf, val_bind, ef, ite_eq_right hn', b1, g2, a1, hv.i_eq, w1, m2, val_pure, Option.map_some]
      have c2 : (termOf K A.q A.I s g v e).cost ≤ termC P Pt A.q κ := by
        have := H.le
        simp only [termOf, cost_bind, cost_tick, ef, ite_eq_right hn', b1, g2, a1, hv.i_eq, w1, cost_pure, termC]
        omega
      exact ⟨c2, fun h => absurd h (not_lt.2 hl), fun _ => ⟨B, G, N, c1, b1, g2,
        (m3.still b4 k.2).congr b4 fun z hz => k.1 z (H.ok_iff.1 hz).1 (H.ok_iff.1 hz).2⟩⟩
    · have c1 : (termOf K A.q A.I s g v e).val = some ⟨B, G, N⟩ := by
        simp only [termOf, val_bind, ite_eq_right hn, b1, g2, a1, val_pure]
      have c2 : (termOf K A.q A.I s g v e).cost ≤ termC P Pt A.q κ := by
        simp only [termOf, cost_bind, cost_tick, ite_eq_right hn, b1, g2, a1, cost_pure, termC]
        omega
      exact ⟨c2, fun h => absurd h (not_lt.2 hl), fun _ => ⟨B, G, N, c1, b1, g2, k B b1⟩⟩
  · have hn : e.term.h < max v.lo e.term.l := by rw [hv.lo_eq]; exact lt_max_of_lt_left (not_le.1 hl)
    refine ⟨?_, fun _ => ?_, fun h => absurd h hl⟩
    · simp only [termOf, cost_bind, cost_tick, ite_eq_left hn, cost_pure, termC]; omega
    · simp only [termOf, val_bind, ite_eq_left hn, val_pure]

end Scene

end RangeLIS.BelowHalf.Piece
