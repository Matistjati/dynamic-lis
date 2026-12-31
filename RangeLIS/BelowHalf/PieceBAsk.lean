module

public import RangeLIS.BelowHalf.PieceBState

/-!
# Part 7, the names: reading an output

* `Tools`: the contracts that are used: a term (`TermGood`, a hypothesis), tables, vectors. `Now`: a version of a name, with a version of the geometry for the same points.
* `askOne_some`, `askOne_none`: what one term answers. `askOne_sums`: its answer is right for the pairs of the term.
* **`ask_does`**: the maximum of the whole, with the first and the last best site.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open Meet (Shape Mat Rising Top Wins Edit)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock

variable {σs σl : Type}

/-- The parts: a term, a table, a vector. -/
structure Tools (Q P Pt Pv : Price) : Prop where
  term : TermGood Q P
  table : TableGood Table.Is Pt
  vec : VecGood Vec.Is Pv

/-- A version of the name `i` for `β` and `Z`, with a geometry of `Z`. -/
structure Now (K : Inner σs σl) (Q : Price) (A : Setup) (κ : ℕ) (s : Inst σs σl) (i : ℤ) (g : Geo σs σl) (Z : List Point) (β : ℤ → ℤ) (v : Name) : Prop where
  holds : A.q.Holds Z
  shows_ : Shows K A κ s g Z
  name : NameAt K Q A κ s i β Z v
  sure : Covered A.q A.Z₀ Z

/-- The steps of `askOne`, and of `ask`. -/
def oneC (P Pt Pv : Price) (q : Spot) (κ : ℕ) : ℕ := termC P Pt q κ + q.unit P κ + Pv.unit q.n κ + 1

def askC (P Pt Pv : Price) (q : Spot) (κ : ℕ) : ℕ := (oneC P Pt Pv q κ + 5) * nearC q.n + 2

section Ask

variable {K : Inner σs σl} {A : Setup} {κ : ℕ} {s : Inst σs σl} {i : ℤ} {Q P Pt Pv : Price} {β V G : ℤ → ℤ} {Z : List Point} {v : Name} {g : Geo σs σl} {e : Entry} {j : ℤ}
  (T : Tools Q P Pt Pv) (H : Scene K A κ s i) (N : Now K Q A κ s i g Z β v)
include T H N

omit T in
theorem Now.vec_get (hB : VecGood Vec.Is Pv) {z : ℤ} (h1 : A.W.lo i ≤ z) (h2 : z ≤ A.q.b) :
    (v.b.get (v.cold A.I) z).val = β z ∧ (v.b.get (v.cold A.I) z).cost ≤ Pv.unit A.q.n κ := by
  have g := H.good.spot.heights
  have r := H.low
  exact ((hB A.q.n κ (A.W.lo i) A.q.b (v.cold A.I) (A.W.F i) r.2 (by omega) (H.cold v N.name.i_eq)).2 False v.b β (fun h => h.elim) N.name.vec).1 z h1 h2

omit T in
/-- The test of `askOne`. -/
theorem Now.test (he : e ∈ s.p.entries) : (max v.lo e.term.l ≤ min e.term.h j ∧ e.term.v ≤ j ∧ j ≤ e.term.w) ↔ A.W.lo i ≤ e.term.h ∧ (e.term.shape (A.W.lo i)).Col j := by
  have := (H.lies he).sites
  rw [N.name.lo_eq, term_col]; omega

/-- **The answer of a term** that has the terminal. -/
theorem askOne_some (he : e ∈ s.p.entries) (hl : A.W.lo i ≤ e.term.h) (hV : Top (A.q.rows (A.W.lo i) e.term) β (A.q.H Z) V) (hx : (e.term.shape (A.W.lo i)).Col j) :
    (askOne K A.q A.I s g v j e).cost ≤ oneC P Pt Pv A.q κ ∧ ∃ l r, (askOne K A.q A.I s g v j e).val = some (V j, l, r) ∧
      IsLeast {z | Wins (A.q.rows (A.W.lo i) e.term) β (A.q.H Z) V z j} l ∧ IsGreatest {z | Wins (A.q.rows (A.W.lo i) e.term) β (A.q.H Z) V z j} r := by
  have L := H.lies he
  have ht := (N.test H (j := j) he).2 ⟨hl, hx⟩
  obtain ⟨t1, -, t2⟩ := H.termOf_does T.term T.table N.name N.shows_ he
  obtain ⟨B, G, M, t3, t4, t5, t6⟩ := t2 hl
  obtain ⟨B', b1, b2, b3, b4⟩ := H.born he
  obtain rfl : B = B' := Option.some.inj (t4.symm.trans b1)
  obtain ⟨-, G', g2, g3⟩ := N.shows_ e he
  obtain rfl : G = G' := Option.some.inj (t5.symm.trans g2)
  obtain ⟨m1, l, r, m2, m3, m4⟩ := ((T.term σs σl K A.q A.I A.W e.term κ κ A.Z₀ (A.layers e) B H.good.spot.cols.1 (H.takes he) (H.layers_length he) b3 b4 i H.i0 H.i1 hl).2
    Z _ M G N.holds.sorted t6 (g3 B b1)).1 _ j (H.sured N.sure he) (term_top L hV (β (A.from i e.term))) hx
  have ef : max v.lo e.term.l = A.from i e.term := by rw [N.name.lo_eq]; rfl
  have f1 : A.W.lo i ≤ A.from i e.term := le_max_left _ _
  have f2 : A.from i e.term ≤ e.term.h := max_le hl L.sites
  obtain ⟨w1, w2⟩ := N.vec_get H T.vec f1 (by have := L.right; have := L.top; omega : A.from i e.term ≤ A.q.b)
  rw [ef] at ht
  simp only [term_wins L hx] at m3 m4
  constructor
  · simp only [askOne, cost_bind, cost_tick, ef, ite_eq_left ht, t3, cost_pure, oneC]; omega
  · refine ⟨l, r, ?_, m3, m4⟩
    simp only [askOne, val_bind, ef, ite_eq_left ht, t3, m2, w1, val_pure, Option.map_some, sub_add_cancel]

omit T in
theorem askOne_none (he : e ∈ s.p.entries) (h : ¬ (A.W.lo i ≤ e.term.h ∧ (e.term.shape (A.W.lo i)).Col j)) :
    (askOne K A.q A.I s g v j e).cost = 1 ∧ (askOne K A.q A.I s g v j e).val = none := by
  have ht := mt (N.test H (j := j) he).1 h
  constructor
  · simp only [askOne, cost_bind, cost_tick, ite_eq_right ht, cost_pure]
  · simp only [askOne, val_bind, ite_eq_right ht, val_pure]

/-- The answer is right for the pairs of the term. -/
theorem askOne_sums (he : e ∈ s.p.entries) : (askOne K A.q A.I s g v j e).cost ≤ oneC P Pt Pv A.q κ ∧
    Sums (fun w z => (e.term.shape (A.W.lo i)).Feas z j ∧ w = β z + A.q.H Z z j) (askOne K A.q A.I s g v j e).val := by
  have L := H.lies he
  by_cases h : A.W.lo i ≤ e.term.h ∧ (e.term.shape (A.W.lo i)).Col j
  · obtain ⟨V, hV⟩ := rows_exists L h.1 β (A.q.H Z)
    obtain ⟨c, l, r, e1, e2, e3⟩ := askOne_some T H N he h.1 hV h.2
    refine ⟨c, ?_⟩
    have key : {z | (e.term.shape (A.W.lo i)).Feas z j ∧ V j = β z + A.q.H Z z j} = {z | Wins (A.q.rows (A.W.lo i) e.term) β (A.q.H Z) V z j} := by
      ext z
      have := term_col.1 h.2
      exact ⟨fun ⟨a, b⟩ => ⟨((term_feas L).1 a).1, b.symm⟩, fun ⟨a, b⟩ => ⟨(term_feas L).2 ⟨a, by omega⟩, b.symm⟩⟩
    rw [e1]
    refine ⟨fun w z ⟨a, b⟩ => b ▸ hV.le z j ((term_feas L).1 a).1, ?_, ?_⟩
    · simp only [key]; exact e2
    · simp only [key]; exact e3
  · obtain ⟨c, e1⟩ := askOne_none H N he h
    refine ⟨by rw [c]; unfold oneC; omega, ?_⟩
    rw [e1]
    rintro w z ⟨a, -⟩
    refine h ⟨?_, (shape_col_of a)⟩
    have := (term_has L).1 a
    exact this.2.trans this.1.2.1

/-- **The output at `j`.** -/
theorem ask_does (hG : Top (A.q.whole (A.W.lo i)) β (A.q.H Z) G) (h1 : A.W.lo i ≤ j) (h2 : j ≤ A.q.b) :
    (ask K A.q A.I s g v j).cost ≤ askC P Pt Pv A.q κ ∧ (ask K A.q A.I s g v j).val.1 = G j ∧
      IsLeast {z | Wins (A.q.whole (A.W.lo i)) β (A.q.H Z) G z j} (ask K A.q A.I s g v j).val.2.1 ∧
      IsGreatest {z | Wins (A.q.whole (A.W.lo i)) β (A.q.H Z) G z j} (ask K A.q A.I s g v j).val.2.2 := by
  have sub := near_sub j s.p
  obtain ⟨b1, b2⟩ := bestOf_does (fun e w z => (e.term.shape (A.W.lo i)).Feas z j ∧ w = β z + A.q.H Z z j) (fun e => (askOne K A.q A.I s g v j e).val) (nearS j s.p).val
    fun e he => (askOne_sums T H N (sub e he)).2
  have e0 : ∀ w z, ((A.q.whole (A.W.lo i)).Feas z j ∧ w = β z + A.q.H Z z j) ↔
      ∃ e ∈ (nearS j s.p).val, (e.term.shape (A.W.lo i)).Feas z j ∧ w = β z + A.q.H Z z j := by
    intro w z
    constructor
    · rintro ⟨f, h⟩
      have f' := whole_feas.1 f
      obtain ⟨e, he, hh⟩ := H.pair (H.low.1.trans f'.1.1) f'.1.2 f'.2
      exact ⟨e, H.near_has he (hh.1.trans f'.1.2) hh.2.2.2.1, (term_has (H.lies he)).2 ⟨hh, f'.1.1⟩, h⟩
    · rintro ⟨e, he, f, h⟩
      have f' := (term_has (H.lies (sub e he))).1 f
      exact ⟨whole_feas.2 ⟨⟨f'.2, f'.1.2.2.2.2⟩, h2⟩, h⟩
  have b3 := b1.congr e0
  have c : (ask K A.q A.I s g v j).cost ≤ askC P Pt Pv A.q κ := by
    have n1 := H.near_few j
    have n2 := H.near_cost j
    have t := cost_traverseL_le (askOne K A.q A.I s g v j) (nearS j s.p).val _ fun e he => (askOne_sums T H N (sub e he)).1
    have t' : (oneC P Pt Pv A.q κ + 1) * (nearS j s.p).val.length ≤ (oneC P Pt Pv A.q κ + 1) * nearC A.q.n := Nat.mul_le_mul_left _ n1
    have r : (oneC P Pt Pv A.q κ + 5) * nearC A.q.n = (oneC P Pt Pv A.q κ + 1) * nearC A.q.n + 4 * nearC A.q.n := by ring
    simp only [ask, cost_bind, cost_pure, val_traverseL, b2, askC]
    omega
  refine ⟨c, ?_⟩
  have ev : (ask K A.q A.I s g v j).val = (bestOf ((nearS j s.p).val.map fun e => (askOne K A.q A.I s g v j e).val)).val.getD (0, 0, 0) := by
    simp only [ask, val_bind, val_traverseL, val_pure]
  rw [ev]
  generalize (bestOf ((nearS j s.p).val.map fun e => (askOne K A.q A.I s g v j e).val)).val = o at b3
  rcases o with _ | ⟨w, l, r⟩
  · exact absurd ⟨whole_feas.2 ⟨⟨h1, le_rfl⟩, h2⟩, rfl⟩ (b3 _ j)
  · obtain ⟨a1, a2, a3⟩ := b3
    simp only at a1 a2 a3
    have hw : w = G j := by
      apply le_antisymm
      · rw [a2.1.2]; exact hG.le _ _ a2.1.1
      · obtain ⟨z, f, h⟩ := hG.hit j (whole_col.2 ⟨h1, h2⟩)
        exact a1 _ z ⟨f, h.symm⟩
    subst hw
    have key : {z | (A.q.whole (A.W.lo i)).Feas z j ∧ G j = β z + A.q.H Z z j} = {z | Wins (A.q.whole (A.W.lo i)) β (A.q.H Z) G z j} :=
      Set.ext fun z => and_congr_right fun _ => eq_comm
    rw [key] at a2 a3
    exact ⟨rfl, a2, a3⟩

end Ask

end RangeLIS.BelowHalf.Piece
