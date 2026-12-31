module

public import RangeLIS.BelowHalf.PieceBTie
public import RangeLIS.BelowHalf.PieceDRepair

/-!
# Part 7, the names: a ticket

* `Rise`: the lower and the higher state, with the list of the terms whose outputs change, and where.
* **`gain_ties`**: an output of the whole grows exactly where some term of the list ties and changes (`Meet.union_iff`). `gain_hull`: and these places form an interval.
* **`apply_does`**: `apply` gives a right version for the new points, and the interval of the changed outputs.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open Meet (Shape Mat Rising Top Wins Edit)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock

variable {σs σl : Type}

/-- From the lower points `Z` to the higher ones `Z'`; `xs`: the terms that change. -/
structure Rise (A : Setup) (s : Inst σs σl) (i : ℤ) (β : ℤ → ℤ) (Z Z' : List Point) (xs : List (Entry × (ℤ × ℤ))) : Prop where
  edit : ∃ D, Edit (A.q.whole (A.W.lo i)) (A.q.H Z) (A.q.H Z') D
  inside : ∀ y ∈ xs, Inside A s i y
  told : ∀ y ∈ xs, ∀ V V', Top (A.q.rows (A.W.lo i) y.1.term) β (A.q.H Z) V → Top (A.q.rows (A.W.lo i) y.1.term) β (A.q.H Z') V' →
    ∀ x, (y.1.term.shape (A.W.lo i)).Col x → (V' x = V x + 1 ↔ y.2.1 ≤ x ∧ x ≤ y.2.2)
  rest : ∀ e ∈ s.p.entries, A.W.lo i ≤ e.term.h → (∀ y ∈ xs, y.1 ≠ e) → ∀ V V', Top (A.q.rows (A.W.lo i) e.term) β (A.q.H Z) V →
    Top (A.q.rows (A.W.lo i) e.term) β (A.q.H Z') V' → ∀ x, (e.term.shape (A.W.lo i)).Col x → V' x = V x

/-- If no score of the term changes, its maxima do not. -/
theorem still_top {q : Spot} {t : Term} {Ms : List (List Point)} {Z Z' : List Point} {β V V' : ℤ → ℤ} {l x : ℤ} (hq : q.x₀ ≤ q.x₁) (L : Lies q t) (S : Still q t Ms Z Z')
    (hV : Top (q.rows l t) β (q.H Z) V) (hV' : Top (q.rows l t) β (q.H Z') V') (hx : (t.shape l).Col x) : V' x = V x := by
  have same : ∀ z, (t.shape l).Feas z x → q.H Z' z x = q.H Z z x := fun z f => by
    have h := (term_has L).1 f
    have h := h.1
    exact S.1 z x ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2.1⟩, hq, h.2.2.2.2⟩
  have a := term_top L hV 0
  have b := term_top L hV' 0
  obtain ⟨z, f, e⟩ := a.hit x hx
  obtain ⟨z', f', e'⟩ := b.hit x hx
  have h1 := b.le z x f
  have h2 := a.le z' x f'
  have := same z f
  have := same z' f'
  omega

section Rise

variable {K : Inner σs σl} {A : Setup} {κ : ℕ} {s : Inst σs σl} {i : ℤ} {β G G' : ℤ → ℤ} {Z Z' : List Point} {xs : List (Entry × (ℤ × ℤ))}
  (H : Scene K A κ s i) (R : Rise A s i β Z Z' xs) (hG : Top (A.q.whole (A.W.lo i)) β (A.q.H Z) G) (hG' : Top (A.q.whole (A.W.lo i)) β (A.q.H Z') G')
include H R hG hG'

/-- **Tie and change.** -/
theorem gain_ties {x : ℤ} (h1 : A.W.lo i ≤ x) (h2 : x ≤ A.q.b) : G' x = G x + 1 ↔ ∃ y ∈ xs, Ties A i β Z G y x := by
  obtain ⟨D, hE⟩ := R.edit
  let ι := {e : Entry // e ∈ s.p.entries ∧ A.W.lo i ≤ e.term.h}
  choose V hV using fun e : ι => rows_exists (H.lies e.2.1) e.2.2 β (A.q.H Z)
  choose V' hV' using fun e : ι => rows_exists (H.lies e.2.1) e.2.2 β (A.q.H Z')
  have key := Meet.union_iff (ι := ι) whole_good hE hG hG' (s := fun e => max (A.W.lo i) e.1.term.l) (e := fun e => e.1.term.h + 1)
    (J := fun e x => (e.1.term.shape (A.W.lo i)).Col x) (V := V) (V' := V') (fun _ => rows_lo) (fun e => rows_hi (H.lies e.2.1))
    (fun e x hx => term_rows (H.lies e.2.1) hx) hV hV' (whole_col.2 ⟨h1, h2⟩) fun z f => by
      have f' := whole_feas.1 f
      obtain ⟨e, he, hh⟩ := H.pair (H.low.1.trans f'.1.1) f'.1.2 f'.2
      have ft := (term_has (H.lies he)).2 ⟨hh, f'.1.1⟩
      exact ⟨⟨e, he, f'.1.1.trans hh.2.1⟩, shape_col_of ft, max_le f'.1.1 hh.1, Int.lt_add_one_iff.2 hh.2.1⟩
  rw [key]
  constructor
  · rintro ⟨e, hx, tie, gain⟩
    by_cases hy : ∃ y ∈ xs, y.1 = e.1
    · obtain ⟨y, hy, hye⟩ := hy
      have hVy := hV e
      have hVy' := hV' e
      rw [← hye] at hVy hVy' hx
      refine ⟨y, hy, (R.told y hy _ _ hVy hVy' x hx).1 gain, fun W hW => ?_⟩
      rw [← tie]; exact top_same hW hVy (term_rows (H.lies (R.inside y hy).1) hx)
    · have := R.rest e.1 e.2.1 e.2.2 (fun y m h => hy ⟨y, m, h⟩) _ _ (hV e) (hV' e) x hx
      omega
  · rintro ⟨y, hy, hx, tie⟩
    have I := R.inside y hy
    have c := I.2.2 (hx.1.trans hx.2)
    have col : (y.1.term.shape (A.W.lo i)).Col x := ⟨c.1.1.trans hx.1, hx.2.trans_lt c.2.2⟩
    let e : ι := ⟨y.1, I.1, I.2.1⟩
    exact ⟨e, col, tie _ (hV e), (R.told y hy _ _ (hV e) (hV' e) x col).2 hx⟩

/-- The changed outputs form an interval; so it is the hull of the ties. -/
theorem gain_hull (hq : A.q.x₀ ≤ A.q.x₁) (hZ' : Sorted Z') {J : ℤ × ℤ} (hJ : Hulls (fun x => ∃ y ∈ xs, Ties A i β Z G y x) J) :
    (J.1 ≤ J.2 → A.W.lo i ≤ J.1 ∧ J.2 ≤ A.q.b) ∧ ∀ j, A.W.lo i ≤ j → j ≤ A.q.b → (G' j = G j ∨ G' j = G j + 1) ∧ (G' j = G j + 1 ↔ J.1 ≤ j ∧ j ≤ J.2) := by
  obtain ⟨D, hE⟩ := R.edit
  have S := whole_good (q := A.q) (l := A.W.lo i)
  have low := H.low
  have at_ : ∀ x, (∃ y ∈ xs, Ties A i β Z G y x) → A.W.lo i ≤ x ∧ x ≤ A.q.b := by
    rintro x ⟨y, hy, hx, -⟩
    have I := R.inside y hy
    have c := I.2.2 (hx.1.trans hx.2)
    have col : (y.1.term.shape (A.W.lo i)).Col x := ⟨c.1.1.trans hx.1, hx.2.trans_lt c.2.2⟩
    have := rows_col.1 (term_rows (H.lies I.1) col)
    exact ⟨(le_max_left _ _).trans this.1, this.2⟩
  obtain ⟨l, r, gr⟩ := Meet.term_grows (c := (A.q.whole (A.W.lo i)).lo) (e := (A.q.whole (A.W.lo i)).hi) S (show A.W.lo i ≤ A.q.b + 1 by omega) le_rfl le_rfl hE
    (whole_rising hq hZ') hG hG'
  have g : ∀ j, A.W.lo i ≤ j → j ≤ A.q.b → (G' j = G j + 1 ↔ l ≤ j ∧ j < r) := fun j h1 h2 => by
    have := gr j (whole_col.2 ⟨h1, h2⟩)
    constructor
    · intro h; by_contra c; have := this.2 c; omega
    · exact this.1
  refine ⟨fun h => ⟨(at_ _ (hJ.2 h).1).1, (at_ _ (hJ.2 h).2).2⟩, fun j h1 h2 => ⟨?_, fun h => hJ.1 j ((gain_ties H R hG hG' h1 h2).1 h), fun h => ?_⟩⟩
  · exact Meet.gain_unit S (Meet.raised_edit β hE) hG hG' (whole_col.2 ⟨h1, h2⟩)
  · obtain ⟨t1, t2⟩ := hJ.2 (h.1.trans h.2)
    have a1 := at_ _ t1
    have a2 := at_ _ t2
    have b1 := (g _ a1.1 a1.2).1 ((gain_ties H R hG hG' a1.1 a1.2).2 t1)
    have b2 := (g _ a2.1 a2.2).1 ((gain_ties H R hG hG' a2.1 a2.2).2 t2)
    exact (g j h1 h2).2 (by omega)

end Rise

/-- The steps of `apply`. -/
def applyC (P Pt Pv : Price) (q : Spot) (κ : ℕ) : ℕ := (repC P Pt q κ * nearC q.n + 1) + (unionC P Pt Pv q κ * nearC q.n + 1)

section Apply

variable {K : Inner σs σl} {A : Setup} {κ : ℕ} {s : Inst σs σl} {i : ℤ} {Q P Pt Pv : Price} {β : ℤ → ℤ} {Z Z' : List Point} {v : Name} {t : Ticket σs σl} {up : Bool}

/-- **A ticket for one name.** -/
theorem apply_does (T : Tools Q P Pt Pv) (H : Scene K A κ s i) (hv : NameAt K Q A κ s i β Z v) (D : Brings K A κ s t up Z Z') (hc : Covered A.q A.Z₀ Z)
    (hc' : Covered A.q A.Z₀ Z') : let r := apply K A.q A.I s t v
    r.cost ≤ applyC P Pt Pv A.q κ ∧ NameAt K Q A κ s i β Z' r.val.1 ∧ A.q.Moves (A.W.lo i) up Z Z' β β r.val.2 := by
  intro r
  have hq := H.good.spot.cols.1
  obtain ⟨hZ, hZ'⟩ := D.holds
  obtain ⟨y, hy⟩ := D.turns
  have hed := turn_edit (q := A.q) (l := A.W.lo i) hy hZ.sorted hZ'.sorted
  obtain ⟨G, hG⟩ := whole_exists H.low.2 β (A.q.H Z)
  obtain ⟨G', hG'⟩ := whole_exists H.low.2 β (A.q.H Z')
  obtain ⟨a1, a2, a3, a4, a5⟩ := repaired T H hv D hc hc'
  generalize hR : repairAll K A.q A.I s t v t.ts v.t = R at a1 a2 a3 a4 a5
  have now : Now K Q A κ s i t.g Z β v := ⟨hZ, D.old, hv, hc⟩
  have now' : Now K Q A κ s i t.g' Z' β ⟨v.i, v.lo, v.b, R.val.1⟩ := ⟨hZ', D.new, a3, hc'⟩
  have ins : ∀ p ∈ R.val.2, Inside A s i p := fun p hp => ⟨(a4 p hp).1, (a4 p hp).2.1, (a4 p hp).2.2.1⟩
  have len : unionC P Pt Pv A.q κ * R.val.2.length ≤ unionC P Pt Pv A.q κ * nearC A.q.n := Nat.mul_le_mul_left _ a2
  cases up with
  | true =>
    have rise : Rise A s i β Z Z' R.val.2 := by
      refine ⟨hed, ins, fun p hp V V' h h' x hx => ?_, fun e he hl hn V V' h h' x hx => still_top hq (H.lies he) (a5 e he hl hn) h h' hx⟩
      rw [(a4 p hp).2.2.2 V V' h h' x hx]
      simp only [bent, sign, if_true]
      split_ifs with c <;> simp [c]
    obtain ⟨u1, u2⟩ := unite_does T H now hG R.val.2 ins
    obtain ⟨m1, m2⟩ := gain_hull H rise hG hG' hq hZ'.sorted u2
    have ev : r.val = (⟨v.i, v.lo, v.b, R.val.1⟩, (unite K A.q A.I s t.g v R.val.2).val) := by
      simp only [r, apply, D.dir, val_bind, val_pure, hR, if_true]
    have ec : r.cost = R.cost + (unite K A.q A.I s t.g v R.val.2).cost := by
      simp only [r, apply, D.dir, cost_bind, cost_pure, hR, if_true, Nat.add_zero]
    rw [ev, ec]
    refine ⟨?_, a3, moves_low hG hG' m1 m2⟩
    unfold applyC; omega
  | false =>
    have rise : Rise A s i β Z' Z R.val.2 := by
      refine ⟨hed, ins, fun p hp V V' h h' x hx => ?_, fun e he hl hn V V' h h' x hx => (still_top hq (H.lies he) (a5 e he hl hn) h' h hx).symm⟩
      rw [(a4 p hp).2.2.2 V' V h' h x hx]
      simp only [bent, sign, Bool.false_eq_true, if_false]
      split_ifs with c <;> simp [c]
    obtain ⟨u1, u2⟩ := unite_does T H now' hG' R.val.2 ins
    obtain ⟨m1, m2⟩ := gain_hull H rise hG' hG hq hZ.sorted u2
    have ev : r.val = (⟨v.i, v.lo, v.b, R.val.1⟩, (unite K A.q A.I s t.g' ⟨v.i, v.lo, v.b, R.val.1⟩ R.val.2).val) := by
      simp only [r, apply, D.dir, val_bind, val_pure, hR, Bool.false_eq_true, if_false]
    have ec : r.cost = R.cost + (unite K A.q A.I s t.g' ⟨v.i, v.lo, v.b, R.val.1⟩ R.val.2).cost := by
      simp only [r, apply, D.dir, cost_bind, cost_pure, hR, Bool.false_eq_true, if_false, Nat.add_zero]
    rw [ev, ec]
    refine ⟨?_, a3, moves_low hG hG' m1 m2⟩
    unfold applyC; omega

end Apply

end RangeLIS.BelowHalf.Piece
