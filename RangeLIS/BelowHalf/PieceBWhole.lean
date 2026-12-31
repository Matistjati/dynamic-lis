module

public import RangeLIS.BelowHalf.PieceGeoSpec
public import RangeLIS.BelowHalf.PieceStage
public import RangeLIS.BelowHalf.PartBuild
public import RangeLIS.BelowHalf.CertLayer

/-!
# Part 7, the names: the whole of a name and its terms

The outputs of one name in a piece are weighted maxima (`Meet.Top`) of one shape, `Spot.whole l`: sites `l ≤ t ≤ b`, terminals `t ≤ j ≤ b`. The sites of a term are a part of
its rows (`Shape.cut`), and the term uses only some of the terminals of that part.

* `out_iff`, `wins_iff`: `Spot.Out` and `Spot.Wins` in the words of `MeetDefs.lean`. `moves_of`: the changed outputs from the maxima.
* `term_feas`, `term_col`, `term_top`, `term_wins`: a term inside the whole; its weights are normalized by a constant.
* `whole_edit`: one point more is an `Edit`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store
open Meet (Shape Mat Rising Top Wins Edit)

variable {q : Spot} {Z Z' : List Point} {β β' G G' V : ℤ → ℤ} {M : Mat} {l j x z c : ℤ} {t : Term}

/-- The sites and terminals of a name with the first site `l`. -/
def Spot.whole (q : Spot) (l : ℤ) : Shape := Meet.strip_shape l (q.b + 1)

theorem whole_feas : (q.whole l).Feas z x ↔ (l ≤ z ∧ z ≤ x) ∧ x ≤ q.b := by
  have e : (q.whole l).Feas z x ↔ (l ≤ z ∧ z < q.b + 1) ∧ z ≤ x ∧ x < q.b + 1 := Iff.rfl
  rw [e]; omega

theorem whole_col : (q.whole l).Col x ↔ l ≤ x ∧ x ≤ q.b := by
  have e : (q.whole l).Col x ↔ l ≤ x ∧ x < q.b + 1 := Iff.rfl
  rw [e]; omega

theorem whole_good : (q.whole l).Good := Meet.strip_good _ _

theorem whole_rising (hq : q.x₀ ≤ q.x₁) (hZ : Sorted Z) : Rising (q.whole l) (q.H Z) := Meet.strip_rising hZ hq _ _

theorem whole_exists (hl : l ≤ q.b) (β : ℤ → ℤ) (M : Mat) : ∃ G, Top (q.whole l) β M G :=
  Dual.exists_top whole_good (show l < q.b + 1 by omega) β M

theorem out_iff (hG : Top (q.whole l) β (q.H Z) G) (h1 : l ≤ j) (h2 : j ≤ q.b) {v : ℤ} : q.Out Z l β j v ↔ v = G j := by
  have key : q.Out Z l β j (G j) := by
    constructor
    · obtain ⟨z, f, e⟩ := hG.hit j (whole_col.2 ⟨h1, h2⟩)
      exact ⟨z, (whole_feas.1 f).1, e.symm⟩
    · rintro _ ⟨z, h, rfl⟩
      exact hG.le z j (whole_feas.2 ⟨h, h2⟩)
  exact ⟨fun h => IsGreatest.unique h key, fun h => h ▸ key⟩

theorem wins_iff (hG : Top (q.whole l) β (q.H Z) G) (h1 : l ≤ j) (h2 : j ≤ q.b) : q.Wins Z l β j z ↔ Wins (q.whole l) β (q.H Z) G z j := by
  rw [Spot.Wins, out_iff hG h1 h2, Wins, whole_feas]
  exact ⟨fun h => ⟨⟨h.1, h2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

theorem moves_of {up : Bool} {J : ℤ × ℤ} (hG : Top (q.whole l) β (q.H Z) G) (hG' : Top (q.whole l) β' (q.H Z') G') (hJ : J.1 ≤ J.2 → l ≤ J.1 ∧ J.2 ≤ q.b)
    (h : ∀ j, l ≤ j → j ≤ q.b → G' j = G j + if J.1 ≤ j ∧ j ≤ J.2 then sign up else 0) : q.Moves l up Z Z' β β' J :=
  ⟨hJ, fun j v v' h1 h2 o o' => by rw [(out_iff hG h1 h2).1 o, (out_iff hG' h1 h2).1 o']; exact h j h1 h2⟩

/-- **From the lower to the higher state**, and back. -/
theorem moves_low {up : Bool} {J : ℤ × ℤ} (hG : Top (q.whole l) β (q.H Z) G) (hG' : Top (q.whole l) β' (q.H Z') G') (hJ : J.1 ≤ J.2 → l ≤ J.1 ∧ J.2 ≤ q.b)
    (h : if up then ∀ j, l ≤ j → j ≤ q.b → (G' j = G j ∨ G' j = G j + 1) ∧ (G' j = G j + 1 ↔ J.1 ≤ j ∧ j ≤ J.2)
      else ∀ j, l ≤ j → j ≤ q.b → (G j = G' j ∨ G j = G' j + 1) ∧ (G j = G' j + 1 ↔ J.1 ≤ j ∧ j ≤ J.2)) : q.Moves l up Z Z' β β' J := by
  refine moves_of hG hG' hJ fun j h1 h2 => ?_
  cases up with
  | true =>
    simp only [if_true] at h
    obtain ⟨a, b⟩ := h j h1 h2
    split_ifs with c
    · rw [b.2 c]; rfl
    · have := mt b.1 c; omega
  | false =>
    simp only [Bool.false_eq_true, if_false] at h
    obtain ⟨a, b⟩ := h j h1 h2
    split_ifs with c
    · rw [b.2 c]; simp [sign]
    · have := mt b.1 c; omega

/-! ### A term -/

/-- The term lies in the piece. -/
structure Lies (q : Spot) (t : Term) : Prop where
  sites : t.l ≤ t.h
  start : t.l ≤ t.v
  ends : t.v ≤ t.w
  right : t.h ≤ t.w
  low : q.a ≤ t.l
  top : t.w ≤ q.b

/-- The rows of the term. -/
def Spot.rows (q : Spot) (l : ℤ) (t : Term) : Shape := (q.whole l).cut (max l t.l) (t.h + 1)

theorem rows_lo : (q.whole l).lo ≤ max l t.l := le_max_left _ _

theorem rows_hi (ht : Lies q t) : t.h + 1 ≤ (q.whole l).hi := by
  have := ht.right; have := ht.top
  exact show t.h + 1 ≤ q.b + 1 by omega

theorem rows_feas (ht : Lies q t) : (q.rows l t).Feas z x ↔ (max l t.l ≤ z ∧ z ≤ t.h) ∧ z ≤ x ∧ x ≤ q.b := by
  have e : (q.rows l t).Feas z x ↔ (max l t.l ≤ z ∧ z < t.h + 1) ∧ z ≤ x ∧ x < q.b + 1 := Iff.rfl
  rw [e]; omega

theorem rows_col : (q.rows l t).Col x ↔ max l t.l ≤ x ∧ x ≤ q.b := by
  have e : (q.rows l t).Col x ↔ max l t.l ≤ x ∧ x < q.b + 1 := Iff.rfl
  rw [e]; omega

theorem rows_good (ht : Lies q t) : (q.rows l t).Good := whole_good.cut rows_lo (rows_hi ht)

theorem rows_exists (ht : Lies q t) (hl : l ≤ t.h) (β : ℤ → ℤ) (M : Mat) : ∃ V, Top (q.rows l t) β M V :=
  Dual.exists_top (rows_good ht) (show max l t.l < t.h + 1 by have := ht.sites; omega) β M

theorem term_col : (t.shape l).Col x ↔ max t.v (max l t.l) ≤ x ∧ x ≤ t.w := by
  have e : (t.shape l).Col x ↔ max t.v (max l t.l) ≤ x ∧ x < t.w + 1 := Iff.rfl
  rw [e]; omega

theorem term_feas (ht : Lies q t) : (t.shape l).Feas z x ↔ (q.rows l t).Feas z x ∧ t.v ≤ x ∧ x ≤ t.w := by
  have e : (t.shape l).Feas z x ↔ (max l t.l ≤ z ∧ z < t.h + 1) ∧ max t.v z ≤ x ∧ x < t.w + 1 := Iff.rfl
  rw [e, rows_feas ht]; have := ht.top; omega

/-- The pairs of the term that the name can use. -/
theorem term_has (ht : Lies q t) : (t.shape l).Feas z x ↔ t.Has z x ∧ l ≤ z := by
  rw [term_feas ht, rows_feas ht, Term.Has]; have := ht.top; omega

theorem shape_col_of (f : (t.shape l).Feas z x) : (t.shape l).Col x := by
  have e : (max l t.l ≤ z ∧ z < t.h + 1) ∧ max t.v z ≤ x ∧ x < t.w + 1 := f
  rw [term_col]; omega

theorem term_rows (ht : Lies q t) (hx : (t.shape l).Col x) : (q.rows l t).Col x := by
  have := term_col.1 hx; have := ht.top; exact rows_col.2 (by omega)

theorem term_top (ht : Lies q t) (hV : Top (q.rows l t) β M V) (c : ℤ) : Top (t.shape l) (fun z => β z - c) M fun x => V x - c where
  le z x f := by have := hV.le z x ((term_feas ht).1 f).1; linarith
  hit x hx := by
    obtain ⟨z, f, e⟩ := hV.hit x (term_rows ht hx)
    have := term_col.1 hx
    exact ⟨z, (term_feas ht).2 ⟨f, by omega⟩, by linarith⟩

theorem term_wins (ht : Lies q t) (hx : (t.shape l).Col x) (c : ℤ) :
    Wins (t.shape l) (fun z => β z - c) M (fun x => V x - c) z x ↔ Wins (q.rows l t) β M V z x := by
  have := term_col.1 hx
  constructor
  · rintro ⟨f, e⟩; exact ⟨((term_feas ht).1 f).1, by linarith⟩
  · rintro ⟨f, e⟩; exact ⟨(term_feas ht).2 ⟨f, by omega⟩, by linarith⟩

/-! ### One point more -/

theorem whole_edit (hZ : Sorted Z) (z : Point) : ∃ A, Edit (q.whole l) (q.H (Z.erase z)) (q.H Z) A := ⟨_, Meet.strip_edit hZ z q.x₀ q.x₁ l (q.b + 1)⟩

/-- A turn is an edit of the lower state. -/
theorem turn_edit {up : Bool} {y : Point} (h : Turns up y Z Z') (hZ : Sorted Z) (hZ' : Sorted Z') :
    if up then ∃ A, Edit (q.whole l) (q.H Z) (q.H Z') A else ∃ A, Edit (q.whole l) (q.H Z') (q.H Z) A := by
  cases up with
  | true => obtain ⟨-, rfl⟩ := h; exact whole_edit hZ' y
  | false => obtain ⟨-, rfl⟩ := h; exact whole_edit hZ y

end RangeLIS.BelowHalf.Piece
