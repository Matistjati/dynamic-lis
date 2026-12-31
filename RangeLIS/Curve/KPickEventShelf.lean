import RangeLIS.Curve.KPickLayers
import RangeLIS.Curve.THShifts
import RangeLIS.Curve.RBLegs

/-!
# D4, one event of a high cell: "one balanced table of the points"

**Paper:** `lem:high-step`.

| text | here |
|---|---|
| the table, a version for each event of the span | `Shelved`: version `i` has the date of the event `i` and the points of the span at that date |
| an event changes one point | `Shelved.push` |
| "the span has at most as many events as half its points", so a list costs `≲ 1` for each point | `half_row`, `Shelved.points` |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point Sorted)
open RangeLIS.PaperText.Below (bits Ev)
open RangeLIS.BelowHalf.Piece (Turns)
open RangeLIS.BelowHalf.Route (Shelf)
open RangeLIS.Curve.Little (Log)
open RangeLIS.Curve.Sample (bins)
open DynLIS.CubeOuter (Price lg)

variable {B : ℕ} {W : Truth} {I : Place} {q : Plot} {N : Num} {P : Log Shelf} {D t v : ℕ}

/-- **The table of the points at the date `D`**: the field `shelf` of `Cell.Good`. -/
def Shelved (W : Truth) (I : Place) (q : Plot) (P : Log Shelf) (D : ℕ) : Prop := ∃ day ver, P.Is W.n day ver ∧ P.size = (home I q).loc W D ∧ ∀ i ≤ P.size, day i = (home I q).date W i ∧
  (ver i).Is (12 * W.n) I.a I.b (row W I q (day i)) (q.pts.length + i)

/-! ### The number of the points -/

/-- An event takes at most one point. -/
theorem row_drop (hW : W.Ok B) (h : q.D ≤ t) : (row W I q q.D).length ≤ (row W I q t).length + (home I q).loc W t := by
  induction t, h using Nat.le_induction with
  | base => exact Nat.le_add_right _ _
  | succ t h ih =>
    have l := Place.loc_add (W := W) (I := home I q) h (Nat.le_add_right t 1)
    simp only [row_card] at ih ⊢
    rcases pop_step hW (home I q) t with ⟨e1, e2⟩ | ⟨e, e1, e2⟩
    · rw [e2]; omega
    · rw [e1, List.length_singleton] at l
      split_ifs at e2
      · rw [e2.2, Finset.card_insert_of_notMem e2.1]; omega
      · rw [e2.2]; have := Finset.pred_card_le_card_erase (s := (home I q).pop W t) (a := e.c); omega

/-- Without an event of the span its points stay. -/
theorem row_quiet (hW : W.Ok B) {u : ℕ} (h : q.D ≤ u) (h' : u ≤ t) (e : (home I q).loc W t = (home I q).loc W u) : row W I q t = row W I q u := by
  induction t, h' using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    have a := Place.loc_mono (W := W) (I := home I q) h hs
    have b := Place.loc_add (W := W) (I := home I q) (h.trans hs) (Nat.le_add_right s 1)
    rcases pop_step hW (home I q) s with ⟨-, e2⟩ | ⟨e, e1, -⟩
    · rw [← ih (by omega)]; unfold row; rw [e2]
    · rw [e1, List.length_singleton] at b; omega

/-- **At most as many events as half the points at the birth**, from `M c ≤ Λ`. -/
theorem half_row (hW : W.Ok B) (hs : Site W I N q v) (hV : bins W.n ≤ N.V) (h : q.D ≤ t) (ht : t ≤ v) : (home I q).loc W t < W.n ∧ q.pts.length + (home I q).loc W t ≤ 3 * (row W I q t).length := by
  obtain ⟨-, t1, t2⟩ := top_facts hs hV
  have mono := Place.loc_mono (W := W) (I := home I q) h ht
  have b2 : 2 ≤ bins W.n := by
    have := Nat.one_le_pow 6 (bits W.n) (by have := Logs.seven_le_bits W.n; omega)
    unfold bins; omega
  have t3 : 2 * (home I q).loc W v ≤ top W I q := (Nat.mul_le_mul_right _ b2).trans t2
  have t4 : top W I q ≤ q.pts.length := by
    have s := row_score hW (I := I) (q := q) (x := q.dom.r₁) (j := q.dom.c₂) le_rfl le_rfl q.D
    have l := RangeLIS.Curve.score_length (row_spec hW I q q.D).1 (I.a, q.dom.r₁) (I.b, q.dom.c₂)
    rw [s, ← row_birth hW hs] at l
    have e : ((top W I q : ℕ) : ℤ) = I.score W q.D q.dom.r₁ q.dom.c₂ := rfl
    omega
  have d := row_drop hW (I := I) h
  rw [← row_birth hW hs] at d
  have n := row_length hW hs q.D
  rw [← row_birth hW hs] at n
  constructor <;> omega

/-! ### Reading -/

/-- The versions in use at a date. -/
theorem Shelved.points (hW : W.Ok B) (hs : Site W I N q v) (hV : bins W.n ≤ N.V) (hD : D ≤ v) (h : Shelved W I q P D) (h1 : q.D ≤ t) (h2 : t ≤ D) :
    let r : Steps (List Point) := do let s ← P.at_ t; match s with | none => return [] | some s => s.list
    r.val = row W I q t ∧ r.cost ≤ (Log.price₂.1.unit W.n 0 + 3 * (2 * lg (12 * W.n) + 2) + 1) * ((row W I q t).length + 1) := by
  obtain ⟨day, ver, l, size, g⟩ := h
  have mono := Place.loc_mono (W := W) (I := home I q) h1 h2
  have d0 : ∀ i ≤ P.size, q.D ≤ day i ∧ day i ≤ D ∧ (home I q).loc W (day i) = i := fun i hi => by
    rw [(g i hi).1]; exact Place.date_spec (I := home I q) (h1.trans h2) (size ▸ hi)
  obtain ⟨-, -, -, find, -⟩ := (Log.price₂.2 Shelf W.n).2 P day ver l
  have first : day 0 = q.D := by
    refine le_antisymm ?_ (d0 0 (Nat.zero_le _)).1
    rw [(g 0 (Nat.zero_le _)).1]; exact Place.date_le (I := home I q) le_rfl (Nat.zero_le _)
  obtain ⟨⟨-, f1⟩, -, f2, f3⟩ := find t (first ▸ h1)
  set i := (home I q).loc W t with hi
  have im : i ≤ P.size := size ▸ mono
  have low : day i ≤ t := by rw [(g i im).1]; exact Place.date_le (I := home I q) h1 le_rfl
  have fi : (P.find t).val = i := by
    rw [f1, Nat.findGreatest_eq_iff]
    refine ⟨im, fun _ => low, fun j j1 j2 j3 => ?_⟩
    have := Place.loc_mono (W := W) (I := home I q) (d0 j j2).1 j3
    rw [(d0 j j2).2.2] at this; omega
  rw [fi] at f2
  have same : row W I q (day i) = row W I q t := (row_quiet hW (d0 i im).1 low (d0 i im).2.2.symm).symm
  have sh := (g i im).2
  rw [same] at sh
  obtain ⟨hw, -, -⟩ := hs.place.slab
  obtain ⟨s1, s2⟩ := Shelf.list_spec hs.place.slab.2.1 sh (row_spec hW I q t).1 fun z hz => (row_inside hW hz).1
  have few := (half_row hW hs hV h1 (h2.trans hD)).2
  intro r
  have rv : r.val = (ver i).list.val := by simp only [r, val_bind, f2]
  have rc : r.cost = (P.at_ t).cost + (ver i).list.cost := by simp only [r, cost_bind, f2]
  refine ⟨rv.trans s1, ?_⟩
  rw [rc]
  generalize Log.price₂.1.unit W.n 0 = U at f3 ⊢
  generalize 2 * lg (12 * W.n) + 2 = X at s2 ⊢
  have a := Nat.mul_le_mul_left X few
  nlinarith [Nat.zero_le (U * (row W I q t).length)]

/-! ### One event -/

/-- **One event of the span**: a new version with one point more or less. -/
theorem Shelved.push (hW : W.Ok B) (hs : Site W I N q v) (hV : bins W.n ≤ N.V) {e : Ev} (h1 : q.D ≤ D) (h2 : D + 1 ≤ v) (he : (home I q).own W D (D + 1) = [e]) (h : Shelved W I q P D) :
    ∃ s, P.top.val = some s ∧ P.top.cost ≤ Log.price₂.1.unit W.n 0 ∧ (s.put e.c e.ins).cost ≤ lg (12 * W.n) + 2 ∧
      Shelved W I q (P.push (D + 1) (s.put e.c e.ins).val).val (D + 1) ∧ (P.push (D + 1) (s.put e.c e.ins).val).cost ≤ Log.price.1.unit W.n 0 := by
  obtain ⟨day, ver, l, size, g⟩ := h
  have loc : (home I q).loc W (D + 1) = P.size + 1 := by rw [Place.loc_add (I := home I q) h1 (Nat.le_add_right D 1), he, size]; rfl
  have d0 : day P.size ≤ D := by rw [(g _ le_rfl).1]; exact Place.date_le (I := home I q) h1 size.le
  have small : P.size < W.n := by have := (half_row hW hs hV (h1.trans (Nat.le_add_right D 1)) h2).1; omega
  obtain ⟨-, -, ⟨t1, t2⟩, -, -⟩ := (Log.price₂.2 Shelf W.n).2 P day ver l
  have dl : q.D ≤ day P.size ∧ (home I q).loc W (day P.size) = P.size := by
    rw [(g _ le_rfl).1]; have := Place.date_spec (I := home I q) h1 size.le; exact ⟨this.1, this.2.2⟩
  have last : row W I q D = row W I q (day P.size) := row_quiet hW dl.1 d0 (by rw [dl.2, size])
  have sh := (g _ le_rfl).2
  rw [← last] at sh
  -- the event
  have tr : Turns e.ins e.c (row W I q D) (row W I q (D + 1)) ∧ I.a ≤ e.c.1 ∧ e.c.1 ≤ I.b := by
    obtain ⟨a1, -, a3⟩ := row_spec hW I q D
    obtain ⟨b1, -, b3⟩ := row_spec hW I q (D + 1)
    have nd : ∀ {Z : List Point}, Sorted Z → Z.Nodup := fun {Z} h => h.imp fun {a b} (g : a.1 < b.1) e => by rw [e] at g; exact lt_irrefl _ g
    rcases pop_step hW (home I q) D with ⟨e1, -⟩ | ⟨e', e1, e2⟩
    · rw [e1] at he; cases he
    · rw [e1] at he
      obtain rfl : e' = e := List.head_eq_of_cons_eq he
      unfold Turns
      split_ifs at e2 ⊢ with c
      · have m : e'.c ∈ row W I q (D + 1) := (b3 _).2 (by rw [e2.2]; exact Finset.mem_insert_self _ _)
        have r := (row_inside hW m).1
        refine ⟨⟨m, Logs.sorted_ext a1 (b1.sublist List.erase_sublist) fun y => ?_⟩, r.1.le, r.2⟩
        rw [(nd b1).mem_erase_iff, a3, b3, e2.2, Finset.mem_insert]
        exact ⟨fun h => ⟨fun k => e2.1 (k ▸ h), Or.inr h⟩, fun h => h.2.resolve_left h.1⟩
      · have m : e'.c ∈ row W I q D := (a3 _).2 e2.1
        have r := (row_inside hW m).1
        refine ⟨⟨m, Logs.sorted_ext b1 (a1.sublist List.erase_sublist) fun y => ?_⟩, r.1.le, r.2⟩
        rw [(nd a1).mem_erase_iff, a3, b3, e2.2, Finset.mem_erase]
  obtain ⟨w1, w2⟩ := Shelf.put_spec (show I.b - I.a ≤ ((12 * W.n : ℕ) : ℤ) by have := hs.place.slab; have := hW.pos; omega) sh tr.1 (row_spec hW I q D).1 (row_spec hW I q (D + 1)).1 tr.2
  -- the dates after it
  have nd : ∀ i ≤ P.size + 1, (if i ≤ P.size then day i else D + 1 + (i - (P.size + 1))) = (home I q).date W i := fun i hi => by
    split_ifs with c
    · exact (g i c).1
    · obtain rfl : i = P.size + 1 := by omega
      rw [Nat.sub_self, Nat.add_zero]
      obtain ⟨x1, x2, x3⟩ := Place.date_spec (I := home I q) (h1.trans (Nat.le_add_right D 1)) loc.ge
      refine le_antisymm (not_lt.1 fun x4 => ?_) x2
      have := Place.loc_mono (W := W) (I := home I q) x1 (Nat.lt_succ_iff.1 x4)
      omega
  have mono : StrictMono fun i => if i ≤ P.size then day i else D + 1 + (i - (P.size + 1)) := by
    intro i j hij
    dsimp only
    split_ifs with a b b
    · exact l.mono hij
    · have := l.mono.monotone a; omega
    · omega
    · omega
  have l' := l.congr mono (fun i hi => if_pos hi) fun _ _ => rfl
  obtain ⟨ver', p1, p2, p3, p4, p5⟩ := l'.pushed small (D := D + 1) (by simp) ((ver P.size).put e.c e.ins).val
  refine ⟨ver P.size, t1, t2, w2, ⟨_, ver', p1, p2.trans loc.symm, fun i hi => ?_⟩, p5⟩
  rw [p2] at hi
  refine ⟨nd i hi, ?_⟩
  by_cases c : i ≤ P.size
  · rw [if_pos c, p3 i c]; exact (g i c).2
  · obtain rfl : i = P.size + 1 := by omega
    rw [if_neg c, Nat.sub_self, Nat.add_zero, p4]; exact w1

end RangeLIS.Curve.Ind.Tall
