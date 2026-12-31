import RangeLIS.Curve.PCellStatements
import RangeLIS.Curve.ANum

/-!
# D4, one high cell: the points of the span at each date

**Paper:** `lem:high-step`.

* `row_spec`: `row W I q t` is the list of the points of the span by increasing slot; `row_birth`: at the birth it is `q.pts`.
* `row_score`: the raw scores of the cell are the scores of this list.
* `pop_step`, `row_dates`: between two dates one point comes or goes for each event of the span (`Dates` of R5).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Tall

open WaveLIS (Point Sorted score)
open RangeLIS.PaperText.Below (Pt Ev OneEach evsAt ptsAt runEv OkRun bits)
open Comp Logs

variable {B : ℕ} {W : Truth} {I : Place} {N : Num} {q : Plot} {t u v : ℕ}

/-! ### One date later -/

/-- Between two dates there is at most one event of the file. -/
theorem evs_one (W : Truth) (I : Place) (t : ℕ) : (evsAt W.X W.n W.es I.g t (t + 1)).length ≤ 1 := by
  have : ((W.es.take (t + 1)).drop t).length ≤ 1 := by rw [List.length_drop, List.length_take]; omega
  unfold evsAt; split_ifs
  · rwa [List.length_map]
  · exact this

/-- **One date later**: the points of a place without an event, and with one. -/
theorem pop_step (hW : W.Ok B) (J : Place) (t : ℕ) : (J.own W t (t + 1) = [] ∧ J.pop W (t + 1) = J.pop W t) ∨
    ∃ e : Ev, J.own W t (t + 1) = [e] ∧ if e.ins then e.c ∉ J.pop W t ∧ J.pop W (t + 1) = insert e.c (J.pop W t) else e.c ∈ J.pop W t ∧ J.pop W (t + 1) = (J.pop W t).erase e.c := by
  obtain ⟨-, r2, r3⟩ := PaperText.Below.ptsAt_run (X := W.X) (n := W.n) hW.run hW.one J.g (Nat.le_succ t)
  have r3' : J.file W (t + 1) = runEv (J.file W t) (evsAt W.X W.n W.es J.g t (t + 1)) := r3
  have one := evs_one W J t
  have ow : J.own W t (t + 1) = (evsAt W.X W.n W.es J.g t (t + 1)).filter fun v => decide (v.InBox J.a J.b J.d J.e) := rfl
  change OkRun (J.file W t) (evsAt W.X W.n W.es J.g t (t + 1)) at r2
  generalize evsAt W.X W.n W.es J.g t (t + 1) = L at r2 r3' one ow
  match L, one with
  | [], _ => exact Or.inl ⟨ow, by unfold Place.pop; rw [r3']; rfl⟩
  | [e], _ =>
    have r3'' : J.file W (t + 1) = e.app (J.file W t) := r3'
    have ok : e.Ok (J.file W t) := r2.1
    by_cases h : e.InBox J.a J.b J.d J.e
    · refine Or.inr ⟨e, by rw [ow]; simp [h], ?_⟩
      have h' : (J.a < e.c.1 ∧ e.c.1 ≤ J.b) ∧ J.d < e.c.2 ∧ e.c.2 ≤ J.e := ⟨⟨h.1, h.2.1⟩, h.2.2⟩
      unfold Ev.app at r3''
      unfold Ev.Ok at ok
      split_ifs with hi
      · rw [ite_eq_left hi] at r3'' ok
        refine ⟨fun m => ok.1 (mem_pop.1 m).1, ?_⟩
        ext c
        rw [mem_pop, r3'', Finset.mem_insert, Finset.mem_insert, mem_pop]
        constructor
        · rintro ⟨rfl | a, b⟩; exacts [Or.inl rfl, Or.inr ⟨a, b⟩]
        · rintro (rfl | ⟨a, b⟩); exacts [⟨Or.inl rfl, h'⟩, ⟨Or.inr a, b⟩]
      · rw [ite_eq_right hi] at r3'' ok
        refine ⟨mem_pop.2 ⟨ok, h'⟩, ?_⟩
        ext c
        rw [mem_pop, r3'', Finset.mem_erase, Finset.mem_erase, mem_pop, and_assoc]
    · refine Or.inl ⟨by rw [ow]; simp [h], ?_⟩
      have h' : ∀ c, (J.a < c.1 ∧ c.1 ≤ J.b) ∧ J.d < c.2 ∧ c.2 ≤ J.e → c ≠ e.c := fun c hc e' => h (by subst e'; exact ⟨hc.1.1, hc.1.2, hc.2⟩)
      unfold Ev.app at r3''
      ext c
      rw [mem_pop, mem_pop, r3'']
      refine and_congr_left fun hc => ?_
      split_ifs
      · rw [Finset.mem_insert]; exact or_iff_right (h' c hc)
      · rw [Finset.mem_erase]; exact and_iff_right (h' c hc)

/-! ### The list of the points -/

theorem pop_single (hW : W.Ok B) (J : Place) (t : ℕ) : OneEach (J.pop W t) := (file_one hW t).subset (Finset.filter_subset _ _)

/-- **`row`**: the points of the span by increasing slot. -/
theorem row_spec (hW : W.Ok B) (I : Place) (q : Plot) (t : ℕ) : Sorted (row W I q t) ∧ ((row W I q t).map Prod.snd).Nodup ∧ ∀ c, c ∈ row W I q t ↔ c ∈ (home I q).pop W t := by
  have m : ∀ c, c ∈ row W I q t ↔ c ∈ (home I q).pop W t := fun c => by unfold row; rw [List.mem_insertionSort, Finset.mem_toList]
  have one := pop_single hW (home I q) t
  have nd : (row W I q t).Nodup := (List.perm_insertionSort _ _).nodup_iff.2 (Finset.nodup_toList _)
  have so : (row W I q t).Pairwise fun c c' => c.1 ≤ c'.1 := by
    unfold row
    haveI : Std.Total fun c c' : Point => c.1 ≤ c'.1 := ⟨fun a b => le_total _ _⟩
    haveI : IsTrans Point fun c c' => c.1 ≤ c'.1 := ⟨fun _ _ _ a b => a.trans b⟩
    exact List.pairwise_insertionSort _ _
  refine ⟨(so.and nd).imp_of_mem fun {a b} ha hb h => lt_of_le_of_ne h.1 fun e => h.2 (one a ((m a).1 ha) b ((m b).1 hb) (Or.inl e)), ?_, m⟩
  exact (List.nodup_map_iff_inj_on nd).2 fun a ha b hb e => one a ((m a).1 ha) b ((m b).1 hb) (Or.inr e)

/-- A list of the same points by slots is this list. -/
theorem row_eq (hW : W.Ok B) {Z : List Point} (h : Sorted Z) (hm : ∀ c, c ∈ Z ↔ c ∈ (home I q).pop W t) : Z = row W I q t :=
  Logs.sorted_ext h (row_spec hW I q t).1 fun c => (hm c).trans ((row_spec hW I q t).2.2 c).symm

theorem row_birth (hW : W.Ok B) (hs : Site W I N q v) : q.pts = row W I q q.D := row_eq hW hs.list.2.1 hs.list.1

/-- The points lie in the slab and in the span. -/
theorem row_inside (hW : W.Ok B) {c : Point} (h : c ∈ row W I q t) : (I.a < c.1 ∧ c.1 ≤ I.b) ∧ q.dom.r₁ < c.2 ∧ c.2 ≤ q.dom.c₂ := (mem_pop.1 (((row_spec hW I q t).2.2 c).1 h)).2

/-- At most one point for each label. -/
theorem row_length (hW : W.Ok B) (hs : Site W I N q v) (t : ℕ) : ((row W I q t).length : ℤ) ≤ W.n := by
  obtain ⟨-, nd, -⟩ := row_spec hW I q t
  have l := hs.place.labels
  obtain ⟨-, b1, b2⟩ := hs.box
  have sub : ((row W I q t).map Prod.snd).toFinset ⊆ Finset.Ioc 0 (W.n : ℤ) := fun y hy => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    have := (row_inside hW hc).2
    exact Finset.mem_Ioc.2 (by omega)
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd, List.length_map, Int.card_Ioc] at c
  omega

/-- **Scores inside the span** are those of the whole file. -/
theorem row_ch (hW : W.Ok B) {x y : Point} (hx : I.a ≤ x.1 ∧ q.dom.r₁ ≤ x.2) (hy : y.1 ≤ I.b ∧ y.2 ≤ q.dom.c₂) (t : ℕ) : score (row W I q t) x y = (PaperText.Below.ch (I.file W t) x y : ℤ) := by
  have inj := (pop_single hW (home I q) t).slotInj
  have e : row W I q t = PaperText.Below.pl ((home I q).pop W t) := (row_eq hW (PaperText.Below.pl_sorted inj) fun c => PaperText.Below.mem_pl).symm
  rw [e, ← PaperText.Below.ch_eq_score inj]
  congr 1
  unfold PaperText.Below.ch
  congr 1
  ext c
  rw [PaperText.Below.mem_btw, PaperText.Below.mem_btw, mem_pop]
  show (c ∈ I.file W t ∧ (I.a < c.1 ∧ c.1 ≤ I.b) ∧ q.dom.r₁ < c.2 ∧ c.2 ≤ q.dom.c₂) ∧ (x.1 < c.1 ∧ x.2 < c.2) ∧ (c.1 ≤ y.1 ∧ c.2 ≤ y.2) ↔ c ∈ I.file W t ∧ (x.1 < c.1 ∧ x.2 < c.2) ∧ (c.1 ≤ y.1 ∧ c.2 ≤ y.2)
  constructor
  · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
  · rintro ⟨a, ⟨b, c⟩, d, e⟩; exact ⟨⟨a, ⟨by omega, by omega⟩, by omega, by omega⟩, ⟨b, c⟩, d, e⟩

/-- **The raw scores of the cell.** -/
theorem row_score (hW : W.Ok B) {x j : ℤ} (h1 : q.dom.r₁ ≤ x) (h2 : j ≤ q.dom.c₂) (t : ℕ) : score (row W I q t) (I.a, x) (I.b, j) = I.score W t x j :=
  score_list (b := q.dom) hW (row_spec hW I q t).1 (fun c => (row_spec hW I q t).2.2 c) h1 h2

/-! ### Between two dates -/

/-- The events that T2 counts are those of the span. -/
theorem seen_own (hs : Site W I N q v) (t : ℕ) : I.seen W q.dom t = ((home I q).own W t (t + 1)).length := by
  obtain ⟨-, b1, b2⟩ := hs.box
  unfold Place.seen Place.own
  rw [List.filter_filter]
  congr 1
  refine List.filter_congr fun e _ => ?_
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  show (q.dom.r₁ < e.c.2 ∧ e.c.2 ≤ q.dom.c₂) ∧ (I.a < e.c.1 ∧ e.c.1 ≤ I.b ∧ I.d < e.c.2 ∧ e.c.2 ≤ I.e) ↔ I.a < e.c.1 ∧ e.c.1 ≤ I.b ∧ q.dom.r₁ < e.c.2 ∧ e.c.2 ≤ q.dom.c₂
  omega

/-- **The points of the span between two dates**: one step for every event on it. -/
theorem row_dates (hW : W.Ok B) (hs : Site W I N q v) {u t : ℕ} (h : u ≤ t) : Dates (evs (I.seen W q.dom) u t) (row W I q u) (row W I q t) := by
  induction t, h using Nat.le_induction with
  | base => obtain ⟨a, b, -⟩ := row_spec hW I q u; rw [show evs (I.seen W q.dom) u u = 0 by simp [evs]]; exact .refl a b
  | succ t h ih =>
    have es : evs (I.seen W q.dom) u (t + 1) = evs (I.seen W q.dom) u t + ((home I q).own W t (t + 1)).length := by
      rw [← seen_own hs]; exact Finset.sum_Ico_succ_top h _
    obtain ⟨a, b, m⟩ := row_spec hW I q t
    obtain ⟨a', b', m'⟩ := row_spec hW I q (t + 1)
    have nd : ∀ {Z : List Point}, Sorted Z → Z.Nodup := fun {Z} h => h.imp fun {a b} (g : a.1 < b.1) e => by rw [e] at g; exact lt_irrefl _ g
    rw [es]
    rcases pop_step hW (home I q) t with ⟨e1, e2⟩ | ⟨e, e1, e2⟩
    · rw [e1, List.length_nil, Nat.add_zero, show row W I q (t + 1) = row W I q t by unfold row; rw [e2]]
      exact ih
    · rw [e1, List.length_singleton]
      split_ifs at e2 with hi
      · refine .came e.c ih a' b' (Logs.sorted_ext a (a'.sublist List.erase_sublist) fun c => ?_)
        rw [(nd a').mem_erase_iff, m, m', e2.2, Finset.mem_insert]
        exact ⟨fun h => ⟨fun k => e2.1 (k ▸ h), Or.inr h⟩, fun h => h.2.resolve_left h.1⟩
      · rw [show row W I q (t + 1) = (row W I q t).erase e.c from Logs.sorted_ext a' (a.sublist List.erase_sublist) fun c => by
          rw [(nd a).mem_erase_iff, m, m', e2.2, Finset.mem_erase]]
        exact .gone e.c ih

end RangeLIS.Curve.Ind.Tall
