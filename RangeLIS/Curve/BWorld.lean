import RangeLIS.Curve.BLogSpec
import RangeLIS.Curve.CLife
import RangeLIS.PaperText.FLibGrid

/-!
# B4, the bridge to the true history: the points and the events of a small triangle

**Paper:** `lem:small`, `lem:small-lists`.

`listOf W J s`: the points of the place `J` at the date `s` by slots; `actOn W J s`: its event between the dates `s` and `s + 1`, if there is one.
**`story_of`**: this is a `Story`.  `evs_all`, `evT_seen`: the events of the story are those of the place, and those on a span are `Place.seen`.  `story_score`: the scores are those of the file.  `dated_succ`: the list of dated events, one date after the other.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Finset
open RangeLIS.BelowHalf (strip)
open RangeLIS.BelowHalf.Piece (Turns)
open RangeLIS.PaperText.Below (Ev OneEach OkRun ptsAt evsAt ptsAt_run pl mem_pl pl_sorted pl_length pl_nodup strip_tr tr ch btw mem_btw btw_btw tr_box)
open Ind (Truth)

variable {W : Truth} {J : Ind.Place} {B : ℕ} {q : Site} {s₀ now : ℕ}

/-- **The points by slots.** -/
noncomputable def listOf (W : Truth) (J : Ind.Place) (s : ℕ) : List WaveLIS.Point := pl (J.pop W s)

/-- **The event between `s` and `s + 1`.** -/
def actOn (W : Truth) (J : Ind.Place) (s : ℕ) : Act := ((J.own W s (s + 1)).head?).map fun e => (e.ins, e.c)

theorem mem_listOf {s : ℕ} {c : WaveLIS.Point} : c ∈ listOf W J s ↔ c ∈ J.file W s ∧ (J.a < c.1 ∧ c.1 ≤ J.b) ∧ J.d < c.2 ∧ c.2 ≤ J.e := by
  unfold listOf Ind.Place.pop
  rw [mem_pl, mem_filter]

theorem listOf_nodup (W : Truth) (J : Ind.Place) (s : ℕ) : (listOf W J s).Nodup := pl_nodup _

theorem file_each (hW : W.Ok B) (J : Ind.Place) (s : ℕ) : OneEach (J.file W s) := (ptsAt_run hW.run hW.one J.g (le_refl s)).1

theorem pop_each (hW : W.Ok B) (J : Ind.Place) (s : ℕ) : OneEach (J.pop W s) := (file_each hW J s).subset (filter_subset _ _)

theorem listOf_sorted (hW : W.Ok B) (J : Ind.Place) (s : ℕ) : WaveLIS.Sorted (listOf W J s) := pl_sorted (pop_each hW J s).slotInj

/-- **At most one event of the file between two dates.** -/
theorem one_event (hW : W.Ok B) (J : Ind.Place) (s : ℕ) : (evsAt W.X W.n W.es J.g s (s + 1) = [] ∧ J.file W (s + 1) = J.file W s) ∨
    ∃ e, evsAt W.X W.n W.es J.g s (s + 1) = [e] ∧ e.Ok (J.file W s) ∧ J.file W (s + 1) = e.app (J.file W s) := by
  obtain ⟨-, h2, h3⟩ := ptsAt_run hW.run hW.one J.g (Nat.le_succ s)
  have len : (evsAt W.X W.n W.es J.g s (s + 1)).length ≤ 1 := by
    unfold evsAt; split_ifs <;> simp only [List.length_map, List.length_drop, List.length_take] <;> omega
  change (_ ∧ ptsAt _ _ _ _ _ _ = ptsAt _ _ _ _ _ _) ∨ _
  rw [h3]
  match h : evsAt W.X W.n W.es J.g s (s + 1), len with
  | [], _ => exact .inl ⟨rfl, rfl⟩
  | [e], _ => rw [h] at h2; exact .inr ⟨e, rfl, h2.1, h3.trans (by rw [h]; rfl)⟩
  | _ :: _ :: _, len => simp only [List.length_cons] at len; omega

/-- What happens to the place between two dates. -/
theorem one_own (hW : W.Ok B) (J : Ind.Place) (s : ℕ) : (J.own W s (s + 1) = [] ∧ listOf W J (s + 1) = listOf W J s) ∨
    ∃ e, J.own W s (s + 1) = [e] ∧ e.InBox J.a J.b J.d J.e ∧ Turns e.ins e.c (listOf W J s) (listOf W J (s + 1)) := by
  have so := listOf_sorted hW J
  rcases one_event hW J s with ⟨h1, h2⟩ | ⟨e, h1, h2, h3⟩
  · exact .inl ⟨by unfold Ind.Place.own; rw [h1]; rfl, by unfold listOf Ind.Place.pop; rw [h2]⟩
  · by_cases hb : e.InBox J.a J.b J.d J.e
    · refine .inr ⟨e, by unfold Ind.Place.own; rw [h1, List.filter_singleton, decide_eq_true hb]; rfl, hb, ?_⟩
      have hb' : (J.a < e.c.1 ∧ e.c.1 ≤ J.b) ∧ J.d < e.c.2 ∧ e.c.2 ≤ J.e := by unfold Ev.InBox at hb; tauto
      unfold Turns
      cases hi : e.ins with
      | true =>
        have ap : J.file W (s + 1) = insert e.c (J.file W s) := by rw [h3]; unfold Ev.app; rw [hi, if_pos rfl]
        have new : e.c ∉ J.file W s := by unfold Ev.Ok at h2; rw [hi, if_pos rfl] at h2; exact h2.1
        have k : e.c ∈ listOf W J (s + 1) := mem_listOf.2 ⟨by rw [ap]; exact mem_insert_self _ _, hb'⟩
        rw [if_pos rfl]
        refine ⟨k, PaperText.Below.sorted_ext (so s) ((so (s + 1)).sublist List.erase_sublist) fun y => ?_⟩
        rw [(listOf_nodup W J (s + 1)).mem_erase_iff, mem_listOf, mem_listOf, ap, mem_insert]
        constructor
        · rintro ⟨a, b⟩; exact ⟨fun h => new (h ▸ a), .inr a, b⟩
        · rintro ⟨a, b, c⟩; exact ⟨b.resolve_left a, c⟩
      | false =>
        have ap : J.file W (s + 1) = (J.file W s).erase e.c := by rw [h3]; unfold Ev.app; rw [hi, if_neg Bool.false_ne_true]
        have old : e.c ∈ J.file W s := by unfold Ev.Ok at h2; rw [hi, if_neg Bool.false_ne_true] at h2; exact h2
        rw [if_neg Bool.false_ne_true]
        refine ⟨mem_listOf.2 ⟨old, hb'⟩, PaperText.Below.sorted_ext (so (s + 1)) ((so s).sublist List.erase_sublist) fun y => ?_⟩
        rw [(listOf_nodup W J s).mem_erase_iff, mem_listOf, mem_listOf, ap, mem_erase]
        tauto
    · refine .inl ⟨by unfold Ind.Place.own; rw [h1, List.filter_singleton, decide_eq_false hb]; rfl, PaperText.Below.sorted_ext (so _) (so _) fun y => ?_⟩
      rw [mem_listOf, mem_listOf, h3]
      refine and_congr_left fun hy => ?_
      have ne : y ≠ e.c := fun h => hb (by unfold Ev.InBox; rw [← h]; tauto)
      unfold Ev.app
      split_ifs
      · rw [mem_insert]; exact or_iff_right ne
      · rw [mem_erase]; exact and_iff_right ne

theorem act_none (hW : W.Ok B) {s : ℕ} : actOn W J s = none ↔ J.own W s (s + 1) = [] := by
  unfold actOn; rw [Option.map_eq_none_iff, List.head?_eq_none_iff]

/-- The number of points. -/
theorem listOf_length (hW : W.Ok B) (hJ : J.Ok W) (s : ℕ) : (listOf W J s).length ≤ W.X := by
  unfold listOf
  rw [pl_length]
  have h : ((J.pop W s).image Prod.fst).card = (J.pop W s).card := card_image_of_injOn fun c hc d hd e => (pop_each hW J s).slotInj c hc d hd e
  have h' : (J.pop W s).image Prod.fst ⊆ Finset.Ioc J.a J.b := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    exact Finset.mem_Ioc.2 (mem_filter.1 hc).2.1
  have := card_le_card h'
  rw [Int.card_Ioc] at this
  have := hJ.slab
  omega

/-- The site belongs to the place. -/
structure SiteOf (q : Site) (W : Truth) (J : Ind.Place) : Prop where
  slab : q.a = J.a ∧ q.b = J.b
  labels : q.d = J.d ∧ q.e = J.e
  size : W.X ≤ q.n

/-- **The place as a story.** -/
theorem story_of (hW : W.Ok B) (hJ : J.Ok W) (hq : SiteOf q W J) (h : s₀ ≤ now) : Story q (listOf W J) (actOn W J) s₀ now where
  span := h
  pts s _ _ := by
    refine ⟨⟨listOf_sorted hW J s, ?_, fun c hc => ?_⟩, (listOf_length hW hJ s).trans hq.size⟩
    · refine (List.nodup_map_iff_inj_on (pl_nodup _)).2 fun c hc d hd e => ?_
      exact pop_each hW J s c (mem_pl.1 hc) d (mem_pl.1 hd) (.inr e)
    · rw [hq.slab.1, hq.slab.2, hq.labels.1, hq.labels.2]; exact (mem_listOf.1 hc).2
  turn s _ _ := by
    rcases one_own hW J s with ⟨a, b⟩ | ⟨e, a, -, c⟩
    · rw [(act_none hW).2 a]; exact b
    · have : actOn W J s = some (e.ins, e.c) := by unfold actOn; rw [a]; rfl
      rw [this]; exact c

/-! ### Counting -/

theorem evAll_own (hW : W.Ok B) (s : ℕ) : evAll (actOn W J) s = (J.own W s (s + 1)).length := by
  rcases one_own hW J s with ⟨a, -⟩ | ⟨e, a, -⟩ <;> unfold evAll actOn <;> rw [a] <;> rfl

theorem evs_own (hW : W.Ok B) {u : ℕ} : ∀ {t : ℕ}, u ≤ t → evs (evAll (actOn W J)) u t = (J.own W u t).length := by
  intro t h
  induction t, h using Nat.le_induction with
  | base =>
    have : (W.es.take u).drop u = [] := List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    rw [evs_self]; unfold Ind.Place.own evsAt; split_ifs <;> simp [this]
  | succ t h ih => rw [evs_succ _ h, ih, evAll_own hW, Ind.Place.own_split h (Nat.le_succ t), List.length_append]

/-- **The clock.** -/
theorem evs_all (hW : W.Ok B) {t : ℕ} (h : J.D₀ ≤ t) : evs (evAll (actOn W J)) J.D₀ t = J.loc W t := evs_own hW h

/-- **The events on a span** `t` inside the place `J`, which is `I` with fewer labels. -/
theorem evT_seen (hW : W.Ok B) {I : Ind.Place} (h : J.g = I.g ∧ J.a = I.a ∧ J.b = I.b) (hd : I.d ≤ J.d ∧ J.e ≤ I.e) {t : BelowHalf.Term} (ht : J.d ≤ t.l ∧ t.w ≤ J.e) (s : ℕ) :
    evT t (actOn W J) s = I.seen W (boxOf t) s := by
  have e : ((I.own W s (s + 1)).filter fun v => decide ((boxOf t).Sees v.c.2)) = (J.own W s (s + 1)).filter fun v => decide ((boxOf t).Sees v.c.2) := by
    unfold Ind.Place.own
    rw [List.filter_filter, List.filter_filter, h.1]
    refine List.filter_congr fun v _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    unfold Ev.InBox Box.Sees boxOf
    simp only
    rw [h.2.1, h.2.2]
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
  unfold Ind.Place.seen
  rw [e]
  rcases one_own hW J s with ⟨a, -⟩ | ⟨v, a, -⟩ <;> unfold evT actOn <;> rw [a]
  · rfl
  · rw [List.filter_singleton]
    change (if t.Sees v.c.2 then 1 else 0) = _
    by_cases g : t.Sees v.c.2
    · rw [if_pos g, decide_eq_true (show (boxOf t).Sees v.c.2 from g)]; rfl
    · rw [if_neg g, decide_eq_false (show ¬ (boxOf t).Sees v.c.2 from g)]; rfl

/-- **One date more** in the list of dated events. -/
theorem dated_succ {u t : ℕ} (h : u ≤ t) : J.dated W u (t + 1) = J.dated W u t ++ (J.own W t (t + 1)).map fun v => (t + 1, v) := by
  unfold Ind.Place.dated
  have e : List.range' (u + 1) (t + 1 - u) = List.range' (u + 1) (t - u) ++ [t + 1] := by
    rw [show t + 1 - u = (t - u) + 1 by omega, List.range'_concat]
    congr 2; omega
  rw [e, List.flatMap_append]
  simp

theorem dated_self (u : ℕ) : J.dated W u u = [] := by unfold Ind.Place.dated; rw [Nat.sub_self]; rfl

/-! ### Scores -/

theorem pop_btw (s : ℕ) : J.pop W s = btw (J.file W s) (J.a, J.d) (J.b, J.e) := by
  ext c
  rw [mem_btw]
  unfold Ind.Place.pop
  rw [mem_filter]
  exact and_congr_right fun _ => ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

theorem ch_box {P : Finset PaperText.Below.Pt} {u v u' v' : PaperText.Below.Pt} (h1 : u ≤ u') (h2 : v' ≤ v) : ch (btw P u v) u' v' = ch P u' v' := by
  unfold ch; rw [btw_btw h1 h2]

/-- **The scores of the story** are the raw scores of the file. -/
theorem strip_list (hW : W.Ok B) (s : ℕ) {x j : ℤ} (h1 : J.d ≤ x) (h2 : j ≤ J.e) : strip (listOf W J s) J.a J.b x j = J.score W s x j := by
  unfold listOf
  rw [strip_tr (pop_each hW J s).slotInj, pop_btw]
  exact congrArg _ (tr_box h1 h2)

theorem story_score (hW : W.Ok B) (hq : SiteOf q W J) (s : ℕ) {x j : ℤ} (h1 : J.d ≤ x) (h2 : x ≤ j) (h3 : j ≤ J.e) : Story.T q (listOf W J) s x j = J.score W s x j := by
  unfold Story.T trans
  rw [if_pos h2, hq.slab.1, hq.slab.2]
  exact strip_list hW s h1 h3

end RangeLIS.Curve.Little
