import RangeLIS.Curve.CInvD
import RangeLIS.Curve.OScript

/-!
# The invariant, fifth part: the events of a place and their dates

**Paper:** `thm:levels`.

`event_get`: the event number `m + 1` of the place with its date; `dated_step`: the events until this date; `sub_dated`: those that a box sees.  `pop_recs`, `pts_le`: the points at a date are among the records.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open RangeLIS.PaperText.Below (Ev bits OneEach ptsAt_run)
open Place (own_split own_one own_self loc_add loc_mono loc_birth date_spec date_le date_mono date_birth dated_succ dated_birth)

variable {W : Truth} {I : Place} {u v t m now B : ℕ}

theorem dated_append (h : u ≤ v) (h' : v ≤ t) : I.dated W u t = I.dated W u v ++ I.dated W v t := by
  induction t, h' using Nat.le_induction with
  | base => rw [dated_birth, List.append_nil]
  | succ t h' ih => rw [dated_succ I (h.trans h'), dated_succ I h', ih, List.append_assoc]

theorem dated_length (h : u ≤ t) : (I.dated W u t).length = (I.own W u t).length := by
  induction t, h using Nat.le_induction with
  | base => rw [dated_birth, own_self]; rfl
  | succ t h ih => rw [dated_succ I h, own_split h (Nat.le_succ t), List.length_append, List.length_append, ih, List.length_map]

/-- **The event number `m + 1`** and its date. -/
theorem event_get (h : I.D₀ ≤ now) {x : ℕ × Ev} (hx : (I.dated W I.D₀ now)[m]? = some x) :
    (I.D₀ < x.1 ∧ x.1 ≤ now) ∧ I.own W (x.1 - 1) x.1 = [x.2] ∧ I.loc W (x.1 - 1) = m := by
  induction now, h using Nat.le_induction with
  | base => rw [dated_birth] at hx; simp at hx
  | succ now h ih =>
    rw [dated_succ I h, List.getElem?_append] at hx
    split_ifs at hx with c
    · obtain ⟨⟨a1, a2⟩, a3⟩ := ih hx; exact ⟨⟨a1, a2.trans (Nat.le_succ _)⟩, a3⟩
    · rw [List.getElem?_map] at hx
      obtain ⟨y, y1, rfl⟩ := Option.map_eq_some_iff.1 hx
      have l1 := own_one (W := W) (I := I) now
      obtain ⟨y2, -⟩ := List.getElem?_eq_some_iff.1 y1
      have z : m - (I.dated W I.D₀ now).length = 0 := by omega
      rw [z] at y1
      rw [dated_length h] at c z
      refine ⟨⟨by show _ < now + 1; omega, le_rfl⟩, ?_, by show I.loc W now = m; unfold Place.loc; omega⟩
      show I.own W now (now + 1) = [y]
      match ho : I.own W now (now + 1), l1 with
      | [], _ => rw [ho] at y1; simp at y1
      | [z'], _ => rw [ho] at y1; simp at y1; rw [y1]

theorem event_loc (h : I.D₀ ≤ now) {x : ℕ × Ev} (hx : (I.dated W I.D₀ now)[m]? = some x) : I.loc W x.1 = m + 1 ∧ I.date W (m + 1) = x.1 ∧ I.date W m ≤ x.1 - 1 := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := event_get h hx
  have l : I.loc W x.1 = m + 1 := by rw [loc_add (show I.D₀ ≤ x.1 - 1 by omega) (Nat.sub_le _ _), a3, a4]; rfl
  refine ⟨l, le_antisymm (date_le (by omega) l.ge) ?_, date_le (by omega) a4.ge⟩
  by_contra c
  obtain ⟨b1, b2, b3⟩ := date_spec (W := W) (I := I) (show I.D₀ ≤ x.1 by omega) l.ge
  have := loc_mono (W := W) b1 (show I.date W (m + 1) ≤ x.1 - 1 by omega)
  omega

/-- No events between two dates with the same clock reading. -/
theorem dated_flat (h1 : I.D₀ ≤ v) (h2 : v ≤ t) (h : I.loc W v = I.loc W t) (h3 : u ≤ v) : I.dated W u t = I.dated W u v := by
  have e : (I.dated W v t).length = 0 := by rw [dated_length h2]; have := loc_add (W := W) h1 h2; omega
  rw [dated_append h3 h2, List.length_eq_zero_iff.1 e, List.append_nil]

/-- **The events until the next event.** -/
theorem dated_step (h : I.D₀ ≤ now) {x : ℕ × Ev} (hx : (I.dated W I.D₀ now)[m]? = some x) (hu : u ≤ I.date W m) : I.dated W u x.1 = I.dated W u (I.date W m) ++ [x] := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := event_get h hx
  obtain ⟨-, -, b3⟩ := event_loc h hx
  have a0 : I.D₀ ≤ x.1 - 1 := by omega
  obtain ⟨c1, -, c3⟩ := date_spec (W := W) (I := I) a0 a4.ge
  rw [← dated_flat c1 b3 (c3.trans a4.symm) hu]
  have := dated_succ (W := W) I (hu.trans b3)
  rw [show x.1 - 1 + 1 = x.1 by omega, a3] at this
  exact this

theorem dated_len (h : I.D₀ ≤ now) : (I.dated W I.D₀ now).length = I.loc W now := dated_length h

/-! ### What a box sees -/

theorem sub_own {b : Box} (hb : I.d ≤ b.r₁ ∧ b.c₂ ≤ I.e) (w : ℕ) : (I.sub b w).own W u t = (I.own W u t).filter fun v => decide (b.Sees v.c.2) := by
  unfold Place.own
  rw [List.filter_filter]
  refine List.filter_congr fun v _ => ?_
  rw [← Bool.decide_and, decide_eq_decide]
  unfold Ev.InBox Box.Sees Place.sub
  dsimp only
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h3, h4⟩, h1, h2, by omega, by omega⟩
  · rintro ⟨⟨h3, h4⟩, h1, h2, -, -⟩; exact ⟨h1, h2, h3, h4⟩

theorem sub_dated {b : Box} (hb : I.d ≤ b.r₁ ∧ b.c₂ ≤ I.e) (w : ℕ) (h : u ≤ t) : (I.sub b w).dated W u t = heard b (I.dated W u t) := by
  induction t, h using Nat.le_induction with
  | base => rw [dated_birth, dated_birth]; rfl
  | succ t h ih =>
    rw [dated_succ _ h, dated_succ _ h, ih, sub_own hb]
    unfold heard
    rw [List.filter_append, List.filter_map]; rfl

theorem heard_heard {b b' : Box} (h : ∀ y, b'.Sees y → b.Sees y) (L : List (ℕ × Ev)) : heard b' (heard b L) = heard b' L := by
  unfold heard
  rw [List.filter_filter]
  refine List.filter_congr fun v _ => ?_
  by_cases hv : b'.Sees v.2.c.2
  · simp [hv, h _ hv]
  · simp [hv]

/-! ### Records -/

theorem mem_runEv : ∀ (es : List Ev) (P : Finset RangeLIS.PaperText.Below.Pt) {c : RangeLIS.PaperText.Below.Pt}, c ∈ RangeLIS.PaperText.Below.runEv P es → c ∈ P ∨ ∃ e ∈ es, e.c = c
  | [], _, _, h => .inl h
  | e :: es, P, c, h => by
    rcases mem_runEv es (e.app P) h with h1 | ⟨e', h1, h2⟩
    · unfold Ev.app at h1
      split_ifs at h1
      · rcases Finset.mem_insert.1 h1 with rfl | h1
        · exact .inr ⟨e, List.mem_cons_self, rfl⟩
        · exact .inl h1
      · exact .inl (Finset.mem_of_mem_erase h1)
    · exact .inr ⟨e', List.mem_cons_of_mem _ h1, h2⟩

/-- The records at the date `t`. -/
theorem recs_at (h1 : I.D₀ ≤ t) (h2 : t ≤ now) : I.recs W now (I.loc W t) = (I.pop W I.D₀).image Prod.snd ∪ ((I.own W I.D₀ t).map fun v => v.c.2).toFinset := by
  unfold Place.recs
  rw [own_split h1 h2]
  show _ ∪ (((I.own W I.D₀ t ++ _).take (I.own W I.D₀ t).length).map _).toFinset = _
  rw [List.take_left]

/-- **The heights of the points are records.** -/
theorem pop_recs (hW : W.Ok B) (h1 : I.D₀ ≤ t) (h2 : t ≤ now) {c : RangeLIS.PaperText.Below.Pt} (hc : c ∈ I.pop W t) : c.2 ∈ I.recs W now (I.loc W t) := by
  rw [recs_at h1 h2, Finset.mem_union]
  obtain ⟨c1, c2, c3⟩ := Finset.mem_filter.1 hc
  have r := (ptsAt_run (X := W.X) (n := W.n) hW.run hW.one I.g h1).2.2
  unfold Place.file at c1
  rw [r] at c1
  rcases mem_runEv _ _ c1 with h | ⟨e, e1, e2⟩
  · exact .inl (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨h, c2, c3⟩))
  · right
    rw [List.mem_toFinset]
    refine List.mem_map.2 ⟨e, List.mem_filter.2 ⟨e1, ?_⟩, by rw [e2]⟩
    rw [decide_eq_true_eq]; unfold Ev.InBox; rw [e2]; exact ⟨c2.1, c2.2, c3.1, c3.2⟩

theorem recs_card (h1 : I.D₀ ≤ t) (h2 : t ≤ now) : (I.recs W now (I.loc W t)).card ≤ I.cap W t := by
  rw [recs_at h1 h2]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ((List.toFinset_card_le _).trans ?_))
  rw [List.length_map]; rfl

theorem sub_pop {b : Box} (hb : I.d ≤ b.r₁ ∧ b.c₂ ≤ I.e) (w t : ℕ) {c : RangeLIS.PaperText.Below.Pt} : c ∈ (I.sub b w).pop W t ↔ c ∈ I.pop W t ∧ b.Sees c.2 := by
  unfold Place.pop
  rw [Finset.mem_filter, Finset.mem_filter]
  show (c ∈ I.file W t ∧ (I.a < c.1 ∧ c.1 ≤ I.b) ∧ b.r₁ < c.2 ∧ c.2 ≤ b.c₂) ↔ _
  unfold Box.Sees
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, by omega, by omega⟩, h3, h4⟩
  · rintro ⟨⟨h1, h2, -⟩, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩

/-- **At most as many points as records.** -/
theorem pts_le (hW : W.Ok B) (h1 : I.D₀ ≤ t) (h2 : t ≤ now) {b : Box} (hb : I.d ≤ b.r₁ ∧ b.c₂ ≤ I.e) {w : ℕ} {Z : List RangeLIS.PaperText.Below.Pt} (hZ : (∀ c, c ∈ Z ↔ c ∈ (I.sub b w).pop W t) ∧ Z.Pairwise fun c c' => c.1 < c'.1) :
    Z.length ≤ held (I.recs W now (I.loc W t)) b := by
  have one := (ptsAt_run (X := W.X) (n := W.n) hW.run hW.one I.g (le_refl t)).1
  have nd : (Z.map Prod.snd).Nodup := by
    rw [List.nodup_map_iff_inj_on (hZ.2.imp fun {a b} hab e => by rw [e] at hab; exact lt_irrefl _ hab)]
    intro x hx y hy e
    have x1 := ((sub_pop hb w t).1 ((hZ.1 x).1 hx)).1
    have y1 := ((sub_pop hb w t).1 ((hZ.1 y).1 hy)).1
    exact one x (Finset.mem_filter.1 x1).1 y (Finset.mem_filter.1 y1).1 (.inr e)
  rw [← List.length_map (f := Prod.snd), ← List.toFinset_card_of_nodup nd]
  refine Finset.card_le_card fun y hy => ?_
  obtain ⟨c, c1, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
  obtain ⟨c2, c3⟩ := (sub_pop hb w t).1 ((hZ.1 c).1 c1)
  exact Finset.mem_filter.2 ⟨pop_recs hW h1 h2 c2, c3⟩

end RangeLIS.Curve.Ind.Comp
