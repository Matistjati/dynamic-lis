import RangeLIS.PaperText.FMax

/-!
# The transfer of a slab, and one event

Lemma "transfer" of a section of an earlier version of the text for `T(x,z) = ch((a,x),(b,z))`, and "One point"/"event mask": if a point appears
or disappears, scores change by `0` or `1`, only for pairs with the point between them, and the changed pairs
satisfy condition (mask) (`tr_patch`, from `WaveLIS.point_box`).
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {P : Finset Pt} {u v w c : Pt} {a b x x' z z' s : ℤ}

theorem tr_self : tr P a b x x = 0 := ch_zero fun h => lt_irrefl _ h.2

theorem tr_mono_start (h : x ≤ x') : tr P a b x' z ≤ tr P a b x z := ch_mono_box ⟨le_rfl, h⟩ le_rfl

theorem tr_mono_end (h : z ≤ z') : tr P a b x z ≤ tr P a b x z' := ch_mono_box le_rfl ⟨le_rfl, h⟩

/-- A longer window that can only add points of one height adds at most one to the score. -/
theorem ch_le_add_one {u' v' : Pt} (t : ℤ) (h : ∀ c, u ≺ c → c ≤ v → c.2 ≠ t → u' ≺ c ∧ c ≤ v') :
    ch P u v ≤ ch P u' v' + 1 := by
  obtain ⟨C, hC, hc, e⟩ := exists_len (btw P u v)
  have h1 : C.filter (fun c => c.2 ≠ t) ⊆ btw P u' v' := by
    intro d hd
    rw [mem_filter] at hd
    have := mem_btw.1 (hC hd.1)
    exact mem_btw.2 ⟨this.1, h d this.2.1 this.2.2 hd.2⟩
  have h2 := le_len h1 (hc.subset (filter_subset _ _))
  have h3 : (C.filter fun c => ¬ c.2 ≠ t).card ≤ 1 := by
    rw [card_le_one]
    intro p hp q hq
    simp only [mem_filter, not_not] at hp hq
    by_contra hne
    rcases hc p hp.1 q hq.1 hne with k | k
    · exact absurd k.2 (by rw [hp.2, hq.2]; exact lt_irrefl _)
    · exact absurd k.2 (by rw [hp.2, hq.2]; exact lt_irrefl _)
  have h4 := card_filter_add_card_filter_not (s := C) (fun c => c.2 ≠ t)
  unfold ch at *
  omega

theorem tr_unit_start : tr P a b x z ≤ tr P a b (x + 1) z + 1 :=
  ch_le_add_one (x + 1) fun c h1 h2 h3 => ⟨⟨h1.1, lt_of_le_of_ne (Int.add_one_le_of_lt h1.2) (Ne.symm h3)⟩, h2⟩

theorem tr_unit_end : tr P a b x (z + 1) ≤ tr P a b x z + 1 :=
  ch_le_add_one (z + 1) fun c h1 h2 h3 => ⟨h1, h2.1, Int.lt_add_one_iff.1 (lt_of_le_of_ne h2.2 h3)⟩

/-- (swap)/(crossing) for a transfer. -/
theorem tr_cross (hP : SlotInj P) (hab : a ≤ b) (h1 : x ≤ x') (h2 : x' ≤ z) (h3 : z ≤ z') :
    tr P a b x z' + tr P a b x' z ≤ tr P a b x z + tr P a b x' z' :=
  ch_monge hP (u := (a, x)) (u' := (a, x')) (v := (b, z)) (v' := (b, z')) le_rfl h1 le_rfl h3 ⟨hab, h2⟩
    ⟨hab, h1.trans (h2.trans h3)⟩

/-- Joining at a height inside. -/
theorem ch_tr_join (hP : SlotInj P) (h1 : v.1 ≤ a) (h2 : a ≤ b) (h3 : v.2 ≤ s) (h4 : s ≤ z) :
    ch P v (a, s) + tr P a b s z ≤ ch P v (b, z) := ch_join hP ⟨h1, h3⟩ ⟨h2, h4⟩

theorem ch_tr_split (hP : SlotInj P) (h1 : v.1 ≤ a) (h2 : a ≤ b) (h3 : v.2 ≤ z) :
    ∃ s, v.2 ≤ s ∧ s ≤ z ∧ ch P v (b, z) = ch P v (a, s) + tr P a b s z :=
  ch_split hP (v := (b, z)) ⟨h1.trans h2, h3⟩ a h1 h2

/-- Splitting one score at a height: `T(x,z) ≤ T(x,μ) + T(μ,z)`. -/
theorem tr_le_add {m : ℤ} : tr P a b x z ≤ tr P a b x m + tr P a b m z := by
  obtain ⟨C, hC, hc, e⟩ := exists_len (btw P (a, x) (b, z))
  have h1 : C.filter (fun c => c.2 ≤ m) ⊆ btw P (a, x) (b, m) := by
    intro d hd
    rw [mem_filter] at hd
    have := mem_btw.1 (hC hd.1)
    exact mem_btw.2 ⟨this.1, this.2.1, this.2.2.1, hd.2⟩
  have h2 : C.filter (fun c => ¬ c.2 ≤ m) ⊆ btw P (a, m) (b, z) := by
    intro d hd
    rw [mem_filter, not_le] at hd
    have := mem_btw.1 (hC hd.1)
    exact mem_btw.2 ⟨this.1, ⟨this.2.1.1, hd.2⟩, this.2.2⟩
  have h3 := le_len h1 (hc.subset (filter_subset _ _))
  have h4 := le_len h2 (hc.subset (filter_subset _ _))
  have h5 := card_filter_add_card_filter_not (s := C) (fun c => c.2 ≤ m)
  unfold tr ch at *
  omega

/-! ### One event -/

theorem ch_subset {A B : Finset Pt} (h : A ⊆ B) (u v : Pt) : ch A u v ≤ ch B u v := by
  obtain ⟨C, hC, hc, e⟩ := exists_len (btw A u v)
  unfold ch; rw [← e]
  refine le_len (fun d hd => ?_) hc
  have := mem_btw.1 (hC hd)
  exact mem_btw.2 ⟨h this.1, this.2⟩

/-- A chain that avoids the points that are missing in `A` counts for `A`. -/
theorem ch_le_add_card {A B : Finset Pt} (u v : Pt) : ch B u v ≤ ch A u v + (btw (B \ A) u v).card := by
  obtain ⟨C, hC, hc, e⟩ := exists_len (btw B u v)
  have h1 : C ∩ A ⊆ btw A u v := fun d hd => by
    rw [mem_inter] at hd
    exact mem_btw.2 ⟨hd.2, (mem_btw.1 (hC hd.1)).2⟩
  have h2 : C \ A ⊆ btw (B \ A) u v := fun d hd => by
    rw [mem_sdiff] at hd
    have := mem_btw.1 (hC hd.1)
    exact mem_btw.2 ⟨mem_sdiff.2 ⟨this.1, hd.2⟩, this.2⟩
  have h3 := le_len h1 (hc.subset inter_subset_left)
  have h4 := card_le_card h2
  have h5 := card_inter_add_card_sdiff C A
  unfold ch at *
  omega

theorem ch_erase_le (c u v : Pt) : ch (P.erase c) u v ≤ ch P u v := ch_subset (erase_subset _ _) u v

theorem ch_le_erase (c u v : Pt) : ch P u v ≤ ch (P.erase c) u v + 1 := by
  refine (ch_le_add_card (A := P.erase c) u v).trans ?_
  have : (btw (P \ P.erase c) u v).card ≤ 1 := by
    rw [card_le_one]
    intro p hp q hq
    have h1 := (mem_btw.1 hp).1
    have h2 := (mem_btw.1 hq).1
    simp only [mem_sdiff, mem_erase, not_and, not_imp_not] at h1 h2
    have e1 : p = c := by by_contra h; exact h (h1.2 h1.1)
    have e2 : q = c := by by_contra h; exact h (h2.2 h2.1)
    rw [e1, e2]
  omega

/-- No score changes if the point is not between the two vertices. -/
theorem ch_erase_eq (h : ¬ (u ≺ c ∧ c ≤ v)) : ch (P.erase c) u v = ch P u v := by
  have : btw (P.erase c) u v = btw P u v := by
    ext d
    simp only [mem_btw, mem_erase]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨fun e => h (e ▸ h2), h1⟩, h2⟩
  unfold ch; rw [this]

/-- The library's list without `c` stands for the set without `c`. -/
theorem ch_erase_score (hP : SlotInj P) (c u v : Pt) :
    (ch (P.erase c) u v : ℤ) = WaveLIS.score ((pl P).erase c) u v := by
  have h1 := WaveLIS.sorted_erase (pl_sorted hP) c
  have hnd : (pl P).Nodup := (pl_sorted hP).imp fun {a b} h e => by rw [e] at h; exact lt_irrefl _ h
  have hm : ∀ d, d ∈ (pl P).erase c ↔ d ∈ pl (P.erase c) := fun d => by
    rw [hnd.mem_erase_iff, mem_pl, mem_pl, mem_erase]
  have h2 := pl_sorted (hP.subset (erase_subset c P))
  rw [ch_eq_score (hP.subset (erase_subset _ _))]
  apply le_antisymm
  · obtain ⟨C, hC, e⟩ := WaveLIS.realize h2 u v
    rw [e]; exact WaveLIS.fits_le h1 ⟨hC.1, fun d hd => ⟨(hm d).2 (hC.2 d hd).1, (hC.2 d hd).2⟩⟩
  · obtain ⟨C, hC, e⟩ := WaveLIS.realize h1 u v
    rw [e]; exact WaveLIS.fits_le h2 ⟨hC.1, fun d hd => ⟨(hm d).1 (hC.2 d hd).1, (hC.2 d hd).2⟩⟩

/-- Condition (mask), for the scores of a transfer: with two changed pairs, one south-east of the other, all pairs
between them change. -/
theorem tr_patch (hP : SlotInj P) (hs : x ≤ x') (hz : z ≤ z')
    (h1 : tr (P.erase c) a b x z < tr P a b x z) (h2 : tr (P.erase c) a b x' z' < tr P a b x' z')
    {t y : ℤ} (t1 : x ≤ t) (t2 : t ≤ x') (y1 : z ≤ y) (y2 : y ≤ z') :
    tr (P.erase c) a b t y < tr P a b t y := by
  have e : ∀ u v : Pt, ch (P.erase c) u v < ch P u v ↔ WaveLIS.Changed (pl P) c u v := fun u v => by
    unfold WaveLIS.Changed
    rw [← ch_eq_score hP, ← ch_erase_score hP]; exact Int.ofNat_lt.symm
  have _ := hs; have _ := hz
  rw [tr, tr, e] at h1 h2 ⊢
  exact WaveLIS.point_box (pl_sorted hP) h1 h2 ⟨le_rfl, t1⟩ ⟨le_rfl, t2⟩ ⟨le_rfl, y1⟩ ⟨le_rfl, y2⟩

/-! ### The states of an event -/

theorem Ev.app_ins {e : Ev} (h : e.ins = true) (P : Finset Pt) : e.app P = insert e.c P := by simp [Ev.app, h]
theorem Ev.app_del {e : Ev} (h : e.ins = false) (P : Finset Pt) : e.app P = P.erase e.c := by simp [Ev.app, h]

theorem Ev.lo_eq (e : Ev) (P : Finset Pt) : e.lo P = (e.hi P).erase e.c := by
  simp only [Ev.lo, Ev.hi, erase_insert_eq_erase]

/-- If the point appears, the state before is the lower one and the state after is the higher one; if it disappears,
it is the other way round. -/
theorem Ev.states {e : Ev} {P : Finset Pt} (h : e.Ok P) :
    (e.ins = true ∧ P = e.lo P ∧ e.app P = e.hi P) ∨ (e.ins = false ∧ P = e.hi P ∧ e.app P = e.lo P) := by
  unfold Ev.Ok at h
  cases hi : e.ins
  · right
    rw [hi] at h
    exact ⟨rfl, (insert_eq_of_mem (by simpa using h)).symm, Ev.app_del hi P⟩
  · left
    rw [hi] at h
    simp only [ite_true] at h
    exact ⟨rfl, (erase_eq_of_notMem h.1).symm, Ev.app_ins hi P⟩

theorem Ev.one_hi {e : Ev} {P : Finset Pt} (hP : OneEach P) (h : e.Ok P) : OneEach (e.hi P) := by
  rcases Ev.states h with ⟨hi, -, -⟩ | ⟨-, h1, -⟩
  · unfold Ev.Ok at h; rw [hi] at h; exact h.2
  · rw [← h1]; exact hP

theorem Ev.one_lo {e : Ev} {P : Finset Pt} (hP : OneEach P) : OneEach (e.lo P) := hP.subset (erase_subset _ _)

theorem Ev.one_app {e : Ev} {P : Finset Pt} (hP : OneEach P) (h : e.Ok P) : OneEach (e.app P) := by
  rcases Ev.states h with ⟨-, -, h1⟩ | ⟨-, -, h1⟩ <;> rw [h1]
  · exact Ev.one_hi hP h
  · exact Ev.one_lo hP

theorem OkRun.one : ∀ {es : List Ev} {P : Finset Pt}, OneEach P → OkRun P es → OneEach (runEv P es)
  | [], _, hP, _ => hP
  | e :: es, P, hP, h => OkRun.one (es := es) (Ev.one_app hP h.1) h.2

end RangeLIS.PaperText.Below
