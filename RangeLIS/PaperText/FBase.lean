import RangeLIS.PaperText.FDefs
import DynLIS.Cube.WaveGrid

/-!
# Scores of the text and scores of the library

`ch P u v` of the text (longest chain in a finite set of points) is `WaveLIS.score` of the list of the points,
sorted by slot (`ch_eq_score`).  The library allows any integer coordinates, so no doubled grid is needed here.
From this follow the facts of a section of an earlier version of the text and a section of an earlier version of the text that the sections of this part use: scores can be
joined and split at a slot, unit steps, the Monge property, and what one point does.
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {P : Finset Pt} {u v w c : Pt}

theorem mem_btw : c ∈ btw P u v ↔ c ∈ P ∧ u ≺ c ∧ c ≤ v := by simp [btw]

theorem le_len {A C : Finset Pt} (h : C ⊆ A) (hC : IsCh C) : C.card ≤ len A :=
  Finset.le_sup (f := Finset.card) (by simp [h, hC])

theorem exists_len (A : Finset Pt) : ∃ C ⊆ A, IsCh C ∧ C.card = len A := by
  have hne : (A.powerset.filter IsCh).Nonempty := ⟨∅, by simp [IsCh]⟩
  obtain ⟨C, hC, e⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [mem_filter, mem_powerset] at hC
  exact ⟨C, hC.1, hC.2, e.symm⟩

theorem IsCh.subset {C D : Finset Pt} (h : IsCh D) (s : C ⊆ D) : IsCh C :=
  fun c hc d hd => h c (s hc) d (s hd)

/-- The points as a list, sorted by slot. -/
noncomputable def pl (P : Finset Pt) : List Pt := ((P.map toLex.toEmbedding).sort (· ≤ ·)).map ofLex

theorem mem_pl : c ∈ pl P ↔ c ∈ P := by
  simp [pl]

/-- A set in which every slot has at most one point. -/
def SlotInj (P : Finset Pt) : Prop := ∀ c ∈ P, ∀ c' ∈ P, c.1 = c'.1 → c = c'

theorem OneEach.slotInj (h : OneEach P) : SlotInj P := fun c hc c' hc' e => h c hc c' hc' (.inl e)

theorem SlotInj.subset {A : Finset Pt} (h : SlotInj P) (s : A ⊆ P) : SlotInj A :=
  fun c hc d hd => h c (s hc) d (s hd)

theorem OneEach.subset {A : Finset Pt} (h : OneEach P) (s : A ⊆ P) : OneEach A :=
  fun c hc d hd => h c (s hc) d (s hd)

theorem pl_sorted (h : SlotInj P) : WaveLIS.Sorted (pl P) := by
  unfold pl WaveLIS.Sorted
  rw [List.pairwise_map]
  have h1 := ((P.map toLex.toEmbedding).sortedLT_sort).pairwise
  refine h1.imp_of_mem ?_
  intro a b ha hb hab
  have ha' : ofLex a ∈ P := by simpa using ha
  have hb' : ofLex b ∈ P := by simpa using hb
  rcases Prod.Lex.lt_iff.1 hab with h2 | ⟨h2, h3⟩
  · exact h2
  · exact absurd (h _ ha' _ hb' h2) (fun e => by rw [e] at h3; exact lt_irrefl _ h3)

theorem IsCh.slotInj {C : Finset Pt} (h : IsCh C) : SlotInj C := by
  intro c hc d hd e
  by_contra hne
  rcases h c hc d hd hne with h1 | h1
  · exact absurd e h1.1.ne
  · exact absurd e h1.1.ne'

theorem ch_eq_score (hP : SlotInj P) (u v : Pt) : (ch P u v : ℤ) = WaveLIS.score (pl P) u v := by
  apply le_antisymm
  · obtain ⟨C, hC, hc, e⟩ := exists_len (btw P u v)
    have hs := pl_sorted hc.slotInj
    have key : WaveLIS.Fits (pl P) u v (pl C) := by
      refine ⟨hs.imp_of_mem ?_, ?_⟩
      · intro a b ha hb hab
        rcases hc a (mem_pl.1 ha) b (mem_pl.1 hb) (fun e => by rw [e] at hab; exact lt_irrefl _ hab) with h | h
        · exact h
        · exact absurd h.1 (not_lt.2 hab.le)
      · intro z hz
        have := mem_btw.1 (hC (mem_pl.1 hz))
        exact ⟨mem_pl.2 this.1, this.2.1, this.2.2⟩
    have := WaveLIS.fits_le (pl_sorted hP) key
    have hl : (pl C).length = C.card := by simp [pl]
    rw [hl] at this
    unfold ch; rw [← e]; exact this
  · obtain ⟨C, hC, e⟩ := WaveLIS.realize (pl_sorted hP) u v
    rw [e]
    have hnd : C.Nodup := hC.1.imp fun {a b} (h : DynLIS.Dom a b) e => by
      rw [e] at h; exact lt_irrefl _ h.1
    have h1 : IsCh C.toFinset := by
      intro a ha b hb hab
      simp only [List.mem_toFinset] at ha hb
      have := List.Pairwise.forall_of_forall_of_flip (R := fun a b : Pt => a = b ∨ a ≺ b ∨ b ≺ a)
        (fun _ _ => Or.inl rfl) (hC.1.imp fun h => .inr (.inl h)) (hC.1.imp fun h => .inr (.inr h)) ha hb
      exact this.resolve_left hab
    have h2 : C.toFinset ⊆ btw P u v := fun a ha => by
      have := hC.2 a (List.mem_toFinset.1 ha)
      exact mem_btw.2 ⟨mem_pl.1 this.1, this.2.1, this.2.2⟩
    have := le_len h2 h1
    rw [List.toFinset_card_of_nodup hnd] at this
    exact_mod_cast this

/-! ### Joining and splitting -/

theorem ch_mono_box {u' v' : Pt} (hu : u ≤ u') (hv : v' ≤ v) : ch P u' v' ≤ ch P u v := by
  obtain ⟨C, hC, hc, e⟩ := exists_len (btw P u' v')
  unfold ch; rw [← e]
  refine le_len (fun a ha => ?_) hc
  have := mem_btw.1 (hC ha)
  exact mem_btw.2 ⟨this.1, ⟨lt_of_le_of_lt hu.1 this.2.1.1, lt_of_le_of_lt hu.2 this.2.1.2⟩, this.2.2.trans hv⟩

theorem ch_join (hP : SlotInj P) (h1 : u ≤ w) (h2 : w ≤ v) : ch P u w + ch P w v ≤ ch P u v := by
  have := WaveLIS.score_join (pl_sorted hP) h1 h2
  rw [← ch_eq_score hP, ← ch_eq_score hP, ← ch_eq_score hP] at this
  exact_mod_cast this

/-- A score is split at any slot `x` between its two ends. -/
theorem ch_split (hP : SlotInj P) (h : u ≤ v) (x : ℤ) (h1 : u.1 ≤ x) (h2 : x ≤ v.1) :
    ∃ s, u.2 ≤ s ∧ s ≤ v.2 ∧ ch P u v = ch P u (x, s) + ch P (x, s) v := by
  obtain ⟨C, hC, e⟩ := WaveLIS.realize (pl_sorted hP) u v
  have := WaveLIS.split_vertical (pl_sorted hP) hC e h x h1 h2
  refine ⟨(WaveLIS.witness C u x).2, this.1.2, this.2.1.2, ?_⟩
  have h3 := this.2.2
  have h4 : WaveLIS.witness C u x = (x, (WaveLIS.witness C u x).2) := rfl
  rw [← ch_eq_score hP, ← ch_eq_score hP, ← ch_eq_score hP, h4] at h3
  exact_mod_cast h3

/-- Lemma "Monge" of a section of an earlier version of the text for `u'` north-west of `u` and `v'` north-west of `v`. -/
theorem ch_monge (hP : SlotInj P) {u' v' : Pt} (h1 : u'.1 ≤ u.1) (h2 : u.2 ≤ u'.2) (h3 : v'.1 ≤ v.1)
    (h4 : v.2 ≤ v'.2) (h5 : u' ≤ v) (h6 : u ≤ v') :
    ch P u v' + ch P u' v ≤ ch P u v + ch P u' v' := by
  have := (WaveLIS.grid_monge (pl_sorted hP) (p := u) (u := u') (q := v) (v := v') ⟨h1, h2⟩ ⟨h3, h4⟩ h6 h5).2.2
  rw [← ch_eq_score hP, ← ch_eq_score hP, ← ch_eq_score hP, ← ch_eq_score hP] at this
  exact_mod_cast this

/-- A box without points has the score `0`. -/
theorem ch_zero (h : ¬ u ≺ v) : ch P u v = 0 := by
  have : btw P u v = ∅ := by
    ext c; simp only [mem_btw, notMem_empty, iff_false]
    rintro ⟨-, h1, h2⟩
    exact h ⟨lt_of_lt_of_le h1.1 h2.1, lt_of_lt_of_le h1.2 h2.2⟩
  unfold ch; rw [this]; simp [len, IsCh]

theorem ch_le_card (u v : Pt) : ch P u v ≤ (btw P u v).card := by
  obtain ⟨C, hC, -, e⟩ := exists_len (btw P u v)
  unfold ch; rw [← e]; exact card_le_card hC

end RangeLIS.PaperText.Below
