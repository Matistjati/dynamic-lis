import RangeLIS.PaperText.FRows

/-!
# Lemma "Small piece"(e): the least and the greatest best row of `g_i` at `z`
-/

namespace RangeLIS.PaperText.Below
open Finset

namespace Piece
variable {Q : ℕ} {χ : Fin Q → ℕ} {pc : Piece} {P : Finset Pt} {η : Term} {l z s : ℤ} {ω : ℤ → ℤ}

/-- The term of a best row attains the value of `g`. -/
theorem trueVal_of_best (h : pc.Valid) (hl : pc.xm ≤ l) (hz : z ≤ pc.xp) (hb : Best P pc.a pc.b l ω z s)
    (hη : η ∈ pc.at_ z) (hs : s ∈ pc.used η l z) :
    pc.trueVal P η l ω z = out P pc.a pc.b l ω z ∧
      pc.trueVal P η l ω z = ((ω s + tr P pc.a pc.b s z : ℤ) : WithBot ℤ) := by
  have h1 : pc.trueVal P η l ω z = out P pc.a pc.b l ω z := by
    refine le_antisymm ?_ ?_
    · rw [out_eq h hl hz]; exact Finset.le_sup (f := fun η => pc.trueVal P η l ω z) hη
    · rw [hb.2]; exact le_maxW (w := fun s => ω s + tr P pc.a pc.b s z) hs
  exact ⟨h1, h1.trans hb.2⟩

/-- A row that is best in a term which attains the value of `g` is best for `g`. -/
theorem best_of_term (h : pc.Valid) (hl : pc.xm ≤ l) (hz : z ≤ pc.xp) (hη : η ∈ pc.at_ z)
    (hv : pc.trueVal P η l ω z = out P pc.a pc.b l ω z) (hs : s ∈ pc.used η l z)
    (hb : ((ω s + tr P pc.a pc.b s z : ℤ) : WithBot ℤ) = pc.trueVal P η l ω z) : Best P pc.a pc.b l ω z s :=
  ⟨(rows_cover h hl hz).2 ⟨η, hη, hs⟩, by rw [← hv, hb]⟩

/-- **Lemma "Small piece"(e), the least best row.** -/
theorem readLeast_eq (h : pc.Valid) (hP : OneEach P) (hg : pc.Good χ P) (hl : pc.xm ≤ l) (hz : z ≤ pc.xp)
    (hs : IsLeast {s | Best P pc.a pc.b l ω z s} s) : pc.readLeast χ P l ω z = s := by
  have rd := read_eq (ω := ω) (l := l) (z := z) h hP hg hl hz
  apply le_antisymm
  · obtain ⟨η, hη, hu⟩ := (rows_cover h hl hz).1 hs.1.1
    have hη' := mem_at.1 hη
    obtain ⟨t1, t2⟩ := trueVal_of_best h hl hz hs.1 hη hu
    have tv := termVal_eq (l := l) (ω := ω) hP (hg η hη'.1) hη'.2
    refine le_trans (Finset.inf_le (mem_filter.2 ⟨hη, by rw [tv, rd, t1]⟩)) ?_
    split_ifs with hh
    · obtain ⟨q, hq⟩ := exists_hit (hg η hη'.1) hh hu hη'.2
      have e := (second_eq_of_hit hP hu t2 hq).trans t1
      refine le_trans (Finset.inf_le (mem_filter.2 ⟨mem_univ q, by rw [e, rd]⟩)) ?_
      exact (layLeast_spec h hP e hs).2 (mem_used.1 hu).1 hq
    · exact leastRow_le hu t2.symm
  · refine Finset.le_inf fun η hη => ?_
    rw [mem_filter] at hη
    have hη' := mem_at.1 hη.1
    split_ifs with hh
    · refine Finset.le_inf fun q hq => ?_
      rw [mem_filter, rd] at hq
      exact (layLeast_spec h hP hq.2 hs).1
    · refine le_leastRow fun t ht e => hs.2 (best_of_term h hl hz hη.1 ?_ ht e)
      rw [← termVal_eq hP (hg η hη'.1) hη'.2, hη.2, rd]

/-- **Lemma "Small piece"(e), the greatest best row.** -/
theorem readGreatest_eq (h : pc.Valid) (hP : OneEach P) (hg : pc.Good χ P) (hl : pc.xm ≤ l) (hz : z ≤ pc.xp)
    (hs : IsGreatest {s | Best P pc.a pc.b l ω z s} s) : pc.readGreatest χ P l ω z = s := by
  have rd := read_eq (ω := ω) (l := l) (z := z) h hP hg hl hz
  apply le_antisymm
  · refine Finset.sup_le fun η hη => ?_
    rw [mem_filter] at hη
    have hη' := mem_at.1 hη.1
    split_ifs with hh
    · refine Finset.sup_le fun q hq => ?_
      rw [mem_filter, rd] at hq
      exact (layGreatest_spec h hP hq.2 hs).1
    · refine greatestRow_le fun t ht e => hs.2 (best_of_term h hl hz hη.1 ?_ ht e)
      rw [← termVal_eq hP (hg η hη'.1) hη'.2, hη.2, rd]
  · obtain ⟨η, hη, hu⟩ := (rows_cover h hl hz).1 hs.1.1
    have hη' := mem_at.1 hη
    obtain ⟨t1, t2⟩ := trueVal_of_best h hl hz hs.1 hη hu
    have tv := termVal_eq (l := l) (ω := ω) hP (hg η hη'.1) hη'.2
    refine le_trans ?_ (Finset.le_sup (mem_filter.2 ⟨hη, by rw [tv, rd, t1]⟩))
    split_ifs with hh
    · obtain ⟨q, hq⟩ := exists_hit (hg η hη'.1) hh hu hη'.2
      have e := (second_eq_of_hit hP hu t2 hq).trans t1
      refine le_trans ?_ (Finset.le_sup (mem_filter.2 ⟨mem_univ q, by rw [e, rd]⟩))
      exact (layGreatest_spec h hP e hs).2 (mem_used.1 hu).1 hq
    · exact le_greatestRow hu t2.symm

/-- Best rows exist at every column from `l` on. -/
theorem exists_best (hz : l ≤ z) : ∃ s, Best P pc.a pc.b l ω z s := by
  obtain ⟨s, hs, e, -⟩ := exists_maxW (R := Icc l z) (w := fun s => ω s + tr P pc.a pc.b s z)
    ⟨l, mem_Icc.2 ⟨le_rfl, hz⟩⟩
  exact ⟨s, hs, e⟩

theorem exists_least (hz : l ≤ z) : ∃ s, IsLeast {s | Best P pc.a pc.b l ω z s} s := by
  classical
  obtain ⟨s, hs⟩ := exists_best (P := P) (pc := pc) (ω := ω) hz
  set B := (Icc l z).filter fun s => Best P pc.a pc.b l ω z s
  have hB : B.Nonempty := ⟨s, mem_filter.2 ⟨hs.1, hs⟩⟩
  exact ⟨B.min' hB, (mem_filter.1 (B.min'_mem hB)).2, fun t ht => B.min'_le t (mem_filter.2 ⟨ht.1, ht⟩)⟩

theorem exists_greatest (hz : l ≤ z) : ∃ s, IsGreatest {s | Best P pc.a pc.b l ω z s} s := by
  classical
  obtain ⟨s, hs⟩ := exists_best (P := P) (pc := pc) (ω := ω) hz
  set B := (Icc l z).filter fun s => Best P pc.a pc.b l ω z s
  have hB : B.Nonempty := ⟨s, mem_filter.2 ⟨hs.1, hs⟩⟩
  exact ⟨B.max' hB, (mem_filter.1 (B.max'_mem hB)).2, fun t ht => B.le_max' t (mem_filter.2 ⟨ht.1, ht⟩)⟩

end Piece
end RangeLIS.PaperText.Below
