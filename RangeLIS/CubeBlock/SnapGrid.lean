module

public import RangeLIS.CubeBlock.SnapDefs

/-!
# Static scores from an antichain of sources: the facts about scores

A best chain from `p` to `v` ends in a point `t ≤ v` (or is empty: `t = p`), and `t` has the same score (`score_last`). A point `z` that
shares no coordinate with `p` or with another point has one more than the corner just below it (`score_head`). For two sources and two vertices,
the later (north-west) one better for the first source stays better for the second one (`score_later`, from `grid_monge`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K4

open DynLIS WaveLIS DirectLIS CubeOuter

variable {Z : Grid} {p q u v z : Point}

theorem score_nonneg (Z : Grid) (p q : Point) : 0 ≤ score Z p q := Int.natCast_nonneg _

theorem score_mono (hZ : Sorted Z) (h1 : p ≤ u) (h2 : u ≤ v) : score Z p u ≤ score Z p v := by
  have := score_join hZ h1 h2
  have := score_nonneg Z u v
  omega

theorem score_self (hZ : Sorted Z) (p : Point) : score Z p p = 0 := by
  obtain ⟨C, hC, e⟩ := realize hZ p p
  rcases C with _ | ⟨a, C⟩
  · simpa using e
  · have := hC.2 a (by simp)
    exact absurd (lt_of_lt_of_le this.2.1.1 this.2.2.1) (lt_irrefl _)

/-- The end of a best chain. -/
theorem score_last (hZ : Sorted Z) (h : p ≤ v) : ∃ t, (t = p ∨ t ∈ Z) ∧ p ≤ t ∧ t ≤ v ∧ score Z p t = score Z p v := by
  obtain ⟨C, hC, e⟩ := realize hZ p v
  rcases List.eq_nil_or_concat C with rfl | ⟨C, t, rfl⟩
  · exact ⟨p, .inl rfl, le_rfl, h, by rw [e, score_self hZ]; simp⟩
  · rw [List.concat_eq_append] at hC e
    obtain ⟨t1, t2, t3⟩ := hC.2 t (by simp)
    have pt : p ≤ t := ⟨t2.1.le, t2.2.le⟩
    refine ⟨t, .inr t1, pt, t3, le_antisymm (score_mono hZ pt t3) ?_⟩
    rw [e]
    refine fits_le hZ ⟨hC.1, fun a ha => ⟨(hC.2 a ha).1, (hC.2 a ha).2.1, ?_⟩⟩
    rcases List.mem_append.1 ha with ha' | ha'
    · have := (List.pairwise_append.1 hC.1).2.2 a ha' t (by simp)
      exact ⟨this.1.le, this.2.le⟩
    · rw [List.mem_singleton.1 ha']

theorem eq_of_fst (hZ : Sorted Z) {a b : Point} (ha : a ∈ Z) (hb : b ∈ Z) (h : a.1 = b.1) : a = b :=
  List.inj_on_of_nodup_map (List.pairwise_map.2 (hZ.imp fun h => h.ne)) ha hb h

theorem eq_of_snd (hZ : (Z.map Prod.snd).Nodup) {a b : Point} (ha : a ∈ Z) (hb : b ∈ Z) (h : a.2 = b.2) : a = b :=
  List.inj_on_of_nodup_map hZ ha hb h

/-- A point has one more than the corner just below it. -/
theorem score_head (hZ : Sorted Z) (hk : (Z.map Prod.snd).Nodup) (hz : z ∈ Z) (h : p ≤ z) (h1 : z.1 ≠ p.1) (h2 : z.2 ≠ p.2) :
    p ≤ (z.1 - 1, z.2 - 1) ∧ score Z p z = score Z p (z.1 - 1, z.2 - 1) + 1 := by
  have a1 : p.1 ≤ z.1 := h.1
  have a2 : p.2 ≤ z.2 := h.2
  have hp : p ≤ (z.1 - 1, z.2 - 1) := ⟨show p.1 ≤ z.1 - 1 by omega, show p.2 ≤ z.2 - 1 by omega⟩
  have hz' : ((z.1 - 1, z.2 - 1) : Point) ≤ z := ⟨by simp, by simp⟩
  refine ⟨hp, le_antisymm ?_ ?_⟩
  · obtain ⟨C, hC, e⟩ := realize hZ p z
    have nd : C.Nodup := hC.1.imp fun {a b} (h : Dom a b) e => h.1.ne (congrArg Prod.fst e)
    have fit : Fits Z p (z.1 - 1, z.2 - 1) (C.erase z) := by
      refine ⟨hC.1.sublist List.erase_sublist, fun a ha => ?_⟩
      obtain ⟨hne, hm⟩ := nd.mem_erase_iff.1 ha
      obtain ⟨m1, m2, m3⟩ := hC.2 a hm
      have b1 : a.1 ≤ z.1 := m3.1
      have b2 : a.2 ≤ z.2 := m3.2
      have c1 : a.1 ≠ z.1 := fun h => hne (eq_of_fst hZ m1 hz h)
      have c2 : a.2 ≠ z.2 := fun h => hne (eq_of_snd hk m1 hz h)
      exact ⟨m1, m2, show a.1 ≤ z.1 - 1 by omega, show a.2 ≤ z.2 - 1 by omega⟩
    have l := fits_le hZ fit
    have : C.length ≤ (C.erase z).length + 1 := by
      by_cases hm : z ∈ C
      · rw [List.length_erase_of_mem hm]; omega
      · rw [List.erase_of_not_mem hm]; omega
    rw [e]; omega
  · have l := fits_le (X := Z) (p := (z.1 - 1, z.2 - 1)) (q := z) (C := [z]) hZ
      ⟨List.pairwise_singleton _ _, fun a ha => by rw [List.mem_singleton.1 ha]; exact ⟨hz, ⟨by simp, by simp⟩, le_rfl⟩⟩
    have := score_join hZ hp hz'
    simp only [List.length_singleton, Nat.cast_one] at l
    omega

/-- If the north-west one of two vertices is at least as good for a source, so it is for a later one. -/
theorem score_later (hZ : Sorted Z) (hp : NW p q) (hv : NW u v) (h2 : p ≤ v) (h3 : q ≤ u) (h : score Z p u ≤ score Z p v) :
    score Z q u ≤ score Z q v := by
  have := (grid_monge hZ hp hv h2 h3).2.2
  omega

/-! ### Doubled coordinates -/

def dbl (p : Point) : Point := (2 * p.1, 2 * p.2)
def half (p : Point) : Point := (p.1 / 2, p.2 / 2)

theorem dbl_le : dbl p ≤ u ↔ p ≤ half u := by
  constructor
  · rintro ⟨h1, h2⟩
    simp only [dbl] at h1 h2
    exact ⟨show p.1 ≤ u.1 / 2 by omega, show p.2 ≤ u.2 / 2 by omega⟩
  · rintro ⟨h1, h2⟩
    simp only [half] at h1 h2
    exact ⟨show 2 * p.1 ≤ u.1 by omega, show 2 * p.2 ≤ u.2 by omega⟩

theorem half_dbl (p : Point) : half (dbl p) = p := by
  obtain ⟨a, b⟩ := p
  simp only [half, dbl, Prod.mk.injEq]; omega

theorem half_mono (h : u ≤ v) : half u ≤ half v := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨show u.1 / 2 ≤ v.1 / 2 by omega, show u.2 / 2 ≤ v.2 / 2 by omega⟩

/-- The score at a vertex with doubled coordinates. -/
def sc (Z : Grid) (p u : Point) : ℤ := score Z p (half u)

theorem sc_mono (hZ : Sorted Z) (h1 : dbl p ≤ u) (h2 : u ≤ v) : sc Z p u ≤ sc Z p v := score_mono hZ (dbl_le.1 h1) (half_mono h2)

theorem sc_later (hZ : Sorted Z) (hp : NW p q) (hv : NW u v) (h2 : dbl p ≤ v) (h3 : dbl q ≤ u) (h : sc Z p u ≤ sc Z p v) :
    sc Z q u ≤ sc Z q v := by
  refine score_later hZ hp ?_ (dbl_le.1 h2) (dbl_le.1 h3) h
  obtain ⟨a, b⟩ := hv
  exact ⟨show v.1 / 2 ≤ u.1 / 2 by omega, show u.2 / 2 ≤ v.2 / 2 by omega⟩

end DynLIS.CubeBlock.K4
