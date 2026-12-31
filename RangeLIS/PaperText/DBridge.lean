import RangeLIS.PaperText.DDefs
import RangeLIS.CubeBlock.GridSplit

/-!
# The scores of the text are the scores of the library

`ch P u v` (longest chain of the *set* `P` in the rectangle) equals the library's `ext Z u v` for the list `Z` of the
points of `P` sorted by position; there the length is `lis` of the list of keys.  So the grid lemmas of
`RangeLIS/CubeBlock` (Monge for all pairs, triangle inequality, one point) hold for `ch`.
-/

namespace RangeLIS.PaperText.Legs

open DynLIS WaveLIS DynLIS.CubeBlock

variable {M Y : ℕ} {P : Finset Pair} {u v : Pair}

/-- The points of `P`, sorted by position. -/
def gridOf (P : Finset Pair) : List Pair := ((P.map toLex.toEmbedding).sort (· ≤ ·)).map ofLex

theorem mem_gridOf {c : Pair} : c ∈ gridOf P ↔ c ∈ P := by
  simp [gridOf]

theorem length_gridOf (P : Finset Pair) : (gridOf P).length = P.card := by
  simp [gridOf]

/-- At most one point in every position. -/
def InjPos (P : Finset Pair) : Prop := ∀ c ∈ P, ∀ c' ∈ P, c.1 = c'.1 → c = c'

theorem InjPos.mono {Q : Finset Pair} (h : InjPos P) (hQ : Q ⊆ P) : InjPos Q :=
  fun c hc c' hc' e => h c (hQ hc) c' (hQ hc') e

theorem gridOf_nodup (P : Finset Pair) : (gridOf P).Nodup :=
  (Finset.sort_nodup _ _).map ofLex.injective

theorem gridOf_sorted (h : InjPos P) : Sorted (gridOf P) := by
  have h1 : (gridOf P).Pairwise fun a b => toLex a ≤ toLex b :=
    List.pairwise_map.mpr (Finset.pairwise_sort (P.map toLex.toEmbedding) (· ≤ ·))
  have h2 : (gridOf P).Pairwise fun a b => a ≠ b := gridOf_nodup P
  refine (h1.and h2).imp_of_mem ?_
  rintro a b ha hb ⟨hab, hne⟩
  rcases (Prod.Lex.toLex_le_toLex.mp hab) with h' | h'
  · exact h'
  · exact absurd (h a (mem_gridOf.mp ha) b (mem_gridOf.mp hb) h'.1) hne

theorem len_mono {A B : Finset Pair} (h : A ⊆ B) : len A ≤ len B := by
  refine Finset.sup_mono ?_
  intro C hC
  rw [Finset.mem_filter, Finset.mem_powerset] at hC ⊢
  exact ⟨hC.1.trans h, hC.2⟩

theorem card_le_len {A C : Finset Pair} (h : C ⊆ A) (hC : IsCh C) : C.card ≤ len A :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, hC⟩)

theorem exists_chain (A : Finset Pair) : ∃ C ⊆ A, IsCh C ∧ C.card = len A := by
  have hne : (A.powerset.filter IsCh).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, fun c hc => absurd hc (Finset.notMem_empty c)⟩⟩
  obtain ⟨C, hC, e⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hC
  exact ⟨C, hC.1, hC.2, e.symm⟩

theorem len_le_iff {A : Finset Pair} {n : ℕ} : len A ≤ n ↔ ∀ C ⊆ A, IsCh C → C.card ≤ n := by
  constructor
  · intro h C hC hc
    exact (card_le_len hC hc).trans h
  · intro h
    obtain ⟨C, hC, hc, e⟩ := exists_chain A
    exact e ▸ h C hC hc

/-- A chain, sorted by position, is a chain in the sense of the library. -/
theorem IsCh.grid {C : Finset Pair} (h : IsCh C) : (gridOf C).Pairwise Dom := by
  have inj : InjPos C := by
    intro c hc c' hc' e
    by_contra hne
    rcases h c hc c' hc' hne with h' | h'
    · exact absurd e h'.1.ne
    · exact absurd e h'.1.ne'
  have h1 := gridOf_sorted inj
  refine h1.imp_of_mem ?_
  intro a b ha hb hab
  have hne : a ≠ b := fun e => by rw [e] at hab; exact lt_irrefl _ hab
  rcases h a (mem_gridOf.mp ha) b (mem_gridOf.mp hb) hne with h' | h'
  · exact h'
  · exact absurd h'.1 (not_lt.mpr hab.le)

theorem isCh_of_pairwise {D : List Pair} (h : D.Pairwise Dom) : IsCh D.toFinset := by
  induction D with
  | nil => intro c hc; simp at hc
  | cons a D ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    intro c hc c' hc' hne
    rw [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hc hc'
    rcases hc with rfl | hc <;> rcases hc' with rfl | hc'
    · exact absurd rfl hne
    · exact Or.inl (h1 c' hc')
    · exact Or.inr (h1 c hc)
    · exact ih h2 c (List.mem_toFinset.mpr hc) c' (List.mem_toFinset.mpr hc') hne

theorem ch_eq_ext (h : InjPos P) (u v : Pair) : ch P u v = ext (gridOf P) u v := by
  unfold ch ext
  split_ifs with huv
  · apply le_antisymm
    · obtain ⟨C, hC, hc, e⟩ := exists_chain (P.filter fun c => u ≺ c ∧ c ≤ v)
      rw [← e]
      have hl : (gridOf C).length = C.card := length_gridOf C
      rw [← hl]
      refine fits_le (gridOf_sorted h) ⟨hc.grid, fun z hz => ?_⟩
      have := Finset.mem_filter.mp (hC (mem_gridOf.mp hz))
      exact ⟨mem_gridOf.mpr this.1, this.2.1, this.2.2⟩
    · obtain ⟨D, hD, e⟩ := realize (gridOf_sorted h) u v
      rw [e]
      have nd : D.Nodup := hD.1.imp fun {a b} hab e => by rw [e] at hab; exact lt_irrefl _ hab.1
      rw [← List.toFinset_card_of_nodup nd]
      refine Nat.cast_le.mpr (card_le_len ?_ (isCh_of_pairwise hD.1))
      intro z hz
      have := hD.2 z (List.mem_toFinset.mp hz)
      exact Finset.mem_filter.mpr ⟨mem_gridOf.mp this.1, this.2.1, this.2.2⟩
  · rfl

/-- `b` is north-west of `a` (weakly in both coordinates): the text's "`u'` is *north-west* of `u`". -/
abbrev NorthWest (a b : Pair) : Prop := NW a b

/-- The Monge property; no pair has to be comparable. -/
theorem ch_monge (h : InjPos P) {p q u v : Pair} (hs : NorthWest p u) (ht : NorthWest q v) :
    ch P p v + ch P u q ≤ ch P p q + ch P u v := by
  simp only [ch_eq_ext h, K1.ext_eq]
  exact K1.wext_monge (gridOf_sorted h) K1.wt_id (K1.inside_univ _) hs ht

/-- The triangle inequality, for all triples. -/
theorem ch_join (h : InjPos P) (u m v : Pair) : ch P u m + ch P m v ≤ ch P u v := by
  simp only [ch_eq_ext h, K1.ext_eq]
  exact K1.wext_join (gridOf_sorted h) K1.wt_id (K1.inside_univ _) u m v

theorem ch_nonneg (h : u ≤ v) : 0 ≤ ch P u v := by unfold ch; rw [ite_eq_left h]; positivity

theorem ch_of_not_le (h : ¬ u ≤ v) : ch P u v = -max 0 (u.1 - v.1) - max 0 (u.2 - v.2) := by
  unfold ch; rw [ite_eq_right h]

theorem ch_neg_iff : ch P u v < 0 ↔ ¬ u ≤ v := by
  constructor
  · intro h h'; exact absurd (ch_nonneg (P := P) h') (not_le.mpr h)
  · intro h
    rw [ch_of_not_le h]
    rcases not_and_or.mp (show ¬ (u.1 ≤ v.1 ∧ u.2 ≤ v.2) from h) with h' | h' <;> omega

theorem ch_le_len : ch P u v ≤ len P := by
  unfold ch
  split_ifs
  · exact Nat.cast_le.mpr (len_mono (Finset.filter_subset _ _))
  · have := Int.natCast_nonneg (len P); omega

/-- Only the points of the rectangle count. -/
theorem ch_congr {Q : Finset Pair} (h : ∀ c, u ≺ c → c ≤ v → (c ∈ P ↔ c ∈ Q)) : ch P u v = ch Q u v := by
  unfold ch
  have : (P.filter fun c => u ≺ c ∧ c ≤ v) = Q.filter fun c => u ≺ c ∧ c ≤ v := by
    ext c
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨(h c h2 h3).mp h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨(h c h2 h3).mpr h1, h2, h3⟩
  rw [this]

/-- Two rectangles with the same points have the same score. -/
theorem ch_congr' {Q : Finset Pair} {u' v' : Pair} (huv : u ≤ v) (huv' : u' ≤ v')
    (h : ∀ c, (c ∈ P ∧ u ≺ c ∧ c ≤ v) ↔ (c ∈ Q ∧ u' ≺ c ∧ c ≤ v')) : ch P u v = ch Q u' v' := by
  unfold ch
  rw [ite_eq_left huv, ite_eq_left huv']
  have : (P.filter fun c => u ≺ c ∧ c ≤ v) = Q.filter fun c => u' ≺ c ∧ c ≤ v' := by
    ext c
    rw [Finset.mem_filter, Finset.mem_filter]
    exact h c
  rw [this]

theorem ch_empty_rect (h : ∀ c ∈ P, ¬ (u ≺ c ∧ c ≤ v)) (huv : u ≤ v) : ch P u v = 0 := by
  have h' : (P.filter fun c => u ≺ c ∧ c ≤ v) = ∅ := Finset.filter_eq_empty_iff.mpr h
  unfold ch
  rw [ite_eq_left huv, h']
  rfl

end RangeLIS.PaperText.Legs
