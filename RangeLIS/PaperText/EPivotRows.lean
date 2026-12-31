import RangeLIS.PaperText.ERowsPoints
import RangeLIS.PaperText.EEventMask

/-!
# `E*.lean`, part 32: the paragraph "Pivots as rows" after `lem:shared` (a section of an earlier version of the text)
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

/-! ### The weights `w_i(j)` -/

/-- what a row can offer input `i` at the pivot `j`: "`s ≥ l_i` is a row of the rectangle with `s ≤ (p_j)₂`" -/
def Offers (F : Frame) (σ : ℤ → ℤ → ℤ) (l : ℤ → ℤ) (ω : ℤ → ℤ → ℤ) (i j : ℤ) : Set ℤ := {v | ∃ s, F.Feas s j ∧ l i ≤ s ∧ v = ω i s + σ s j}

/-- `w_i(j) = max_s (ω_i(s) + ch((a,s), p_j))` -/
noncomputable def legW (F : Frame) (σ : ℤ → ℤ → ℤ) (l : ℤ → ℤ) (ω : ℤ → ℤ → ℤ) (i j : ℤ) : ℤ := sSup (Offers F σ l ω i j)

/-- "input `i` begins at the first pivot that is not below its first row in the rectangle. If it has no row there, …, then it has no pivot either": then this is the number behind the last pivot. -/
noncomputable def legL (F : Frame) (l : ℤ → ℤ) (i : ℤ) : ℤ := sInf ({j | F.Col j ∧ ∃ s, F.Feas s j ∧ l i ≤ s} ∪ {F.c₁ + 1})

variable {F : Frame} {σ : ℤ → ℤ → ℤ} {K : ℤ} {l : ℤ → ℤ} {ω : ℤ → ℤ → ℤ}

theorem offers_finite (i j : ℤ) : (Offers F σ l ω i j).Finite := by
  refine ((Finset.Icc F.r₀ F.r₁).image fun s => ω i s + σ s j).finite_toSet.subset ?_
  rintro v ⟨s, h, -, rfl⟩
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 h.1))

theorem legW_ge {i j s : ℤ} (h : F.Feas s j) (hl : l i ≤ s) : ω i s + σ s j ≤ legW F σ l ω i j := le_csSup (offers_finite i j).bddAbove ⟨s, h, hl, rfl⟩

theorem legW_best {i j : ℤ} (h : ∃ s, F.Feas s j ∧ l i ≤ s) : ∃ s, F.Feas s j ∧ l i ≤ s ∧ legW F σ l ω i j = ω i s + σ s j := by
  obtain ⟨s, h1, h2⟩ := h
  have ne : (Offers F σ l ω i j).Nonempty := ⟨_, s, h1, h2, rfl⟩
  exact ne.csSup_mem (offers_finite i j)

/-- the pivots of an input: those from the first one on -/
theorem legL_iff {i j : ℤ} (hj : F.Col j) : legL F l i ≤ j ↔ ∃ s, F.Feas s j ∧ l i ≤ s := by
  set D := {j | F.Col j ∧ ∃ s, F.Feas s j ∧ l i ≤ s} ∪ {F.c₁ + 1}
  have bd : BddBelow D := by
    refine ⟨min F.c₀ (F.c₁ + 1), ?_⟩
    rintro x (h | h)
    · exact (min_le_left _ _).trans h.1.1
    · rw [h]; exact min_le_right _ _
  constructor
  · intro h
    rcases (Int.csInf_mem ⟨_, Or.inr rfl⟩ bd : sInf D ∈ D) with m | m
    · obtain ⟨-, s, h1, h2⟩ := m
      exact ⟨s, ⟨h1.1, hj, h1.2.2.trans h⟩, h2⟩
    · have m : sInf D = F.c₁ + 1 := m
      have := hj.2
      change sInf D ≤ j at h
      omega
  · intro h; exact csInf_le bd (Or.inl ⟨hj, h⟩)

/-- **"So `eq:inputs` holds again"**, for the weights `w_i(j)`, with the first pivots `legL`, which "do not decrease with `i`". `F`, `σ` are the first legs (any scores with `eq:crossing`), `G` any frame whose rows are the columns of `F`. Difference: none. -/
theorem pivots_inputs (hσ : F.Crossing σ) (hI : Inputs F K l ω) {G : Frame} (hG : ∀ j, G.Row j → F.Col j) : Inputs G K (legL F l) (legW F σ l ω) where
  mono i i' h1 h2 h3 := by
    have bd : BddBelow ({j | F.Col j ∧ ∃ s, F.Feas s j ∧ l i' ≤ s} ∪ {F.c₁ + 1}) := by
      refine ⟨min F.c₀ (F.c₁ + 1), ?_⟩
      rintro x (h | h)
      · exact (min_le_left _ _).trans h.1.1
      · rw [h]; exact min_le_right _ _
    have m : legL F l i' ∈ {j | F.Col j ∧ ∃ s, F.Feas s j ∧ l i' ≤ s} ∪ {F.c₁ + 1} := Int.csInf_mem ⟨_, Or.inr rfl⟩ bd
    rcases m with ⟨c, s, m1, m2⟩ | m
    · exact (legL_iff c).2 ⟨s, m1, (hI.mono i i' h1 h2 h3).trans m2⟩
    · rw [Set.mem_singleton_iff.1 m]
      refine csInf_le ⟨min F.c₀ (F.c₁ + 1), ?_⟩ (Or.inr rfl)
      rintro x (h | h)
      · exact (min_le_left _ _).trans h.1.1
      · rw [h]; exact min_le_right _ _
  cross i i' j j' h1 h2 h3 hj hj' hl jj := by
    have cj := hG j hj
    have cj' := hG j' hj'
    have li := hI.mono i i' h1 h2.le h3
    obtain ⟨s', b1, b2, b3⟩ := legW_best (σ := σ) (ω := ω) ((legL_iff (l := l) (i := i') cj).1 hl)
    have b1' : F.Feas s' j' := ⟨b1.1, cj', b1.2.2.trans jj.le⟩
    obtain ⟨s, a1, a2, a3⟩ := legW_best (σ := σ) (ω := ω) (l := l) (i := i) (j := j') ⟨s', b1', li.trans b2⟩
    rw [a3, b3]
    rcases le_or_gt s s' with c | c
    · -- "we exchange the pivots and use `eq:crossing` for the first legs"
      rcases c.eq_or_lt with rfl | c
      · have := legW_ge (σ := σ) (ω := ω) b1 a2
        have := legW_ge (σ := σ) (ω := ω) b1' b2
        omega
      · obtain ⟨d1, d2, d3⟩ := hσ s s' j j' c jj a1 b1
        have := legW_ge (σ := σ) (ω := ω) d1 a2
        have := legW_ge (σ := σ) (ω := ω) d2 b2
        omega
    · -- "we exchange the rows and use `eq:inputs`; this is allowed, because `l_i ≤ l_{i'} ≤ s'`"
      have d := hI.cross i i' s' s h1 h2 h3 b1.1 a1.1 b2 c
      have := legW_ge (σ := σ) (ω := ω) b1 (li.trans b2)
      have := legW_ge (σ := σ) (ω := ω) a1 (b2.trans c.le)
      omega

/-! ### The number `Δ` for the second legs -/

/-- omitting some points from a chain -/
theorem ch_omit {P : Finset Pt} {u u' v : Pt} (Q : Pt → Prop) [DecidablePred Q] (h : ∀ c ∈ P, SLt u c → c ≤ v → ¬ Q c → SLt u' c) : ch P u v ≤ ch P u' v + (P.filter Q).card := by
  classical
  obtain ⟨C, h1, h2, h3, e⟩ := exists_chain P u v
  rw [← e, ← Finset.card_filter_add_card_filter_not (s := C) Q, Nat.add_comm]
  refine Nat.add_le_add (card_le_ch ((Finset.filter_subset _ _).trans h1) (fun c hc d hd => h2 c (Finset.mem_filter.1 hc).1 d (Finset.mem_filter.1 hd).1) fun c hc => ?_)
    (Finset.card_le_card (Finset.filter_subset_filter _ h1))
  obtain ⟨m1, m2⟩ := Finset.mem_filter.1 hc
  exact ⟨h c (h1 m1) (h3 c m1).1 (h3 c m1).2 m2, (h3 c m1).2⟩

/-- "For different pairs of neighbours these ranges are disjoint." -/
theorem ranges_disjoint {P : Finset Pt} {r : ℤ} (f : Pt → ℤ) (lo hi : ℤ → ℤ) (h : ∀ i j, 1 ≤ i → i < j → j < r → hi i ≤ lo j ∨ hi j ≤ lo i) :
    ∑ i ∈ Finset.Ico 1 r, (P.filter fun c => lo i < f c ∧ f c ≤ hi i).card ≤ P.card := by
  classical
  rw [← Finset.card_biUnion fun i hi' j hj ne => ?_]
  · exact Finset.card_le_card fun c hc => by
      obtain ⟨i, -, h⟩ := Finset.mem_biUnion.1 hc
      exact (Finset.mem_filter.1 h).1
  · refine Finset.disjoint_left.2 fun c h1 h2 => ?_
    have h1 := (Finset.mem_filter.1 h1).2
    have h2 := (Finset.mem_filter.1 h2).2
    obtain ⟨i1, i2⟩ := Finset.mem_Ico.1 (Finset.mem_coe.1 hi')
    obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 (Finset.mem_coe.1 hj)
    rcases lt_or_gt_of_ne ne with lt | lt
    · have := h i j i1 lt j2; omega
    · have := h j i j1 lt i2; omega

/-- **"So `Δ` is at most twice the number of points"**: for the second legs, with the pivots `p 1, …, p r` as rows. Difference: none. -/
theorem pivots_delta {P : Finset Pt} {n b r : ℤ} {p : ℤ → Pt} (hp : Anti r p) : Delta (fSecond n r p) (sSecond P b p) ≤ 2 * P.card := by
  classical
  have s1 := ranges_disjoint (P := P) (r := r) (fun c => c.1) (fun i => (p (i + 1)).1) (fun i => (p i).1) fun i j h1 h2 h3 => Or.inr (hp.west (by omega) (by omega) (by omega))
  have s2 := ranges_disjoint (P := P) (r := r) (fun c => c.2) (fun i => (p i).2) (fun i => (p (i + 1)).2) fun i j h1 h2 h3 => Or.inl (by
    rcases (Int.add_one_le_of_lt h2).eq_or_lt with e | e
    · rw [e]
    · exact (hp.up _ _ (by omega) e (by omega)).le)
  rw [two_mul]
  refine le_trans ?_ (Nat.add_le_add s1 s2)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => osc_le fun z z' h1 h2 => ?_
  obtain ⟨i1, i2⟩ := Finset.mem_Ico.1 hi
  change 1 ≤ i at i1
  change i < r at i2
  have w := hp.west i1 (by omega : i ≤ i + 1) (by omega)
  have u := hp.up i (i + 1) i1 (by omega) (by omega)
  have a1 : ∀ z, ch P (p (i + 1)) (b, z) ≤ ch P (p i) (b, z) + (P.filter fun c => (p (i + 1)).1 < c.1 ∧ c.1 ≤ (p i).1).card := fun z =>
    ch_omit _ fun c _ h1 _ h3 => ⟨by have := h1.1; by_contra q; exact h3 ⟨this, not_lt.1 q⟩, u.trans h1.2⟩
  have a2 : ∀ z, ch P (p i) (b, z) ≤ ch P (p (i + 1)) (b, z) + (P.filter fun c => (p i).2 < c.2 ∧ c.2 ≤ (p (i + 1)).2).card := fun z =>
    ch_omit _ fun c _ h1 _ h3 => ⟨w.trans_lt h1.1, by have := h1.2; by_contra q; exact h3 ⟨this, not_lt.1 q⟩⟩
  have := a1 z'
  have := a2 z
  simp only [sSecond]
  push_cast; omega

end E
end RangeLIS.PaperText
