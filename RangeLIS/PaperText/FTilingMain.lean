import RangeLIS.PaperText.FTiling

/-!
# Lemma "Division" (a section of an earlier version of the text, `lem:tiling`)
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {R S : ℕ} {X s c : ℤ} {T : Finset ℤ} {p : ℤ × ℤ}

/-- A piece of the path is a main piece, or a fine piece before the next main cut. -/
theorem divide_piece (h : p ∈ divide R S X T s) : (p ∈ slabs (mainCuts R S X T) ∧ s ≤ p.1) ∨
    (p ∈ finePieces R S X T ∧ s ≤ p.1 ∧ ∀ c' ∈ mainCuts R S X T, s ≤ c' → p.2 ≤ c') := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_slabs.1 (pathOf_slab h)
  set A := mainCuts R S X T with hA
  have m1 := mem_filter.1 h1
  have m2 := mem_filter.1 h2
  have inK : ∀ c' ∈ A, s ≤ c' → c' ∈ cutsFrom R S X T s := fun c' h h' =>
    mem_filter.2 ⟨mem_union_left _ h, h', .inl h⟩
  by_cases hc : p.1 ∈ A
  · left
    refine ⟨mem_slabs.2 ⟨hc, ?_, h3, fun c' hc' => ?_⟩, m1.2.1⟩
    · rcases m2.2.2 with h | h
      · exact h
      · exact absurd (h _ hc m1.2.1) (not_le.2 h3)
    · by_cases hs : s ≤ c'
      · exact h4 c' (inK c' hc' hs)
      · exact .inl ((not_le.1 hs).le.trans m1.2.1)
  · right
    have next := m1.2.2.resolve_left hc
    have after : ∀ c' ∈ A, s ≤ c' → p.2 ≤ c' := by
      intro c' hc' hs
      rcases h4 c' (inK c' hc' hs) with h | h
      · exact absurd (le_antisymm h (next c' hc' hs) ▸ hc') hc
      · exact h
    refine ⟨mem_filter.2 ⟨mem_slabs.2 ⟨m1.1, m2.1, h3, fun c' hc' => ?_⟩, hc⟩, m1.2.1, after⟩
    by_cases hs : s ≤ c'
    · by_cases hk : c' ∈ cutsFrom R S X T s
      · exact h4 c' hk
      · right
        have : ¬ (c' ∈ A ∨ ∀ c'' ∈ A, s ≤ c'' → c' ≤ c'') := fun h => hk (mem_filter.2 ⟨hc', hs, h⟩)
        rw [not_or] at this
        push Not at this
        obtain ⟨-, c'', k1, k2, k3⟩ := this
        exact (after c'' k1 k2).trans k3.le
    · exact .inl ((not_le.1 hs).le.trans m1.2.1)

/-- The division gives a path for every source, with pieces of at most `S²` slots. -/
theorem divide_path (hS : 1 ≤ S) (hX : 0 ≤ X) (hT : ∀ t ∈ T, 0 ≤ t ∧ t ≤ X) (hs : s ∈ T) :
    PathOk S X s (divide R S X T s) := by
  have rng : ∀ c ∈ mainCuts R S X T ∪ T, 0 ≤ c ∧ c ≤ X := by
    intro c hc
    rcases mem_union.1 hc with h | h
    · exact main_range hX hT h
    · exact hT c h
  unfold divide
  refine pathOf_path (mem_filter.2 ⟨mem_union_right _ hs, le_rfl, .inr fun _ _ h => h⟩) (fun c hc => (mem_filter.1 hc).2.1)
    (mem_filter.2 ⟨mem_union_left _ X_mem, (hT s hs).2, .inl X_mem⟩) (fun c hc => (rng c (mem_filter.1 hc).1).2)
    fun p hp => ?_
  have hN : (0 : ℤ) < (S : ℤ) ^ 2 := by positivity
  obtain ⟨h1, h2, h3, h4⟩ := mem_slabs.1 hp
  have k1 := Int.lt_ediv_add_one_mul_self p.1 hN
  have k2 := Int.ediv_mul_le p.1 hN.ne'
  have k3 : (p.1 / (S : ℤ) ^ 2 + 1) * (S : ℤ) ^ 2 = p.1 / (S : ℤ) ^ 2 * (S : ℤ) ^ 2 + (S : ℤ) ^ 2 := by ring
  have m1 := mem_filter.1 h1
  by_cases hm : (p.1 / (S : ℤ) ^ 2 + 1) * (S : ℤ) ^ 2 ≤ X
  · have hmem : (p.1 / (S : ℤ) ^ 2 + 1) * (S : ℤ) ^ 2 ∈ mainCuts R S X T :=
      mem_mainCuts.2 (.inr (.inr (.inl ⟨((rng _ m1.1).1.trans_lt k1).le, hm, Dvd.intro_left _ rfl⟩)))
    have := h4 _ (mem_filter.2 ⟨mem_union_left _ hmem, (m1.2.1.trans_lt k1).le, .inl hmem⟩)
    omega
  · have := (rng _ (mem_filter.1 h2).1).2
    omega

/-- The pieces on the path of `s` that contain `c` or lie to the right of it: main pieces, and fine ones only if `s` lies
inside of the main piece that contains `c`, "and these fine pieces are inside this main piece, too".  `u` is the left
end of this main piece. -/
theorem path_card (hs : s < c) {u : ℤ} (hu : u ∈ mainCuts R S X T) (huc : u < c)
    (hmax : ∀ c' ∈ mainCuts R S X T, c' < c → c' ≤ u) (hsT : s ∈ T) :
    ((divide R S X T s).filter fun L => c ≤ L.2).length ≤
      (slabs (mainCuts R S X T)).card + if s ∈ inside R S X T u then (inside R S X T u).card else 0 := by
  have nd : ((divide R S X T s).filter fun L => c ≤ L.2).Nodup := (pathOf_nodup _).filter _
  rw [← List.toFinset_card_of_nodup nd]
  set A := mainCuts R S X T with hA
  have sub : ((divide R S X T s).filter fun L => c ≤ L.2).toFinset ⊆ slabs A ∪
      (finePieces R S X T).filter fun p => s ≤ p.1 ∧ c ≤ p.2 ∧ ∀ c' ∈ A, s ≤ c' → p.2 ≤ c' := by
    intro p hp
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hp
    rcases divide_piece hp.1 with h | h
    · exact mem_union_left _ h.1
    · exact mem_union_right _ (mem_filter.2 ⟨h.1, h.2.1, hp.2, h.2.2⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  -- the source and the left end of a fine piece lie inside
  have key : ∀ p ∈ (finePieces R S X T).filter fun p => s ≤ p.1 ∧ c ≤ p.2 ∧ ∀ c' ∈ A, s ≤ c' → p.2 ≤ c',
      s ∈ inside R S X T u ∧ p.1 ∈ inside R S X T u := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hp
    obtain ⟨k1, k2⟩ := mem_filter.1 h1
    have k3 := (mem_slabs.1 k1).2.2.1
    have us : u < s := by
      by_contra hn
      have := h4 u hu (not_lt.1 hn); omega
    have up : ∀ c' ∈ A, u < c' → c ≤ c' := fun c' h h' => by
      by_contra hn
      have := hmax c' h (not_le.1 hn); omega
    refine ⟨mem_filter.2 ⟨hsT, us, fun c' h h' => hs.trans_le (up c' h h')⟩,
      mem_filter.2 ⟨(mem_union.1 (mem_slabs.1 k1).1).resolve_left k2, us.trans_le h2, fun c' h h' => ?_⟩⟩
    exact k3.trans_le (h4 c' h (hs.le.trans (up c' h h')))
  split_ifs with hi
  · exact card_le_card_of_injOn Prod.fst (fun p hp => (key p hp).2) fun p hp q hq h =>
      slab_left (mem_filter.1 (mem_filter.1 hp).1).1 (mem_filter.1 (mem_filter.1 hq).1).1 h
  · rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    exact fun p hp => hi (key p hp).1

/-- **Lemma "Division"** (`lem:tiling`), first part.  "Let `r ≤ R³`.  There are at most `13R` main pieces and at most `r`
fine pieces, and each slot is in at most two pieces.  For every slot `c`, `Π_c ≤ 14R⁴`."  The route has the paths of the
division; its sources are in different slots `0,…,X`.  The sizes: `X ≤ 12n ≤ 12RS²`.  Also: the paths are paths in the sense
of a route, and all their pieces are main or fine pieces.  Difference: none. -/
theorem lem_tiling {n r : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S) (hn : n ≤ R * S ^ 2) (hX0 : 0 ≤ X) (hX : X ≤ 12 * n)
    (hr : r ≤ R ^ 3) (D : RouteData r) (hDS : D.S = S) (hDX : D.X = X)
    (inj : Function.Injective fun i => (D.v i).1) (hslot : ∀ i, 0 ≤ (D.v i).1 ∧ (D.v i).1 ≤ X)
    (hT : T = univ.image fun i => (D.v i).1) (hpath : ∀ i, D.path i = divide R S X T (D.v i).1) :
    (slabs (mainCuts R S X T)).card ≤ 13 * R ∧ (finePieces R S X T).card ≤ r ∧
    (∀ c, ((slabs (mainCuts R S X T) ∪ finePieces R S X T).filter fun p => p.1 < c ∧ c ≤ p.2).card ≤ 2) ∧
    (∀ c, D.pairs c ≤ 14 * R ^ 4) ∧
    (∀ i, PathOk D.S D.X (D.v i).1 (D.path i)) ∧
    ∀ i, ∀ p ∈ D.path i, p ∈ slabs (mainCuts R S X T) ∪ finePieces R S X T := by
  have hTc : T.card = r := by rw [hT, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  have hTr : ∀ t ∈ T, 0 ≤ t ∧ t ≤ X := by
    intro t ht; rw [hT, mem_image] at ht; obtain ⟨i, -, rfl⟩ := ht; exact hslot i
  have mem : ∀ i, (D.v i).1 ∈ T := fun i => by rw [hT]; exact mem_image_of_mem _ (mem_univ i)
  have hM : (slabs (mainCuts R S X T)).card ≤ 13 * R := by
    have h1 := main_card hR hS hX0 (hX.trans (by exact_mod_cast Nat.mul_le_mul_left 12 hn)) hTr
    have h2 := marked_card hR (T := T) (by rw [hTc]; exact hr)
    omega
  refine ⟨hM, hTc ▸ fine_card, slot_card, fun c => ?_, fun i => ?_, fun i p hp => ?_⟩
  · unfold RouteData.pairs
    by_cases hc : 0 < c
    swap
    · rw [filter_false_of_mem fun i _ h => hc ((hslot i).1.trans_lt h)]; simp
    -- the left end of the main piece that contains `c`
    have ne : ((mainCuts R S X T).filter (· < c)).Nonempty := ⟨0, mem_filter.2 ⟨zero_mem, hc⟩⟩
    obtain ⟨u, hu, hmax⟩ := exists_max_image _ (fun x : ℤ => x) ne
    rw [mem_filter] at hu
    have hW := inside_card (S := S) (X := X) (T := T) hR u
    set W := inside R S X T u
    have step : ∀ i ∈ univ.filter (fun i => (D.v i).1 < c), ((D.path i).filter fun L => c ≤ L.2).length ≤
        13 * R + if (D.v i).1 ∈ W then W.card else 0 := by
      intro i hi
      rw [hpath i]
      exact (path_card (mem_filter.1 hi).2 hu.1 hu.2 (fun c' h h' => hmax c' (mem_filter.2 ⟨h, h'⟩)) (mem i)).trans
        (Nat.add_le_add_right hM _)
    refine (sum_le_sum step).trans ((sum_le_sum_of_subset (filter_subset _ _)).trans ?_)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]
    have h3 : (univ.filter fun i => (D.v i).1 ∈ W).card ≤ W.card :=
      card_le_card_of_injOn (fun i => (D.v i).1) (fun i hi => (mem_filter.1 hi).2) (inj.injOn)
    calc r * (13 * R) + (univ.filter fun i => (D.v i).1 ∈ W).card * W.card
        ≤ R ^ 3 * (13 * R) + R ^ 2 * R ^ 2 := Nat.add_le_add (Nat.mul_le_mul_right _ hr) (Nat.mul_le_mul (h3.trans hW.le) hW.le)
      _ = 14 * R ^ 4 := by ring
  · rw [hDS, hDX, hpath i]; exact divide_path hS hX0 hTr (mem i)
  · rw [hpath i] at hp
    rcases divide_piece hp with h | h
    · exact mem_union_left _ h.1
    · exact mem_union_right _ h.1

/-- **Lemma "Division"**, second part.  "For a single source in slot `0` there are only the at most `12R` main pieces, and
`Π_c ≤ 12R`."  `R ≥ 2` is from (sizes).  Difference: none. -/
theorem lem_tiling_single {n : ℕ} (hR : 2 ≤ R) (hS : 1 ≤ S) (hn : n ≤ R * S ^ 2) (hX0 : 0 ≤ X) (hX : X ≤ 12 * n)
    (D : RouteData 1) (h0 : (D.v 0).1 = 0) (hpath : ∀ i, D.path i = divide R S X {0} (D.v i).1) :
    (slabs (mainCuts R S X {0})).card ≤ 12 * R ∧ finePieces R S X {0} = ∅ ∧
    (∀ p ∈ D.path 0, p ∈ slabs (mainCuts R S X {0})) ∧ (D.path 0).length ≤ 12 * R ∧ ∀ c, D.pairs c ≤ 12 * R := by
  have hTr : ∀ t ∈ ({0} : Finset ℤ), 0 ≤ t ∧ t ≤ X := by
    intro t ht; rw [mem_singleton] at ht; subst ht; exact ⟨le_rfl, hX0⟩
  have hU : (({0} : Finset ℤ).filter fun t => R ^ 2 ∣ rk {0} t) = ∅ := by
    refine filter_false_of_mem fun t ht hd => ?_
    rw [mem_singleton] at ht; subst ht
    rw [show rk {0} 0 = 1 by decide] at hd
    have := Nat.le_of_dvd one_pos hd
    nlinarith
  have hM : (slabs (mainCuts R S X {0})).card ≤ 12 * R := by
    have h1 := main_card (T := {0}) (by omega : 1 ≤ R) hS hX0 (hX.trans (by exact_mod_cast Nat.mul_le_mul_left 12 hn)) hTr
    rw [hU, card_empty] at h1; omega
  have hF : finePieces R S X {0} = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    have := (mem_union.1 (mem_slabs.1 h1).1).resolve_left h2
    rw [mem_singleton] at this
    exact h2 (by rw [this]; exact zero_mem)
  have hP : ∀ p ∈ D.path 0, p ∈ slabs (mainCuts R S X {0}) := by
    intro p hp
    rw [hpath 0] at hp
    rcases divide_piece hp with h | h
    · exact h.1
    · rw [hF] at h; exact absurd h.1 (notMem_empty _)
  have hL : (D.path 0).length ≤ 12 * R := by
    have nd : (D.path 0).Nodup := by rw [hpath 0]; exact pathOf_nodup _
    rw [← List.toFinset_card_of_nodup nd]
    exact (card_le_card fun p hp => hP p (List.mem_toFinset.1 hp)).trans hM
  refine ⟨hM, hF, hP, hL, fun c => ?_⟩
  unfold RouteData.pairs
  refine (sum_le_sum_of_subset (filter_subset _ _)).trans ?_
  rw [Fin.sum_univ_one]
  exact (List.length_filter_le _ _).trans hL

end RangeLIS.PaperText.Below
