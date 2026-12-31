module

public import RangeLIS.CubeOuter.CutGreedy

/-!
# Windows with infinite ends and the pairs of the reference program

**Proved here, with no hypotheses:** `layer_eq`: the pivots of a window `Win.of Y k u` are the retained layer `kept` of the pair `u`. For it the
rank "longest chain below the point, plus one" is compared with the score up to the point (`height_point`). `pair_ends`: the ends of a pair are in
order, and values of the strip unless they are `bottom` or `top`. Used by `CutWin.lean` for the statements, and by the counted program.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS

namespace O2

variable {X Y : Grid} {T M c k x : ℕ} {l r : ℤ} {u : ℤ × ℤ} {w : Win} {C : List Point} {p z : Point}

/-! ### Chains -/

theorem chain_le (hX : Sorted X) (hc : IsChain C) (sub : ∀ z ∈ C, z ∈ X) : C.length ≤ lis (X.map Prod.snd) := by
  have s := (sublist_of_subset_sorted hX (hc.imp fun a => a.1) sub).map Prod.snd
  simpa using le_lis s (hc.map Prod.snd fun _ _ a => a.2)

theorem chain_ex (hX : Sorted X) : ∃ C, IsChain C ∧ (∀ z ∈ C, z ∈ X) ∧ C.length = lis (X.map Prod.snd) := by
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis (X.map Prod.snd)
  obtain ⟨t, ht, rfl⟩ := List.sublist_map_iff.1 hs
  exact ⟨t, (hX.sublist ht).and (hinc.of_map Prod.snd fun _ _ h => h), fun z hz => ht.subset hz, by simpa using hlen⟩

/-- The score up to a point of the grid is one more than the longest chain below it. `U` are the points below it. -/
theorem height_point {U : Grid} (hY : Sorted Y) (hU : Sorted U) (m : z ∈ Y) (pz : Dom p z) (mem : ∀ t, t ∈ U ↔ t ∈ Y ∧ Dom p t ∧ Dom t z) :
    height Y p z = lis (U.map Prod.snd) + 1 := by
  apply le_antisymm
  · obtain ⟨C, fit, e⟩ := optimal hY p z
    rw [e]
    rcases List.eq_nil_or_concat C with rfl | ⟨C', t, rfl⟩
    · simp
    rw [List.concat_eq_append] at fit ⊢
    obtain ⟨hc, _, cross⟩ := List.pairwise_append.mp fit.1
    rw [List.length_append, List.length_singleton]
    refine Nat.add_le_add_right (chain_le hU hc fun s ms => (mem s).mpr ?_) 1
    obtain ⟨inside, lo, _⟩ := fit.2 s (List.mem_append_left _ ms)
    have d := cross s ms t (by simp)
    have le := (fit.2 t (by simp)).2.2
    exact ⟨inside, lo, d.1.trans_le le.1, d.2.trans_le le.2⟩
  · obtain ⟨C, hc, sub, e⟩ := chain_ex hU
    rw [← e]
    have fit : Fits Y p z (C ++ [z]) := by
      refine ⟨List.pairwise_append.mpr ⟨hc, by simp, fun s ms t mt => ?_⟩, fun s ms => ?_⟩
      · rw [List.mem_singleton.mp mt]; exact ((mem s).mp (sub s ms)).2.2
      · rcases List.mem_append.mp ms with ms | ms
        · obtain ⟨inside, lo, hi⟩ := (mem s).mp (sub s ms)
          exact ⟨inside, lo, hi.1.le, hi.2.le⟩
        · rw [List.mem_singleton.mp ms]; exact ⟨m, pz, le_rfl⟩
    simpa using height_lower hY fit

/-! ### The windows of the pairs -/

theorem all_end (a : ℤ) (s : Prop) [Decidable s] (t : ℤ → Prop) : (∀ b ∈ (if s then none else some a), t b) ↔ (s ∨ t a) := by
  split_ifs with h <;> simp [h]

theorem holds_iff (k : ℕ) (u : ℤ × ℤ) (y : ℤ) : (Win.of Y k u).Holds y ↔ (u.1 ≤ Fixed.bottom Y ∨ u.1 < y) ∧ (Fixed.top Y ≤ u.2 ∨ y ≤ u.2) :=
  and_congr (all_end _ _ _) (all_end _ _ _)

theorem covers_iff (k : ℕ) (u : ℤ × ℤ) (i j : ℤ) :
    (Win.of Y k u).Covers i j ↔ (u.1 ≤ Fixed.bottom Y ∨ u.1 ≤ i) ∧ (Fixed.top Y ≤ u.2 ∨ j ≤ u.2) :=
  and_congr (all_end _ _ _) (all_end _ _ _)

theorem holds_of (k : ℕ) (u : ℤ × ℤ) (m : z ∈ Y) : (Win.of Y k u).Holds z.2 ↔ u.1 < z.2 ∧ z.2 ≤ u.2 := by
  have h := Fixed.label_span m
  rw [holds_iff]
  omega

theorem pts_of (k : ℕ) (u : ℤ × ℤ) : (Win.of Y k u).pts Y l r = Y.filter (WaveLIS.interior (l, u.1) (r, u.2)) := by
  apply List.filter_congr
  intro z m
  rw [← Bool.decide_and]
  simp only [WaveLIS.interior]
  exact decide_eq_decide.mpr (by rw [holds_of k u m]; exact ⟨fun h => ⟨h.1.1, h.2.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2.1, h.2.2.2⟩⟩)

theorem nodup_of (hY : Sorted Y) : Y.Nodup := hY.imp fun h e => h.ne (congrArg Prod.fst e)

theorem pts_dots (k : ℕ) (u : ℤ × ℤ) : ((Win.of Y k u).pts Y l r).toFinset = dots Y (l, u.1) (r, u.2) := by rw [pts_of]; rfl

theorem pts_card (hY : Sorted Y) (k : ℕ) (u : ℤ × ℤ) : ((Win.of Y k u).pts Y l r).length = (dots Y (l, u.1) (r, u.2)).card := by
  rw [← pts_dots k, List.toFinset_card_of_nodup]
  exact nodup_of (hY.filter _)

theorem rank_of (hY : Sorted Y) (k : ℕ) (m : z ∈ dots Y (l, u.1) (r, u.2)) : (Win.of Y k u).rank Y l r z = rank Y (l, u.1) z := by
  obtain ⟨inside, lo, hi⟩ := mem_dots.mp m
  refine (height_point hY ((hY.filter _).filter _) inside lo fun t => ?_).symm
  have e : t ∈ (Win.of Y k u).pts Y l r ↔ t ∈ Y ∧ Dom (l, u.1) t ∧ t ≤ (r, u.2) := by rw [← List.mem_toFinset, pts_dots, mem_dots]
  refine (List.mem_filter.trans (and_congr e decide_eq_true_iff)).trans ?_
  constructor
  · rintro ⟨⟨mt, d, _⟩, le, lt⟩
    refine ⟨mt, d, lt_of_le_of_ne le fun e => ?_, lt⟩
    rcases pairwise_total hY mt inside with rfl | s | s
    · exact lt_irrefl _ lt
    · exact s.ne e
    · exact s.ne e.symm
  · rintro ⟨mt, d, dz⟩
    exact ⟨⟨mt, d, dz.1.le.trans hi.1, dz.2.le.trans hi.2⟩, dz.1.le, dz.2⟩

/-- **The pivots of a window are the retained layer of its pair.** -/
theorem layer_eq (hY : Sorted Y) (T c k x : ℕ) (u : ℤ × ℤ) : (Win.of Y k u).layer Y l r T c x = kept Y (l, u.1) (r, u.2) (T * 2 ^ k) c x := by
  have same : ((Win.of Y k u).pts Y l r).toFinset.filter (fun z => (Win.of Y k u).rank Y l r z = x) = DirectLIS.layer Y (l, u.1) (r, u.2) x := by
    rw [pts_dots]
    exact Finset.filter_congr fun z m => by rw [rank_of hY k m]
  unfold Win.layer kept allowed
  dsimp only
  rw [same, pts_card hY]
  rfl

theorem mem_wins : w ∈ winsOf T M Y l r ↔ ∃ k ∈ scales T M, ∃ u ∈ Fixed.pairs Y l r (400 * (T * 2 ^ k)), Win.of Y k u = w := by
  simp only [winsOf, Finset.mem_biUnion, Finset.mem_image]

theorem scale_sub (k : ℕ) : ((winsOf T M Y l r).filter fun w => w.k = k) ⊆ (Fixed.pairs Y l r (400 * (T * 2 ^ k))).image (Win.of Y k) := by
  intro w m
  obtain ⟨m, e⟩ := Finset.mem_filter.mp m
  obtain ⟨k, _, u, mu, rfl⟩ := mem_wins.mp m
  subst e
  exact Finset.mem_image_of_mem _ mu

theorem chunks_of (hY : Sorted Y) {cap : ℕ} (hc : 0 < cap) (l r : ℤ) :
    let g := Fixed.greedy Y l r cap (Fixed.top Y) (Fixed.labels Y).card (Fixed.bottom Y)
    Chunks (slice Y l r) cap (Fixed.bottom Y) (Fixed.top Y) g.1 g.2 :=
  Fixed.greedy_chunks hY hc (Fixed.span Y) (Finset.card_filter_le _ _)

theorem adjacent_ends {t : ℤ} {es : List ℤ} : ∀ (a g : ℤ) (gs : List ℤ), g :: gs = es ++ [t] → (a :: (es ++ [t])).Pairwise (· < ·) →
    ∀ u ∈ adjacent a g gs, u.1 ∈ a :: es ∧ u.2 ∈ es ++ [t] ∧ u.1 < u.2 := by
  induction es with
  | nil =>
    intro a g gs e s u m
    obtain ⟨rfl, rfl⟩ : g = t ∧ gs = [] := by simpa using e
    rw [Finset.mem_singleton.mp m]
    simpa using s
  | cons c es ih =>
    intro a g gs e s u m
    obtain ⟨rfl, e'⟩ : g = c ∧ gs = es ++ [t] := by simpa using e
    clear e
    obtain ⟨sa, s'⟩ := List.pairwise_cons.mp s
    cases gs with
    | nil => simp at e'
    | cons d gs =>
      have md : d ∈ es ++ [t] := by rw [← e']; simp
      rw [adjacent, Finset.mem_insert] at m
      rcases m with rfl | m
      · exact ⟨by simp, List.mem_cons_of_mem _ md, sa _ (List.mem_cons_of_mem _ md)⟩
      · split_ifs at m
        · exact absurd m (Finset.notMem_empty _)
        · obtain ⟨h1, h2, h3⟩ := ih g d gs e' s' u m
          exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3⟩

/-- The ends of a pair are in order, not outside, and values of the strip if they are not `bottom` or `top`. -/
theorem pair_ends (hY : Sorted Y) {cap : ℕ} (hc : 0 < cap) : ∀ u ∈ Fixed.pairs Y l r cap, u.1 < u.2 ∧ u.1 < Fixed.top Y ∧ Fixed.bottom Y < u.2 ∧
    (Fixed.bottom Y < u.1 → ∃ z ∈ Y, l < z.1 ∧ z.1 ≤ r ∧ z.2 = u.1) ∧ (u.2 < Fixed.top Y → ∃ z ∈ Y, l < z.1 ∧ z.1 ≤ r ∧ z.2 = u.2) := by
  intro u m
  obtain ⟨es, ch, e⟩ := cuts_exist hY hc l r
  have val := ch.value hY
  have mid : ∀ e ∈ es, Fixed.bottom Y < e ∧ e < Fixed.top Y := by
    intro e m
    obtain ⟨z, mz, _, _, rfl⟩ := val e m
    exact Fixed.label_span mz
  have bt : Fixed.bottom Y < Fixed.top Y := by
    cases Y with
    | nil => simp [Fixed.bottom, Fixed.top, Fixed.labels, left, right]
    | cons z Y => have := Fixed.label_span (List.mem_cons_self (a := z) (l := Y)); omega
  have s : (Fixed.bottom Y :: (es ++ [Fixed.top Y])).Pairwise (· < ·) := by
    rw [← List.cons_append, List.pairwise_append]
    refine ⟨ch.sorted, by simp, fun x mx t mt => ?_⟩
    rw [List.mem_singleton.mp mt]
    rcases List.mem_cons.mp mx with rfl | mx
    · exact bt
    · exact (mid x mx).2
  obtain ⟨h1, h2, h3⟩ := adjacent_ends _ _ _ e s u m
  refine ⟨h3, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rcases List.mem_cons.mp h1 with h | h
    · rw [h]; exact bt
    · exact (mid _ h).2
  · rcases List.mem_append.mp h2 with h | h
    · exact (mid _ h).1
    · rw [List.mem_singleton.mp h]; exact bt
  · rcases List.mem_cons.mp h1 with h | h
    · omega
    · exact val _ h
  · rcases List.mem_append.mp h2 with h | h
    · exact val _ h
    · have := List.mem_singleton.mp h; omega

end O2

end DynLIS.CubeOuter
