import RangeLIS.Curve.TRawStatements

/-!
# T1: other coordinates for the points of a slab

**Paper:** `lem:static-index`.

* `score_relabel`, `score_turned`: a map of the points that respects both orders, or reverses both, does not change a score.
* `below K s`: `ρ(s)`, the number of members of `K` up to `s`; `rankT_spec`: the bisection for it.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps WaveLIS DynLIS
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock.K3 (last last_iff last_range last_cost_le)

/-! ### Scores in other coordinates -/

/-- A list whose members are images is the image of a list. -/
theorem exists_preimages {Z : List Point} {f : Point → Point} : ∀ {C : List Point}, (∀ y ∈ C, ∃ c ∈ Z, f c = y) → ∃ D : List Point, D.map f = C ∧ ∀ c ∈ D, c ∈ Z
  | [], _ => ⟨[], rfl, by simp⟩
  | y :: C, h => by
    obtain ⟨c, hc, rfl⟩ := h y List.mem_cons_self
    obtain ⟨D, rfl, hD⟩ := exists_preimages fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨c :: D, rfl, List.forall_mem_cons.2 ⟨hc, hD⟩⟩

variable {Z : List Point} {f : Point → Point} {p q p' q' : Point}

theorem score_relabel (hZ : Sorted Z) (hs : ∀ c ∈ Z, ∀ c' ∈ Z, (c.1 < c'.1 ↔ (f c).1 < (f c').1) ∧ (c.2 < c'.2 ↔ (f c).2 < (f c').2))
    (h : ∀ c ∈ Z, (DynLIS.Dom p c ∧ c ≤ q ↔ DynLIS.Dom p' (f c) ∧ f c ≤ q')) : score (Z.map f) p' q' = score Z p q := by
  have hZ' : Sorted (Z.map f) := List.pairwise_map.2 (hZ.imp_of_mem fun a b l => (hs _ a _ b).1.1 l)
  apply le_antisymm
  · obtain ⟨C, hC, e⟩ := realize hZ' p' q'
    obtain ⟨D, rfl, hD⟩ := exists_preimages fun y hy => List.mem_map.1 (hC.2 y hy).1
    rw [e, List.length_map]
    refine fits_le hZ ⟨?_, fun c hc => ⟨hD c hc, (h c (hD c hc)).2 (hC.2 _ (List.mem_map_of_mem hc)).2⟩⟩
    exact (List.pairwise_map.1 hC.1).imp_of_mem fun a b l => ⟨(hs _ (hD _ a) _ (hD _ b)).1.2 l.1, (hs _ (hD _ a) _ (hD _ b)).2.2 l.2⟩
  · obtain ⟨C, hC, e⟩ := realize hZ p q
    rw [e, ← List.length_map (f := f)]
    refine fits_le hZ' ⟨List.pairwise_map.2 (hC.1.imp_of_mem fun a b l => ?_), fun y hy => ?_⟩
    · exact ⟨(hs _ (hC.2 _ a).1 _ (hC.2 _ b).1).1.1 l.1, (hs _ (hC.2 _ a).1 _ (hC.2 _ b).1).2.1 l.2⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
      exact ⟨List.mem_map_of_mem (hC.2 c hc).1, (h c (hC.2 c hc).1).1 (hC.2 c hc).2⟩

theorem turned_order (hZ : Sorted Z) (hs : ∀ c ∈ Z, ∀ c' ∈ Z, (c.1 < c'.1 ↔ (f c').1 < (f c).1) ∧ (c.2 < c'.2 ↔ (f c').2 < (f c).2)) : Sorted (Z.map f).reverse :=
  List.pairwise_reverse.2 (List.pairwise_map.2 (hZ.imp_of_mem fun a b l => (hs _ a _ b).1.1 l))

theorem score_turned (hZ : Sorted Z) (hs : ∀ c ∈ Z, ∀ c' ∈ Z, (c.1 < c'.1 ↔ (f c').1 < (f c).1) ∧ (c.2 < c'.2 ↔ (f c').2 < (f c).2))
    (h : ∀ c ∈ Z, (DynLIS.Dom p c ∧ c ≤ q ↔ DynLIS.Dom q' (f c) ∧ f c ≤ p')) : score (Z.map f).reverse q' p' = score Z p q := by
  have hZ' := turned_order hZ hs
  apply le_antisymm
  · obtain ⟨C, hC, e⟩ := realize hZ' q' p'
    obtain ⟨D, rfl, hD⟩ := exists_preimages fun y hy => List.mem_map.1 (List.mem_reverse.1 (hC.2 y hy).1)
    rw [e, List.length_map, ← List.length_reverse]
    refine fits_le hZ ⟨List.pairwise_reverse.2 ?_, fun c hc => ?_⟩
    · exact (List.pairwise_map.1 hC.1).imp_of_mem fun a b l => ⟨(hs _ (hD _ b) _ (hD _ a)).1.2 l.1, (hs _ (hD _ b) _ (hD _ a)).2.2 l.2⟩
    · rw [List.mem_reverse] at hc
      exact ⟨hD c hc, (h c (hD c hc)).2 (hC.2 _ (List.mem_map_of_mem hc)).2⟩
  · obtain ⟨C, hC, e⟩ := realize hZ p q
    rw [e, ← List.length_map (f := f), ← List.length_reverse]
    refine fits_le hZ' ⟨List.pairwise_reverse.2 (List.pairwise_map.2 (hC.1.imp_of_mem fun a b l => ?_)), fun y hy => ?_⟩
    · exact ⟨(hs _ (hC.2 _ a).1 _ (hC.2 _ b).1).1.1 l.1, (hs _ (hC.2 _ a).1 _ (hC.2 _ b).1).2.1 l.2⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
      exact ⟨List.mem_reverse.2 (List.mem_map_of_mem (hC.2 c hc).1), (h c (hC.2 c hc).1).1 (hC.2 c hc).2⟩

/-! ### Ranks -/

/-- "`ρ(s) = #{c : d < c₂ ≤ s}`" -/
def below (K : List ℤ) (s : ℤ) : ℕ := K.countP fun c => decide (c ≤ s)

theorem below_le (K : List ℤ) (s : ℤ) : below K s ≤ K.length := List.countP_le_length

theorem below_mono (K : List ℤ) {s t : ℤ} (h : s ≤ t) : below K s ≤ below K t :=
  List.countP_mono_left fun c _ hc => by simp only [decide_eq_true_eq] at hc ⊢; omega

theorem below_lt {K : List ℤ} {c s : ℤ} (hc : c ∈ K) (h : s < c) : below K s < below K c := by
  unfold below
  induction K with
  | nil => cases hc
  | cons a K ih =>
    have m := below_mono K h.le
    unfold below at m
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.1 hc with rfl | hc
    · simp only [decide_eq_true_eq, not_le.2 h, le_refl, if_true, if_false]; omega
    · have := ih hc
      by_cases a1 : a ≤ s
      · simp only [decide_eq_true_eq, a1, a1.trans h.le, if_true]; omega
      · simp only [decide_eq_true_eq, a1, if_false]; omega

/-- "The score changes only at occupied heights": a member is compared like its rank. -/
theorem below_lt_iff {K : List ℤ} {c s : ℤ} (hc : c ∈ K) : below K s < below K c ↔ s < c :=
  ⟨fun h => by by_contra h'; have := below_mono K (not_lt.1 h'); omega, below_lt hc⟩

theorem below_pos {K : List ℤ} {c : ℤ} (hc : c ∈ K) : 1 ≤ below K c := List.countP_pos_iff.2 ⟨c, hc, by simp⟩

theorem below_perm {K K' : List ℤ} (h : K.Perm K') (s : ℤ) : below K s = below K' s := h.countP_eq _

/-- In an ordered list the members up to `s` come first. -/
theorem getD_le_iff : ∀ {K : List ℤ}, K.Pairwise (· ≤ ·) → ∀ (i : ℕ) (s : ℤ), i < K.length → (K.getD i 0 ≤ s ↔ i < below K s)
  | [], _, i, _, h => by simp at h
  | a :: K, hK, 0, s, _ => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hK
    simp only [below, List.getD_cons_zero, List.countP_cons, decide_eq_true_eq]
    by_cases a1 : a ≤ s
    · simp [a1]
    · have : K.countP (fun c => decide (c ≤ s)) = 0 := List.countP_eq_zero.2 fun c hc => by have := h1 c hc; simp only [decide_eq_true_eq]; omega
      simp [a1, this]
  | a :: K, hK, i + 1, s, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hK
    have ih := getD_le_iff h2 i s (by simpa using h)
    simp only [below, List.getD_cons_succ, List.countP_cons, decide_eq_true_eq] at ih ⊢
    by_cases a1 : a ≤ s
    · rw [ih]; simp [a1]
    · have e : K.countP (fun c => decide (c ≤ s)) = 0 := List.countP_eq_zero.2 fun c hc => by have := h1 c hc; simp only [decide_eq_true_eq]; omega
      rw [ih]; simp [a1, e]

/-- **The rank by bisection.** -/
theorem rankT_spec {K : List ℤ} (hK : K.Pairwise (· ≤ ·)) {n : ℕ} (hn : K.length ≤ n) (s : ℤ) : (rankT K.toArray s).val = below K s ∧ (rankT K.toArray s).cost ≤ lg n + 1 := by
  have hd : DynLIS.CubeBlock.K3.Down 0 ((K.toArray.size : ℤ) - 1) fun k => (return decide (K.toArray.getD k.toNat 0 ≤ s) : Steps Bool) := fun i j a b c h => by
    have e : ∀ k : ℤ, K.toArray.getD k.toNat 0 = K.getD k.toNat 0 := fun k => by simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
    simp only [val_pure, decide_eq_true_eq, e, List.size_toArray] at h c ⊢
    rw [getD_le_iff hK _ _ (by omega)] at h ⊢
    omega
  have e : ∀ k : ℤ, K.toArray.getD k.toNat 0 = K.getD k.toNat 0 := fun k => by simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have r := last_range (fun k => (return decide (K.toArray.getD k.toNat 0 ≤ s) : Steps Bool)) (show (0 : ℤ) ≤ ((K.toArray.size : ℤ) - 1) + 1 by omega)
  have key := fun i h1 h2 => last_iff hd (i := i) h1 h2
  have c := last_cost_le (N := n) (κ := 0) (p := fun k => (return decide (K.toArray.getD k.toNat 0 ≤ s) : Steps Bool)) (lo := 0) (hi := (K.toArray.size : ℤ) - 1)
    (by simp only [List.size_toArray]; omega) fun i _ _ => le_rfl
  simp only [rankT, val_bind, val_pure, cost_bind, cost_pure]
  generalize last 0 ((K.toArray.size : ℤ) - 1) (fun k => (return decide (K.toArray.getD k.toNat 0 ≤ s) : Steps Bool)) = L at *
  simp only [val_pure, decide_eq_true_eq, e, List.size_toArray] at key r
  have b := below_le K s
  refine ⟨?_, by omega⟩
  rcases lt_trichotomy (L.val + 1) (below K s : ℤ) with h | h | h
  · have := (key (L.val + 1) (by omega) (by omega)).1 ((getD_le_iff hK _ _ (by omega)).2 (by omega)); omega
  · exact h
  · have := (getD_le_iff hK _ _ (by omega)).1 ((key L.val (by omega) (by omega)).2 le_rfl); omega

end RangeLIS.Curve
