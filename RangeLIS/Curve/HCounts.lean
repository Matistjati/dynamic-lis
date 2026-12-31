import RangeLIS.Curve.HGiven

/-!
# Letter H, masks 4: counting in the tree (H4, "The `k` charge is **shared across layers up to logarithms**")

**Paper:** `thm:ordered-maxima`, `lem:star`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.BelowHalf.Meet (Boxed)

variable {ι α : Type} {G : Group ι} {T : Tree ι} {n m t : ℕ}

theorem exists_least (f : α → ℤ) : ∀ {l : List α}, l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, f a ≤ f b
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self, fun b hb => by rw [List.mem_singleton] at hb; rw [hb]⟩
  | a :: a' :: l, _ => by
    obtain ⟨b, b1, b2⟩ := exists_least f (List.cons_ne_nil a' l)
    rcases le_total (f a) (f b) with k | k
    · exact ⟨a, List.mem_cons_self, fun c hc => by rcases List.mem_cons.1 hc with rfl | hc; exacts [le_rfl, k.trans (b2 c hc)]⟩
    · exact ⟨b, List.mem_cons_of_mem _ b1, fun c hc => by rcases List.mem_cons.1 hc with rfl | hc; exacts [k, b2 c hc]⟩

theorem count_eq (l : List α) (p : α → Prop) [DecidablePred p] : (l.filter p).length = sumL l fun x => if p x then 1 else 0 := by
  rw [← sumL_filter, sumL_const, Nat.mul_one]

/-- A property that holds at most `K` times at each depth holds at most `n · K` times. -/
theorem by_depth (hT : G.InTree T n m) {p : ι → Prop} [DecidablePred p] {K : ℕ} (H : ∀ δ, (G.vis.filter fun c => p c ∧ T.dep c = δ).length ≤ K) : (G.vis.filter p).length ≤ n * K := by
  have a : (G.vis.filter p).length = sumL (G.vis.filter p) fun _ => 1 := by rw [sumL_const, Nat.mul_one]
  rw [a, sumL_names (v := List.range n) (c := T.dep) List.nodup_range fun c hc => List.mem_range.2 (hT.deep c (List.mem_filter.1 hc).1)]
  refine (sumL_le (g := fun _ => K) fun δ _ => ?_).trans (le_of_eq (by rw [sumL_const, List.length_range]))
  refine le_trans (le_of_eq ?_) (H δ)
  rw [sumL_filter, count_eq]
  exact sumL_congr fun c _ => by by_cases h1 : p c <;> by_cases h2 : T.dep c = δ <;> simp [h1, h2]

open Classical in
/-- "at most two nodes qualify": a mask is not uniform on the sites of layers of at most two nodes of a depth. -/
theorem touch_count (h : G.Ok t) (hT : G.InTree T n m) {D : ℤ → ℤ → Prop} (hD : Boxed D) {ok : ℤ → ℤ → Prop} :
    (G.vis.filter fun c => ∃ i, ((G.box c).a ≤ i ∧ i < (G.box c).e) ∧ ∃ x x', ((G.box c).x0 ≤ x ∧ x ≤ (G.box c).x1) ∧ ((G.box c).x0 ≤ x' ∧ x' ≤ (G.box c).x1) ∧ D i x ∧ ¬ D i x' ∧ ok i x').length ≤ n * (2 * m) := by
  refine by_depth hT fun δ => ?_
  set p : ι → Prop := fun c => (∃ i, ((G.box c).a ≤ i ∧ i < (G.box c).e) ∧ ∃ x x', ((G.box c).x0 ≤ x ∧ x ≤ (G.box c).x1) ∧ ((G.box c).x0 ≤ x' ∧ x' ≤ (G.box c).x1) ∧ D i x ∧ ¬ D i x' ∧ ok i x') ∧ T.dep c = δ with hp
  by_cases e : G.vis.filter p = []
  · rw [e]; exact Nat.zero_le _
  obtain ⟨c1, a1, a2⟩ := exists_least T.lo e
  obtain ⟨c2, b1, b2⟩ := exists_least (fun c => -T.lo c) e
  obtain ⟨a3, a4⟩ := List.mem_filter.1 a1
  obtain ⟨b3, b4⟩ := List.mem_filter.1 b1
  obtain ⟨⟨i1, i1r, x1, _, x1r, _, d1, _, _⟩, e1⟩ := of_decide_eq_true a4
  obtain ⟨⟨i2, i2r, x2, _, x2r, _, d2, _, _⟩, e2⟩ := of_decide_eq_true b4
  have two : ∀ c ∈ G.vis, p c → (T.dep c = T.dep c1 ∧ T.lo c = T.lo c1 ∧ T.hi c = T.hi c1) ∨ (T.dep c = T.dep c2 ∧ T.lo c = T.lo c2 ∧ T.hi c = T.hi c2) := fun c hc pc => by
    have m1 := a2 c (List.mem_filter.2 ⟨hc, decide_eq_true pc⟩)
    have m2 := b2 c (List.mem_filter.2 ⟨hc, decide_eq_true pc⟩)
    obtain ⟨⟨i, ir, _, x, _, xr, _, nd, _⟩, e3⟩ := pc
    by_contra k
    push_neg at k
    obtain ⟨k1, k2⟩ := k
    have w := hT.inside c hc
    have w1 := hT.inside c1 a3
    have w2 := hT.inside c2 b3
    have g := h.cellX c hc
    have g1 := h.cellX c1 a3
    have g2 := h.cellX c2 b3
    have r := h.range c hc
    have r1 := h.range c1 a3
    have r2 := h.range c2 b3
    have j := (r.2.2.2 i (by omega) (by omega)).1 ir
    have j1 := (r1.2.2.2 i1 (by omega) (by omega)).1 i1r
    have j2 := (r2.2.2.2 i2 (by omega) (by omega)).1 i2r
    have s1 : T.hi c1 < T.lo c := by
      rcases hT.apart c hc c1 a3 (by omega) with q | q | q
      · exact absurd q.2 (k1 (by omega) q.1)
      · omega
      · exact q
    have s2 : T.hi c < T.lo c2 := by
      rcases hT.apart c hc c2 b3 (by omega) with q | q | q
      · exact absurd q.2 (k2 (by omega) q.1)
      · exact q
      · omega
    have o1 : i1 ≤ i := by
      by_contra q
      have := h.ends i i1 (by omega) (by omega) (by omega)
      omega
    have o2 : i ≤ i2 := by
      by_contra q
      have := h.ends i2 i (by omega) (by omega) (by omega)
      omega
    exact nd (hD i1 i2 x1 x2 i x d1 d2 o1 o2 (by omega) (by omega))
  rw [count_eq]
  refine (sumL_le (g := fun c => (if T.dep c = T.dep c1 ∧ T.lo c = T.lo c1 ∧ T.hi c = T.hi c1 then 1 else 0) + if T.dep c = T.dep c2 ∧ T.lo c = T.lo c2 ∧ T.hi c = T.hi c2 then 1 else 0) fun c hc => ?_).trans ?_
  · by_cases pc : p c
    · rw [if_pos pc]
      rcases two c hc pc with q | q
      · rw [if_pos q]; omega
      · rw [if_pos q]; omega
    · rw [if_neg pc]; omega
  · rw [sumL_add, ← count_eq, ← count_eq]
    have f1 := hT.few c1 a3
    have f2 := hT.few c2 b3
    omega

/-- "polylogarithmic incidence at any site". -/
theorem site_count (h : G.Ok t) (hT : G.InTree T n m) (y : ℤ) : (G.vis.filter fun c => (G.box c).x0 ≤ y ∧ y ≤ (G.box c).x1).length ≤ n * m := by
  refine by_depth hT (p := fun c => (G.box c).x0 ≤ y ∧ y ≤ (G.box c).x1) fun δ => ?_
  by_cases e : (G.vis.filter fun c => ((G.box c).x0 ≤ y ∧ y ≤ (G.box c).x1) ∧ T.dep c = δ) = []
  · rw [e]; exact Nat.zero_le _
  obtain ⟨c1, a1⟩ := List.exists_mem_of_ne_nil _ e
  obtain ⟨a3, a4⟩ := List.mem_filter.1 a1
  obtain ⟨y1, e1⟩ := of_decide_eq_true a4
  refine (List.Sublist.length_le (filter_sub fun c hc q => ?_)).trans (hT.few c1 a3)
  obtain ⟨y2, e2⟩ := of_decide_eq_true q
  refine decide_eq_true ⟨by omega, ?_⟩
  have w := hT.inside c hc
  have w1 := hT.inside c1 a3
  rcases hT.apart c hc c1 a3 (by omega) with q | q | q
  · exact q
  · omega
  · omega

/-! ### The supplied corrections -/

theorem sumL_finset (s : Finset ℤ) (f : α → ℤ → ℕ) (l : List α) : (sumL l fun x => ∑ y ∈ s, f x y) = ∑ y ∈ s, sumL l fun x => f x y := by
  induction l with
  | nil => simp [sumL]
  | cons a l ih => simp only [sumL_cons]; rw [Finset.sum_add_distrib, ih]

/-- The variation of the corrections that a layer can see. -/
def Group.corr (G : Group ι) (ls : List (ℤ × ℤ)) (c : ι) : ℕ := sumL ls fun w => vary (fun x => G.f w.1 x - G.fh w.1 x) (max (G.dl w.1) (G.box c).x0) (min (G.dh w.1) (G.box c).x1)

/-- **`Σ_c h_c ≲ h`.** -/
theorem corr_sum (h : G.Ok t) (hT : G.InTree T n m) {ls : List (ℤ × ℤ)} {H : ℕ} (hS : G.Shared ls H) : sumL G.vis (G.corr ls) ≤ n * m * H := by
  classical
  have e : sumL G.vis (G.corr ls) = sumL ls fun w => sumL G.vis fun c => vary (fun x => G.f w.1 x - G.fh w.1 x) (max (G.dl w.1) (G.box c).x0) (min (G.dh w.1) (G.box c).x1) := by
    unfold Group.corr
    induction G.vis with
    | nil => simp only [sumL_nil]; rw [sumL_const, Nat.mul_zero]
    | cons a l ih => simp only [sumL_cons]; rw [sumL_add, ih]
  rw [e]
  have one : ∀ w : ℤ × ℤ, (sumL G.vis fun c => vary (fun x => G.f w.1 x - G.fh w.1 x) (max (G.dl w.1) (G.box c).x0) (min (G.dh w.1) (G.box c).x1)) ≤ vary (fun x => G.f w.1 x - G.fh w.1 x) (G.dl w.1) (G.dh w.1) * (n * m) := fun w => by
    set u : ℤ → ℤ := fun x => G.f w.1 x - G.fh w.1 x
    have a : ∀ c ∈ G.vis, vary u (max (G.dl w.1) (G.box c).x0) (min (G.dh w.1) (G.box c).x1) ≤ ∑ y ∈ Finset.Ico (G.dl w.1) (G.dh w.1), if (G.box c).x0 ≤ y ∧ y ≤ (G.box c).x1 then (u (y + 1) - u y).natAbs else 0 := fun c _ => by
      unfold vary
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset fun y hy => ?_
      rw [Finset.mem_Ico] at hy
      rw [Finset.mem_filter, Finset.mem_Ico]
      omega
    refine (sumL_le a).trans ?_
    rw [sumL_finset]
    unfold vary
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    have b : (sumL G.vis fun c => if (G.box c).x0 ≤ y ∧ y ≤ (G.box c).x1 then (u (y + 1) - u y).natAbs else 0) = (G.vis.filter fun c => (G.box c).x0 ≤ y ∧ y ≤ (G.box c).x1).length * (u (y + 1) - u y).natAbs := by
      rw [← sumL_filter, sumL_const]
    rw [b, Nat.mul_comm]
    refine Nat.mul_le_mul_left _ (le_trans (le_of_eq ?_) (site_count h hT y))
    congr
  refine (sumL_le fun w _ => one w).trans ?_
  rw [sumL_mul, Nat.mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans (sumL_le fun w _ => ?_) hS.sum)
  omega

end RangeLIS.Curve.High
