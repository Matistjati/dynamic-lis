module

public import RangeLIS.BelowHalf.OrderDefs

/-!
# Part 3, orders: products, extreme winners, and what an edit does to a maximum

The matrices may have missing entries.

* `Inc.plus`, `Inc.only`, `Inc.flip`: adding functions of the row and of the column, restriction, transposition.
* **`IsProd.inc`**: a product of two matrices with increasing differences has increasing differences. `exists_prod`: it exists if the sites
  are bounded.
* **`win_swap`**: two best sites in the wrong order are both best in both rows. So the least and the greatest best site never decrease
  (`least_mono`, `greatest_mono`).
* **`raised_iff`**, **`raised_iff_all`**: adding one to some entries raises the maximum iff *some* best site of the lower state is raised, iff
  *every* best site of the higher state is.
* `change_iff`: for a mask with ends `[a, b)`, iff `a ≤` least and greatest `< b`, both of the higher state. `change_up`, `change_down`: the first
  test stays true, the second stays false; `change_between`: the arguments whose maximum changes are an interval.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Ord

open PMat

variable {F M C A B : PMat} {D : ℤ → ℤ → Prop} {a b : ℤ → ℤ}

/-! ### Products -/

/-- For one input, arguments against sites. -/
theorem offer_inc (hM : M.Inc) (i : ℤ) : (offer F M i).Inc := by
  rintro j k z w h1 h2 ⟨a1, a2⟩ ⟨b1, b2⟩
  obtain ⟨⟨h3, h4⟩, h5⟩ := hM h2 h1 b2 a2
  refine ⟨⟨⟨b1, h3⟩, ⟨a1, h4⟩⟩, ?_⟩
  simp only [offer]; linarith

theorem Best.le {j v z : ℤ} (h : Best A j v) (hz : A.ok j z) : A.val j z ≤ v := by
  obtain ⟨w, h1, rfl⟩ := h; exact h1.2 z hz

theorem Best.eq {j v v' : ℤ} (h : Best A j v) (h' : Best A j v') : v = v' := by
  obtain ⟨w, h1, rfl⟩ := h; obtain ⟨w', h2, rfl⟩ := h'
  exact le_antisymm (h2.2 _ h1.1) (h1.2 _ h2.1)

theorem Win.best {j z : ℤ} (h : Win A j z) : Best A j (A.val j z) := ⟨z, h, rfl⟩

/-- **The product has increasing differences.** -/
theorem IsProd.inc (hC : IsProd F M C) (hF : F.Inc) (hM : M.Inc) : C.Inc := by
  intro i t j k h1 h2 h3 h4
  obtain ⟨z, ⟨⟨a1, a2⟩, -⟩, a3⟩ := (hC i k).2 h3
  obtain ⟨w, ⟨⟨b1, b2⟩, -⟩, b3⟩ := (hC t j).2 h4
  simp only [offer] at a1 a2 a3 b1 b2 b3
  rcases le_total z w with h | h
  · obtain ⟨⟨c1, c2⟩, c3⟩ := hM h h2 a2 b2
    have o1 := (hC i j).1.2 ⟨z, a1, c1⟩
    have o2 := (hC t k).1.2 ⟨w, b1, c2⟩
    have l1 := ((hC i j).2 o1).le (z := z) ⟨a1, c1⟩
    have l2 := ((hC t k).2 o2).le (z := w) ⟨b1, c2⟩
    simp only [offer] at l1 l2
    exact ⟨⟨o1, o2⟩, by linarith⟩
  · obtain ⟨⟨c1, c2⟩, c3⟩ := hF h1 h a1 b1
    have o1 := (hC i j).1.2 ⟨w, c1, b2⟩
    have o2 := (hC t k).1.2 ⟨z, c2, a2⟩
    have l1 := ((hC i j).2 o1).le (z := w) ⟨c1, b2⟩
    have l2 := ((hC t k).2 o2).le (z := z) ⟨c2, a2⟩
    simp only [offer] at l1 l2
    exact ⟨⟨o1, o2⟩, by linarith⟩

/-! ### Existence, for bounded sites -/

theorem exists_win {lo hi j : ℤ} (hA : A.Within lo hi) (h : ∃ z, A.ok j z) : ∃ z, Win A j z := by
  classical
  obtain ⟨z, hz⟩ := h
  obtain ⟨w, hw, hw'⟩ := Finset.exists_max_image ((Finset.Icc lo hi).filter (A.ok j)) (A.val j) ⟨z, by simp [hz, hA j z hz]⟩
  simp only [Finset.mem_filter, Finset.mem_Icc] at hw hw'
  exact ⟨w, hw.2, fun u hu => hw' u ⟨hA j u hu, hu⟩⟩

theorem exists_least {lo hi j : ℤ} (hA : A.Within lo hi) (h : ∃ z, A.ok j z) : ∃ z, Least A j z := by
  classical
  obtain ⟨z, hz⟩ := exists_win hA h
  obtain ⟨w, hw, hw'⟩ := Finset.exists_min_image ((Finset.Icc lo hi).filter (Win A j)) id ⟨z, by simp [hz, hA j z hz.1]⟩
  simp only [Finset.mem_filter, Finset.mem_Icc, id] at hw hw'
  exact ⟨w, hw.2, fun u hu => hw' u ⟨hA j u hu.1, hu⟩⟩

theorem exists_greatest {lo hi j : ℤ} (hA : A.Within lo hi) (h : ∃ z, A.ok j z) : ∃ z, Greatest A j z := by
  classical
  obtain ⟨z, hz⟩ := exists_win hA h
  obtain ⟨w, hw, hw'⟩ := Finset.exists_max_image ((Finset.Icc lo hi).filter (Win A j)) id ⟨z, by simp [hz, hA j z hz.1]⟩
  simp only [Finset.mem_filter, Finset.mem_Icc, id] at hw hw'
  exact ⟨w, hw.2, fun u hu => hw' u ⟨hA j u hu.1, hu⟩⟩

theorem exists_prod {lo hi : ℤ} (hF : F.Within lo hi) : ∃ C, IsProd F M C := by
  classical
  have h : ∀ i j, ∃ v, (∃ z, F.ok i z ∧ M.ok z j) → Best (offer F M i) j v := fun i j => by
    by_cases h : ∃ z, F.ok i z ∧ M.ok z j
    · obtain ⟨z, hz⟩ := exists_win (A := offer F M i) (fun j z hz => hF i z hz.1) h
      exact ⟨_, fun _ => hz.best⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose v hv using h
  exact ⟨⟨fun i j => ∃ z, F.ok i z ∧ M.ok z j, v⟩, fun i j => ⟨Iff.rfl, hv i j⟩⟩

/-! ### Extreme winners -/

/-- **Two best sites in the wrong order are best in both rows.** -/
theorem win_swap (hA : A.Inc) {j k z w : ℤ} (hjk : j ≤ k) (hz : Win A k z) (hw : Win A j w) (h : z ≤ w) : Win A j z ∧ Win A k w := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hA hjk h hw.1 hz.1
  have l1 := hw.2 z h1
  have l2 := hz.2 w h2
  exact ⟨⟨h1, fun u hu => (hw.2 u hu).trans (by linarith)⟩, ⟨h2, fun u hu => (hz.2 u hu).trans (by linarith)⟩⟩

theorem least_mono (hA : A.Inc) {j k z w : ℤ} (hjk : j ≤ k) (hw : Least A j w) (hz : Least A k z) : w ≤ z := by
  by_contra h
  exact h (hw.2 z (win_swap hA hjk hz.1 hw.1 (not_le.1 h).le).1)

theorem greatest_mono (hA : A.Inc) {j k z w : ℤ} (hjk : j ≤ k) (hw : Greatest A j w) (hz : Greatest A k z) : w ≤ z := by
  by_contra h
  exact h (hz.2 w (win_swap hA hjk hz.1 hw.1 (not_le.1 h).le).2)

/-! ### One added to some entries -/

theorem Raised.le (h : Raised A B D) {j z : ℤ} (hz : A.ok j z) : A.val j z ≤ B.val j z ∧ B.val j z ≤ A.val j z + 1 := by
  by_cases hd : D j z
  · have := ((h j z).2 hz).1 hd; omega
  · have := ((h j z).2 hz).2 hd; omega

/-- The maximum goes up by one or stays, and it goes up iff **some best site of the lower state is raised**. -/
theorem raised_iff (h : Raised A B D) {j v v' : ℤ} (hv : Best A j v) (hv' : Best B j v') :
    v ≤ v' ∧ v' ≤ v + 1 ∧ (v' = v + 1 ↔ ∃ z, Win A j z ∧ D j z) := by
  obtain ⟨z, hz, rfl⟩ := hv; obtain ⟨w, hw, rfl⟩ := hv'
  have h1 := h.le hz.1
  have hw' := (h j w).1.1 hw.1
  have h2 := h.le hw'
  have h3 := hw.2 z ((h j z).1.2 hz.1)
  have h4 := hz.2 w hw'
  refine ⟨by omega, by omega, fun e => ⟨w, ⟨hw', fun u hu => (hz.2 u hu).trans (by omega)⟩, ?_⟩, fun ⟨u, hu, hd⟩ => ?_⟩
  · by_contra hd
    have := ((h j w).2 hw').2 hd; omega
  · have h5 := ((h j u).2 hu.1).1 hd
    have h6 := hw.2 u ((h j u).1.2 hu.1)
    have h7 := hu.2 z hz.1
    omega

/-- It goes up iff **every best site of the higher state is raised**. -/
theorem raised_iff_all (h : Raised A B D) {j v v' : ℤ} (hv : Best A j v) (hv' : Best B j v') : v' = v + 1 ↔ ∀ z, Win B j z → D j z := by
  obtain ⟨h1, h2, h3⟩ := raised_iff h hv hv'
  constructor
  · rintro e z hz
    by_contra hd
    have hz' := (h j z).1.1 hz.1
    have h4 := ((h j z).2 hz').2 hd
    have h5 := hv.le hz'
    have h6 := hz.best.eq hv'
    omega
  · intro hall
    obtain ⟨z, hz, rfl⟩ := hv
    by_contra hne
    have hz' := (h j z).1.2 hz.1
    have h4 := h.le hz.1
    have h5 := hv'.le hz'
    have hw : Win B j z := ⟨hz', fun u hu => (hv'.le hu).trans (by omega)⟩
    exact hne (h3.2 ⟨z, hz, hall z hw⟩)

/-! ### Which arguments change -/

/-- The two tests at one argument, by the extreme winners of the higher state. The slice of `D` has to be `[a, b)` only where entries exist. -/
theorem change_iff (h : Raised A B D) {j v v' l g : ℤ} (hD : ∀ z, A.ok j z → (D j z ↔ a j ≤ z ∧ z < b j)) (hv : Best A j v) (hv' : Best B j v')
    (hl : Least B j l) (hg : Greatest B j g) : v' = v + 1 ↔ a j ≤ l ∧ g < b j := by
  rw [raised_iff_all h hv hv']
  constructor
  · intro hall
    exact ⟨((hD l ((h j l).1.1 hl.1.1)).1 (hall l hl.1)).1, ((hD g ((h j g).1.1 hg.1.1)).1 (hall g hg.1)).2⟩
  · rintro ⟨h1, h2⟩ z hz
    exact (hD z ((h j z).1.1 hz.1)).2 ⟨h1.trans (hl.2 z hz), (hg.2 z hz).trans_lt h2⟩

theorem change_up (hB : B.Inc) (ha : Antitone a) {j k l l' : ℤ} (hjk : j ≤ k) (hl : Least B j l) (hl' : Least B k l') (h : a j ≤ l) : a k ≤ l' :=
  (ha hjk).trans (h.trans (least_mono hB hjk hl hl'))

theorem change_down (hB : B.Inc) (hb : Antitone b) {j k g g' : ℤ} (hjk : j ≤ k) (hg : Greatest B j g) (hg' : Greatest B k g') (h : g' < b k) : g < b j :=
  (greatest_mono hB hjk hg hg').trans_lt (h.trans_le (hb hjk))

/-- **The arguments whose maximum changes are an interval** (among those where the maximum exists). -/
theorem change_between (h : Raised A B D) (hB : B.Inc) {lo hi : ℤ} (hW : B.Within lo hi) (ha : Antitone a) (hb : Antitone b)
    (hD : ∀ j z, A.ok j z → (D j z ↔ a j ≤ z ∧ z < b j)) {f f' : ℤ → ℤ} {i j k : ℤ} (hij : i ≤ j) (hjk : j ≤ k)
    (hf : ∀ x, i ≤ x → x ≤ k → Best A x (f x) ∧ Best B x (f' x)) (hi : f' i = f i + 1) (hk : f' k = f k + 1) : f' j = f j + 1 := by
  have ext : ∀ x, i ≤ x → x ≤ k → ∃ l g, Least B x l ∧ Greatest B x g := fun x h1 h2 => by
    obtain ⟨z, hz, _⟩ := (hf x h1 h2).2
    obtain ⟨l, hl⟩ := exists_least hW ⟨z, hz.1⟩
    obtain ⟨g, hg⟩ := exists_greatest hW ⟨z, hz.1⟩
    exact ⟨l, g, hl, hg⟩
  have hik := hij.trans hjk
  obtain ⟨l1, g1, a1, b1⟩ := ext i le_rfl hik
  obtain ⟨l2, g2, a2, b2⟩ := ext j hij hjk
  obtain ⟨l3, g3, a3, b3⟩ := ext k hik le_rfl
  have t := fun x h1 h2 {l g : ℤ} => change_iff (l := l) (g := g) (a := a) (b := b) (j := x) h (hD x) (hf x h1 h2).1 (hf x h1 h2).2
  exact (t j hij hjk a2 b2).2 ⟨change_up hB ha hij a1 a2 ((t i le_rfl hik a1 b1).1 hi).1, change_down hB hb hjk b2 b3 ((t k hik le_rfl a3 b3).1 hk).2⟩

end RangeLIS.BelowHalf.Ord
