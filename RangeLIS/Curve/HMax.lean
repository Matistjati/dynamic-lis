import RangeLIS.Curve.HBasic

/-!
# Letter H, proofs 1: maxima on intervals, winners, oscillation, and "why the orders suffice" (H1, first paragraph)

**Paper:** `thm:ordered-maxima`, `sec:ordered-task`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.BelowHalf.Meet (Rising Mat)

variable {lo hi a b c d x y p q r s t j k : ℤ} {f g : ℤ → ℤ} {M : Mat}

/-! ### Maxima -/

theorem le_mx (h : lo ≤ x) (h' : x ≤ hi) : f x ≤ mx lo hi f := by
  rw [mx, dif_pos (h.trans h')]
  exact Finset.le_sup' f (Finset.mem_Icc.2 ⟨h, h'⟩)

theorem mx_mem (h : lo ≤ hi) : ∃ x, lo ≤ x ∧ x ≤ hi ∧ mx lo hi f = f x := by
  rw [mx, dif_pos h]
  obtain ⟨x, hx, e⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.2 h) f
  exact ⟨x, (Finset.mem_Icc.1 hx).1, (Finset.mem_Icc.1 hx).2, e⟩

theorem mx_le (h : lo ≤ hi) (H : ∀ x, lo ≤ x → x ≤ hi → f x ≤ c) : mx lo hi f ≤ c := by
  obtain ⟨x, h1, h2, e⟩ := mx_mem (f := f) h
  rw [e]; exact H x h1 h2

theorem Best.eq (h : Best lo hi f x) : f x = mx lo hi f :=
  le_antisymm (le_mx h.1.1 h.1.2) (mx_le (h.1.1.trans h.1.2) h.2)

theorem best_iff : Best lo hi f x ↔ (lo ≤ x ∧ x ≤ hi) ∧ f x = mx lo hi f :=
  ⟨fun h => ⟨h.1, h.eq⟩, fun h => ⟨h.1, fun y h1 h2 => h.2 ▸ le_mx h1 h2⟩⟩

theorem mx_congr (h : ∀ x, lo ≤ x → x ≤ hi → f x = g x) : mx lo hi f = mx lo hi g := by
  by_cases q : lo ≤ hi
  · refine le_antisymm (mx_le q fun x h1 h2 => ?_) (mx_le q fun x h1 h2 => ?_)
    · rw [h x h1 h2]; exact le_mx h1 h2
    · rw [← h x h1 h2]; exact le_mx h1 h2
  · rw [mx, mx, dif_neg q, dif_neg q]

theorem mx_sub (h : a ≤ lo) (h' : hi ≤ b) (q : lo ≤ hi) : mx lo hi f ≤ mx a b f :=
  mx_le q fun _ h1 h2 => le_mx (h.trans h1) (h2.trans h')

theorem exists_first (h : lo ≤ hi) (f : ℤ → ℤ) : ∃ x, First lo hi f x := by
  obtain ⟨x, h1, h2, e⟩ := mx_mem (f := f) h
  have ne : ((Finset.Icc lo hi).filter fun x => f x = mx lo hi f).Nonempty := ⟨x, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, e.symm⟩⟩
  have m := Finset.min'_mem _ ne
  rw [Finset.mem_filter, Finset.mem_Icc] at m
  exact ⟨_, best_iff.2 m, fun y hy => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 hy.1, hy.eq⟩)⟩

theorem First.unique (h : First lo hi f x) (h' : First lo hi f y) : x = y := le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)

theorem First.congr (e : ∀ x, lo ≤ x → x ≤ hi → f x = g x) (h : First lo hi f x) : First lo hi g x := by
  have m := mx_congr e
  have b : ∀ {y}, Best lo hi f y ↔ Best lo hi g y := fun {y} => by
    rw [best_iff, best_iff, m]
    exact ⟨fun q => ⟨q.1, by rw [← e y q.1.1 q.1.2]; exact q.2⟩, fun q => ⟨q.1, by rw [e y q.1.1 q.1.2]; exact q.2⟩⟩
  exact ⟨b.1 h.1, fun y hy => h.2 y (b.2 hy)⟩

/-! ### Oscillation -/

theorem sub_le_osc (h1 : lo ≤ p) (h2 : p ≤ hi) (h3 : lo ≤ q) (h4 : q ≤ hi) : f p - f q ≤ osc lo hi f := by
  have := le_mx (f := f) h1 h2
  have := le_mx (f := fun x => -f x) h3 h4
  unfold osc; omega

theorem osc_nonneg (h : lo ≤ hi) : 0 ≤ osc lo hi f := by
  have := sub_le_osc (f := f) (le_refl lo) h (le_refl lo) h
  omega

theorem osc_le (h : lo ≤ hi) (H : ∀ p q, lo ≤ p → p ≤ hi → lo ≤ q → q ≤ hi → f p - f q ≤ c) : osc lo hi f ≤ c := by
  obtain ⟨x, h1, h2, e⟩ := mx_mem (f := f) h
  obtain ⟨y, h3, h4, e'⟩ := mx_mem (f := fun x => -f x) h
  have := H x y h1 h2 h3 h4
  unfold osc; omega

theorem osc_sub (h : a ≤ lo) (h' : hi ≤ b) (q : lo ≤ hi) : osc lo hi f ≤ osc a b f :=
  osc_le q fun _ _ h1 h2 h3 h4 => sub_le_osc (h.trans h1) (h2.trans h') (h.trans h3) (h4.trans h')

/-! ### Increasing differences -/

theorem Rising.use (h : Rising (full a b c d) M) (h1 : a ≤ s) (h2 : s ≤ t) (h3 : t ≤ b) (h4 : c ≤ j) (h5 : j ≤ k) (h6 : k ≤ d) : M s k + M t j ≤ M s j + M t k :=
  h s t j k ⟨h1, by show s < b + 1; omega⟩ h2 ⟨⟨h1.trans h2, by show t < b + 1; omega⟩, h4, by show j < d + 1; omega⟩ h5 (by show k < d + 1; omega)

theorem rising_of (h : ∀ s t j k, a ≤ s → s ≤ t → t ≤ b → c ≤ j → j ≤ k → k ≤ d → M s k + M t j ≤ M s j + M t k) : Rising (full a b c d) M :=
  fun s t j k h1 h2 h3 h4 h5 => h s t j k h1.1 h2 (by have : t < b + 1 := h3.1.2; omega) h3.2.1 h4 (by have : k < d + 1 := h5; omega)

theorem Rising.flip (h : Rising (full a b c d) M) : Rising (full c d a b) (flip M) :=
  rising_of fun s t j k h1 h2 h3 h4 h5 h6 => by have := Rising.use h h4 h5 h6 h1 h2 h3; unfold Curve.flip; omega

/-- "The least winning sites are nondecreasing": exchange. -/
theorem first_mono (h : Rising (full a b c d) M) (h1 : a ≤ s) (h2 : s ≤ t) (h3 : t ≤ b) (hx : First c d (M s) x) (hy : First c d (M t) y) : x ≤ y := by
  by_contra q
  have q : y < x := not_le.1 q
  have e := Rising.use h h1 h2 h3 hy.1.1.1 q.le hx.1.1.2
  have e1 := hx.1.2 y hy.1.1.1 hy.1.1.2
  have e2 := hy.1.2 x hx.1.1.1 hx.1.1.2
  have : x ≤ y := hx.2 y (best_iff.2 ⟨hy.1.1, by rw [← hx.1.eq]; omega⟩)
  omega

/-- The same for a winner at the later row that is not the least, and the least one at the earlier row. -/
theorem first_le_best (h : Rising (full a b c d) M) (h1 : a ≤ s) (h2 : s ≤ t) (h3 : t ≤ b) (hx : First c d (M s) x) (hy : Best c d (M t) y) : x ≤ y := by
  obtain ⟨z, hz⟩ := exists_first (hy.1.1.trans hy.1.2) (M t)
  exact (first_mono h h1 h2 h3 hx hz).trans (hz.2 _ hy)

/-- "Values `W_i(p)` have increasing differences on common domains by max-plus composition." -/
theorem Rising.prod {F A : Mat} {x0 x1 : ℤ} (hF : Rising (full a b x0 x1) F) (hA : Rising (full x0 x1 c d) A) (hx : x0 ≤ x1) :
    Rising (full a b c d) fun i p => mx x0 x1 fun x => F i x + A x p :=
  rising_of fun s t j k h1 h2 h3 h4 h5 h6 => by
    obtain ⟨x, x1', x2, e⟩ := mx_mem (f := fun x => F s x + A x k) hx
    obtain ⟨y, y1, y2, e'⟩ := mx_mem (f := fun x => F t x + A x j) hx
    rw [e, e']
    rcases le_total x y with q | q
    · -- exchange the pivots
      have := Rising.use hA x1' q y2 h4 h5 h6
      have := le_mx (f := fun x => F s x + A x j) x1' x2
      have := le_mx (f := fun x => F t x + A x k) y1 y2
      omega
    · -- exchange the inputs
      have := Rising.use hF h1 h2 h3 y1 q x2
      have := le_mx (f := fun x => F s x + A x j) y1 y2
      have := le_mx (f := fun x => F t x + A x k) x1' x2
      omega

/-- Adding functions of one index. -/
theorem Rising.plus (h : Rising (full a b c d) M) (u v : ℤ → ℤ) : Rising (full a b c d) fun s j => u s + M s j + v j :=
  rising_of fun s t j k h1 h2 h3 h4 h5 h6 => by have := Rising.use h h1 h2 h3 h4 h5 h6; omega

theorem Rising.add {N : Mat} (h : Rising (full a b c d) M) (h' : Rising (full a b c d) N) : Rising (full a b c d) fun s j => M s j + N s j :=
  rising_of fun s t j k h1 h2 h3 h4 h5 h6 => by have := Rising.use h h1 h2 h3 h4 h5 h6; have := Rising.use h' h1 h2 h3 h4 h5 h6; omega

theorem Rising.mono {a' b' c' d' : ℤ} (h : Rising (full a b c d) M) (h1 : a ≤ a') (h2 : b' ≤ b) (h3 : c ≤ c') (h4 : d' ≤ d) : Rising (full a' b' c' d') M :=
  rising_of fun s t j k g1 g2 g3 g4 g5 g6 => Rising.use h (h1.trans g1) g2 (g3.trans h2) (h3.trans g4) g5 (g6.trans h4)

/-- Rows replaced through a nondecreasing map. -/
theorem Rising.rows {e : ℤ → ℤ} {a' b' : ℤ} (h : Rising (full a b c d) M) (he : ∀ s t, a' ≤ s → s ≤ t → t ≤ b' → e s ≤ e t) (h1 : ∀ s, a' ≤ s → s ≤ b' → a ≤ e s ∧ e s ≤ b) : Rising (full a' b' c d) fun s j => M (e s) j :=
  rising_of fun s t _ _ g1 g2 g3 g4 g5 g6 => Rising.use h (h1 s g1 (g2.trans g3)).1 (he s t g1 g2 g3) (h1 t (g1.trans g2) g3).2 g4 g5 g6

/-! ### Variation -/

theorem vary_self : vary f lo lo = 0 := by simp [vary]

theorem vary_succ (h : lo ≤ hi) : vary f lo (hi + 1) = vary f lo hi + (f (hi + 1) - f hi).natAbs := by
  unfold vary
  rw [← Finset.insert_Ico_right_eq_Ico_add_one h, Finset.sum_insert (by simp), add_comm]

theorem vary_split (h : lo ≤ q) (h' : q ≤ hi) : vary f lo hi = vary f lo q + vary f q hi := by
  unfold vary
  rw [← Finset.Ico_union_Ico_eq_Ico h h', Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive lo q hi)]

theorem vary_mono (h : a ≤ lo) (h' : hi ≤ b) : vary f lo hi ≤ vary f a b := by
  unfold vary
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico h h')

theorem abs_le_vary (h : lo ≤ p) (h1 : p ≤ q) (h2 : q ≤ hi) : (f q - f p).natAbs ≤ vary f lo hi := by
  refine le_trans ?_ (vary_mono h h2)
  induction q, h1 using Int.leInduction with
  | base => simp
  | succ q hq ih => have := ih (by omega); rw [vary_succ hq]; omega

/-- If every fall of `f` is at most the jump of `y`, the variation of `f` is at most its rise and twice the variation of `y`. -/
theorem vary_up {y : ℤ → ℤ} (h : lo ≤ hi) (H : ∀ p, lo ≤ p → p < hi → f p - f (p + 1) ≤ (y (p + 1) - y p).natAbs) : (vary f lo hi : ℤ) ≤ f hi - f lo + 2 * vary y lo hi := by
  induction hi, h using Int.leInduction with
  | base => simp [vary_self]
  | succ n hn ih =>
    have := ih fun p h1 h2 => H p h1 (by omega)
    have := H n hn (by omega)
    rw [vary_succ hn, vary_succ hn, Nat.cast_add, Nat.cast_add]; omega

theorem vary_down {y : ℤ → ℤ} (h : lo ≤ hi) (H : ∀ p, lo ≤ p → p < hi → f (p + 1) - f p ≤ (y (p + 1) - y p).natAbs) : (vary f lo hi : ℤ) ≤ f lo - f hi + 2 * vary y lo hi := by
  induction hi, h using Int.leInduction with
  | base => simp [vary_self]
  | succ n hn ih =>
    have := ih fun p h1 h2 => H p h1 (by omega)
    have := H n hn (by omega)
    rw [vary_succ hn, vary_succ hn, Nat.cast_add, Nat.cast_add]; omega

end RangeLIS.Curve.High
