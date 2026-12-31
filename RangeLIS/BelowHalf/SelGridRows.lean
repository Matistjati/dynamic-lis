module

public import RangeLIS.BelowHalf.SelGridDefs

/-!
# Part 4, the shared cold selector: neighbouring rows of the matrices of the grid

* `score_diff`: a score exceeds another one by at most the number of points that are inside the first rectangle only.
* `column_same`, **`column_osc`**: two starts `(a, z)`, `(a, z + 1)` have the same scores if no point has the height `z + 1`, and otherwise the difference of the two rows
  oscillates by at most the number of these points. The sum over all sites is at most the number of points (`count_sum`).
* **`marks_osc`**: for two marks that follow each other the difference oscillates by at most the number of points in the columns between them plus the number of points with
  heights between them. The sum over all marks is at most twice the number of points (`marks_sum`).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Ord WaveLIS

variable {Z : List Point} {J : ℤ → Prop} {t mk : ℤ → Point} {a b s0 s1 p0 p1 v x1 : ℤ}

/-! ### Two scores -/

theorem score_diff (hZ : Sorted Z) (p q p' q' : Point) (c : Point → Bool) (h : ∀ r ∈ Z, WaveLIS.interior p q r = true → c r = false → WaveLIS.interior p' q' r = true) :
    score Z p q ≤ score Z p' q' + (Z.filter c).length := by
  obtain ⟨C, hC, e⟩ := realize hZ p q
  have hin : ∀ r ∈ C, r ∈ Z ∧ WaveLIS.interior p q r = true := fun r hr => by
    obtain ⟨h1, h2, h3⟩ := hC.2 r hr
    refine ⟨h1, ?_⟩
    simp only [WaveLIS.interior, decide_eq_true_eq]
    exact ⟨h2.1, h2.2, h3.1, h3.2⟩
  have f : WaveLIS.Fits Z p' q' (C.filter fun r => !c r) := by
    refine ⟨hC.1.filter _, fun r hr => ?_⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hr
    have := h r (hin r h1).1 (hin r h1).2 (by simpa using h2)
    simp only [WaveLIS.interior, decide_eq_true_eq] at this
    exact ⟨(hin r h1).1, ⟨this.1, this.2.1⟩, this.2.2⟩
  have g : (C.filter c).length ≤ (Z.filter c).length := by
    refine (DynLIS.sublist_of_subset_sorted (hZ.filter _) ((hC.1.imp fun h => h.1).filter _) fun r hr => ?_).length_le
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hr
    exact List.mem_filter.2 ⟨(hin r h1).1, h2⟩
  have l := fits_le hZ f
  have s := List.length_eq_length_filter_add (l := C) c
  rw [e, s]; push_cast; omega

/-- Points that are counted for at most one index each. -/
theorem count_sum (c : ℤ → Point → Bool) (S : Finset ℤ) : ∀ Z : List Point, (∀ r ∈ Z, ∀ i ∈ S, ∀ j ∈ S, c i r = true → c j r = true → i = j) →
    ∑ i ∈ S, (Z.filter (c i)).length ≤ Z.length := by
  intro Z
  induction Z with
  | nil => intro _; simp
  | cons r Z ih =>
    intro h
    have one : ∑ i ∈ S, (if c i r = true then 1 else 0) ≤ 1 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_le_one]
      intro i hi j hj
      rw [Finset.mem_filter] at hi hj
      exact h r List.mem_cons_self i hi.1 j hj.1 hi.2 hj.2
    have e : ∀ i, ((r :: Z).filter (c i)).length = (Z.filter (c i)).length + if c i r = true then 1 else 0 := fun i => by
      rw [List.filter_cons]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, List.length_cons]
    exact Nat.add_le_add (ih fun r hr => h r (List.mem_cons_of_mem _ hr)) one

/-! ### Starts in one column -/

/-- The number of points with the height `z + 1`. -/
def edgeCount (Z : List Point) (z : ℤ) : ℕ := (Z.filter fun r => decide (r.2 = z + 1)).length

theorem column_near (hZ : Sorted Z) (a z : ℤ) (q : Point) : score Z (a, z + 1) q ≤ score Z (a, z) q ∧ score Z (a, z) q ≤ score Z (a, z + 1) q + edgeCount Z z := by
  refine ⟨(key_step hZ a z q).1, score_diff hZ _ _ _ _ _ fun r _ h1 h2 => ?_⟩
  simp only [WaveLIS.interior, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 ⊢; omega

theorem column_same (hZ : Sorted Z) (a : ℤ) {z : ℤ} (h : ∀ r ∈ Z, r.2 ≠ z + 1) (q : Point) : score Z (a, z) q = score Z (a, z + 1) q := by
  have := column_near hZ a z q
  have e : edgeCount Z z = 0 := by
    unfold edgeCount
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro r hr; simpa using h r hr
  omega

theorem column_osc (hZ : Sorted Z) (I J : ℤ → Prop) (a : ℤ) (t : ℤ → Point) : Osc (gridMat Z I J (fun z => (a, z)) t) (edgeCount Z) := fun z x y _ _ _ _ => by
  have h1 := column_near hZ a z (t x)
  have h2 := column_near hZ a z (t y)
  simp only [gridMat]; omega

theorem column_sum (Z : List Point) (s0 s1 : ℤ) : ∑ z ∈ Finset.Ico s0 s1, edgeCount Z z ≤ Z.length :=
  count_sum (fun z r => decide (r.2 = z + 1)) _ Z fun r _ i _ j _ h1 h2 => by simp only [decide_eq_true_eq] at h1 h2; omega

/-! ### Starts at marks -/

/-- The points in the columns between two marks. -/
def colCount (Z : List Point) (mk : ℤ → Point) (p : ℤ) : ℕ := (Z.filter fun r => decide ((mk (p + 1)).1 < r.1 ∧ r.1 ≤ (mk p).1)).length

/-- The points with heights between two marks. -/
def rowCount (Z : List Point) (mk : ℤ → Point) (p : ℤ) : ℕ := (Z.filter fun r => decide ((mk p).2 < r.2 ∧ r.2 ≤ (mk (p + 1)).2)).length

theorem marks_near (hZ : Sorted Z) {p : ℤ} (h : NW (mk p) (mk (p + 1))) (q : Point) : score Z (mk p) q ≤ score Z (mk (p + 1)) q + rowCount Z mk p ∧
    score Z (mk (p + 1)) q ≤ score Z (mk p) q + colCount Z mk p := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · refine score_diff hZ _ _ _ _ _ fun r _ h3 h4 => ?_
    simp only [WaveLIS.interior, decide_eq_true_eq, decide_eq_false_iff_not] at h3 h4 ⊢; omega
  · refine score_diff hZ _ _ _ _ _ fun r _ h3 h4 => ?_
    simp only [WaveLIS.interior, decide_eq_true_eq, decide_eq_false_iff_not] at h3 h4 ⊢; omega

theorem marks_osc (hZ : Sorted Z) (hm : Marks a b p0 p1 mk) : Osc (legB Z b p0 p1 v x1 mk) fun p => colCount Z mk p + rowCount Z mk p := fun p x y h1 h2 _ _ => by
  have nw := hm.nw p (p + 1) h1.1.1 h2.1.1 (by omega)
  have a1 := marks_near hZ nw (b, x)
  have a2 := marks_near hZ nw (b, y)
  simp only [legB, gridMat]; push_cast; omega

theorem marks_sum (Z : List Point) (hm : Marks a b p0 p1 mk) : ∑ p ∈ Finset.Ico p0 p1, (colCount Z mk p + rowCount Z mk p) ≤ 2 * Z.length := by
  rw [Finset.sum_add_distrib, two_mul]
  have far : ∀ i ∈ Finset.Ico p0 p1, ∀ j ∈ Finset.Ico p0 p1, i < j → NW (mk (i + 1)) (mk j) := fun i hi j hj h => by
    rw [Finset.mem_Ico] at hi hj
    exact hm.nw _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
  refine Nat.add_le_add (count_sum (fun p r => decide ((mk (p + 1)).1 < r.1 ∧ r.1 ≤ (mk p).1)) _ Z fun r _ i hi j hj h1 h2 => ?_)
    (count_sum (fun p r => decide ((mk p).2 < r.2 ∧ r.2 ≤ (mk (p + 1)).2)) _ Z fun r _ i hi j hj h1 h2 => ?_) <;>
  · simp only [decide_eq_true_eq] at h1 h2
    rcases lt_trichotomy i j with h | h | h
    · have := far i hi j hj h; unfold NW at this; omega
    · exact h
    · have := far j hj i hi h; unfold NW at this; omega

end RangeLIS.BelowHalf.Sel
