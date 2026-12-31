module

public import RangeLIS.CubeOuter.ChainDefs
public import RangeLIS.CubeOuter.Contracts
public import RangeLIS.SqrtIndelWave

/-!
# The chain of blocks: the profiles between the blocks

Proofs, no programs. The profile at a position counts the patience tails of the values up to it (`front_eq`), so it is a profile (`frontStmt`).
A block turns the profile at its start into the one at its end (`composeStmt`): a best chain is cut at the last value it takes before the block.
Then what the chain of blocks needs when one cell changes: profiles before the cell stay (`front_low`), and if a block has the same points and
the same profile at its start, then also at its end (`front_strip`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS

namespace O7

/-! ### Sorted lists of points -/

theorem sorted_ext {X Y : Grid} (hX : Sorted X) (hY : Sorted Y) (h : ∀ z, z ∈ X ↔ z ∈ Y) : X = Y :=
  (sublist_of_subset_sorted hY hX fun z hz => (h z).1 hz).antisymm (sublist_of_subset_sorted hX hY fun z hz => (h z).2 hz)

theorem filter_ext {X Y : Grid} (hX : Sorted X) (hY : Sorted Y) {p : Point → Bool} (h : ∀ z, p z = true → (z ∈ X ↔ z ∈ Y)) :
    X.filter p = Y.filter p :=
  sorted_ext (hX.filter _) (hY.filter _) fun z => by
    simp only [List.mem_filter]
    exact ⟨fun ⟨a, b⟩ => ⟨(h z b).1 a, b⟩, fun ⟨a, b⟩ => ⟨(h z b).2 a, b⟩⟩

theorem mem_pointList {a : Arr} : ∀ {x : ℤ} {z : Point}, z ∈ pointList x a ↔ ∃ i : ℕ, a[i]? = some (some z.2) ∧ z.1 = x + i := by
  induction a with
  | nil => intro x z; simp [pointList]
  | cons u a ih =>
    intro x z
    have key : (∃ i : ℕ, (u :: a)[i]? = some (some z.2) ∧ z.1 = x + i) ↔ (u = some z.2 ∧ z.1 = x) ∨ z ∈ pointList (x + 1) a := by
      rw [ih]
      constructor
      · rintro ⟨_ | i, h1, h2⟩
        · exact Or.inl ⟨by simpa using h1, by simpa using h2⟩
        · exact Or.inr ⟨i, by simpa using h1, by push_cast at h2; omega⟩
      · rintro (⟨h1, h2⟩ | ⟨i, h1, h2⟩)
        · exact ⟨0, by simpa using h1, by simpa using h2⟩
        · exact ⟨i + 1, by simpa using h1, by push_cast; omega⟩
    rw [key]
    cases u with
    | none => simp [pointList]
    | some y =>
      rw [pointList, List.mem_cons]
      refine or_congr ⟨fun h => by simp [h], fun ⟨h1, h2⟩ => ?_⟩ Iff.rfl
      exact Prod.ext h2 (Option.some_inj.1 h1).symm

theorem mem_points {a : Arr} {z : Point} : z ∈ points a ↔ ∃ i : ℕ, a[i]? = some (some z.2) ∧ z.1 = i := by
  rw [mem_pointList]; simp

theorem value_mem {a : Arr} {z : Point} (h : z ∈ points a) : z.2 ∈ vals a := by
  rw [← point_values a 0]; exact List.mem_map_of_mem h

/-! ### The profile at a position -/

/-- The values at positions `≤ x`. -/
def before (a : Arr) (x : ℤ) : List ℤ := ((points a).filter fun z => decide (z.1 ≤ x)).map Prod.snd

/-- The tails at a position. -/
def tailsAt (a : Arr) (x : ℤ) : Finset ℤ := patience (before a x)

theorem front_eq (a : Arr) (x j : ℤ) : front a x j = (((tailsAt a x).filter (· ≤ j)).card : ℤ) := by
  unfold tailsAt
  rw [← profile_eq_card_patience]
  unfold front trueStore profile before
  rw [List.filter_map, List.filter_filter]
  congr 4
  funext z
  simp [Bool.and_comm]

theorem tailsAt_eq {a a' : Arr} {x x' : ℤ} (h : front a x = front a' x') : tailsAt a x = tailsAt a' x' :=
  eq_of_card_filter_le fun v => by exact_mod_cast (front_eq a x v).symm.trans ((congrFun h v).trans (front_eq a' x' v))

theorem mem_tailsAt {a : Arr} {x v : ℤ} (h : v ∈ tailsAt a x) : v ∈ vals a := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (mem_of_mem_patience h)
  exact value_mem (List.mem_filter.1 hz).1

theorem tailsAt_card (a : Arr) (x : ℤ) : (before a x).length ≤ a.length := by
  unfold before
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (Fixed.size_points a)

/-- The profile steps only at values of the array. -/
theorem front_step {a : Arr} {x i : ℤ} (h : front a x i ≠ front a x (i - 1)) : i ∈ vals a := by
  by_contra hn
  have h1 := card_filter_le_eq (tailsAt a x) i
  rw [ite_eq_right fun h' => hn (mem_tailsAt h')] at h1
  exact h (by rw [front_eq, front_eq, h1, add_zero])

/-- The whole array. -/
theorem before_all {a : Arr} {x : ℤ} (h : (a.length : ℤ) ≤ x) : before a x = vals a := by
  unfold before
  rw [List.filter_eq_self.2, point_values]
  intro z hz
  have := point_fst hz
  exact decide_eq_true (by omega)

theorem before_neg {a : Arr} {x : ℤ} (h : x < 0) : before a x = [] := by
  unfold before
  rw [List.filter_eq_nil_iff.2, List.map_nil]
  intro z hz
  have := point_fst hz
  simp only [decide_eq_true_eq]; omega

/-- The points of a strip, given by position. -/
def strip (a : Arr) (l r : ℤ) : Grid := (points a).filter fun z => decide (l < z.1 ∧ z.1 ≤ r)

theorem before_next (a : Arr) {l r : ℤ} (h : l ≤ r) : before a r = before a l ++ (strip a l r).map Prod.snd := by
  unfold before strip
  rw [← List.map_append]
  congr 1
  have hs := point_sorted a 0
  refine sorted_ext (hs.filter _) (List.pairwise_append.2 ⟨hs.filter _, hs.filter _, ?_⟩) ?_
  · intro z hz w hw
    have h1 := of_decide_eq_true (List.mem_filter.1 hz).2
    have h2 := of_decide_eq_true (List.mem_filter.1 hw).2
    omega
  · intro z
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, ← and_or_left]
    refine and_congr_right fun _ => ?_
    omega

end O7

open O7 in
theorem frontStmt : FrontStmt := fun a x => ⟨tailsAt a x, front_eq a x⟩

namespace O7

/-- The profile as a score, from any corner below and before all points. -/
theorem front_score {a : Arr} {m lo : ℤ} (h : ∀ z ∈ points a, m < z.1 ∧ lo < z.2) (x j : ℤ) :
    front a x j = score (points a) (m, lo) (x, j) := by
  unfold front trueStore score
  congr 3
  refine List.filter_congr fun z hz => ?_
  simp [WaveLIS.interior, (h z hz).1, (h z hz).2]

theorem exists_corner (a : Arr) (l i : ℤ) : ∃ m lo, m ≤ l ∧ lo ≤ i ∧ ∀ z ∈ points a, m < z.1 ∧ lo < z.2 := by
  obtain ⟨b, hb⟩ := ((points a).map Prod.snd).toFinset.bddBelow
  refine ⟨min l (-1), min i (b - 1), min_le_left _ _, min_le_left _ _, fun z hz => ?_⟩
  have h1 := point_fst hz
  have h2 : b ≤ z.2 := hb (by simpa using ⟨z.1, hz⟩)
  omega

/-- A chain can be cut at every position. -/
theorem exists_split {X C : Grid} {p : Point} {r j : ℤ} (hC : Fits X p (r, j) C) (l : ℤ) (hj : p.2 ≤ j) :
    ∃ i, p.2 ≤ i ∧ i ≤ j ∧ Split C (l, i) := by
  rcases (C.toFinset.filter fun z => z.1 ≤ l).eq_empty_or_nonempty with h | h
  · refine ⟨p.2, le_rfl, hj, fun z hz => Or.inr ⟨?_, (hC.2 z hz).2.1.2⟩⟩
    have := Finset.filter_eq_empty_iff.1 h (List.mem_toFinset.2 hz)
    exact not_le.1 this
  · obtain ⟨w, hw, hm⟩ := Finset.exists_max_image _ Prod.snd h
    obtain ⟨w1, w2⟩ := Finset.mem_filter.1 hw
    rw [List.mem_toFinset] at w1
    obtain ⟨-, d, e⟩ := hC.2 w w1
    refine ⟨w.2, d.2.le, e.2, fun z hz => ?_⟩
    by_cases hl : z.1 ≤ l
    · exact Or.inl ⟨hl, hm z (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hz, hl⟩)⟩
    · refine Or.inr ⟨not_le.1 hl, ?_⟩
      rcases pairwise_total hC.1 w1 hz with rfl | k | k
      · exact absurd w2 hl
      · exact k.2
      · have := k.1; omega

end O7

open O7 in
theorem composeStmt : ComposeStmt := by
  intro a l r j hlr
  have hs := point_sorted a 0
  have low : ∀ i ≤ j, entry (front a l) (points a) l i (r, j) ≤ front a r j := by
    intro i hi
    obtain ⟨m, lo, h1, h2, h3⟩ := exists_corner a l i
    unfold entry
    rw [front_score h3, front_score h3]
    exact score_join hs ⟨h1, h2⟩ ⟨hlr, hi⟩
  obtain ⟨m, lo, h1, h2, h3⟩ := exists_corner a l j
  obtain ⟨C, hC, e⟩ := realize hs (m, lo) (r, j)
  obtain ⟨i, i1, i2, i3⟩ := exists_split hC l h2
  have high : front a r j ≤ entry (front a l) (points a) l i (r, j) := by
    unfold entry
    rw [front_score h3, front_score h3, e]
    exact score_split hs hC i3
  exact ⟨i, ⟨⟨by simp, i2⟩, fun i' _ hi' => (low i' hi').trans high⟩, (low i i2).antisymm high⟩

namespace O7

theorem best_unique {D : ℤ → ℤ} {X : Grid} {l g g' : ℤ} {q : Point} (h : IsBest none D X l q g) (h' : IsBest none D X l q g') : g = g' := by
  obtain ⟨i, w, rfl⟩ := h
  obtain ⟨i', w', rfl⟩ := h'
  exact (w'.2 i (by simp) w.1.2).antisymm (w.2 i' (by simp) w'.1.2)

/-! ### One cell changes -/

/-- The two arrays agree except for the cell `x`. -/
def Off (x : ℤ) (a a' : Arr) : Prop := ∀ z : Point, z.1 ≠ x → (z ∈ points a' ↔ z ∈ points a)

theorem off_set (a : Arr) (x : ℕ) (u : Option ℤ) : Off x a (a.set x u) := fun z hz => point_set a x u 0 (by simpa using hz)

theorem front_low {x y : ℤ} {a a' : Arr} (h : Off x a a') (hy : y < x) : front a y = front a' y := by
  funext j
  unfold front trueStore
  rw [filter_ext (point_sorted a 0) (point_sorted a' 0) fun z hz => (h z (by have := of_decide_eq_true hz; omega)).symm]

/-- The same points in a strip, and the same profile before it: the same profile after it. -/
theorem front_strip {a a' : Arr} {l r : ℤ} (hlr : l ≤ r) (hD : front a l = front a' l)
    (h : ∀ z : Point, l < z.1 → z.1 ≤ r → (z ∈ points a' ↔ z ∈ points a)) : front a r = front a' r := by
  funext j
  have hE : ∀ i, entry (front a l) (points a) l i (r, j) = entry (front a' l) (points a') l i (r, j) := by
    intro i
    unfold entry score
    rw [hD, filter_ext (point_sorted a 0) (point_sorted a' 0) fun z hz => ?_]
    simp only [WaveLIS.interior, decide_eq_true_eq] at hz
    exact (h z hz.1 hz.2.2.1).symm
  obtain ⟨i, w, e⟩ := composeStmt a l r j hlr
  exact best_unique ⟨i, ⟨w.1, fun i' h1 h2 => by rw [← hE, ← hE]; exact w.2 i' h1 h2⟩, (hE i).symm.trans e⟩ (composeStmt a' l r j hlr)

end O7

end DynLIS.CubeOuter
