module

public import RangeLIS.CubeBlock.WaveShape
public import RangeLIS.R3CostLoop

/-!
# The look-up in the moved cells

**Proved here:** `edit_leads`: the look-up `lookS` in the two arrays of `bothS` satisfies `Leads`, which is what the searches need.

*How.* An array of `Runs` holds intervals of columns, each with a row, sorted by their last column. The two arrays *cover* the relations `First` and
`Last` (`Covers`; from `first_iff`, `last_iff`). A column has at most one first changed row, so two intervals of one array are disjoint or equal.
Hence the first interval that ends at `t` or later contains the next column `≥ t` that is covered at all (`seek_hit`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

namespace K7

open RangeLIS Steps

variable {X Y : ℤ} {P Q : ℤ → ℤ} {hi : Grid} {z p : Point} {t u : ℤ}

/-! ### Sorted arrays of intervals -/

/-- Cell number `i`. -/
def cell (A : Runs) (i : ℕ) : ℤ × ℤ × ℤ := A.getD i (0, 0, 0)

theorem runsS_val (l : List (ℤ × ℤ × ℤ)) : (∀ x, x ∈ l ↔ ∃ i < (runsS l).val.size, cell (runsS l).val i = x) ∧
    ∀ i j, i < j → j < (runsS l).val.size → (cell (runsS l).val i).1 ≤ (cell (runsS l).val j).1 := by
  have e : (runsS l).val = (msort (fun a b : ℤ × ℤ × ℤ => decide (a.1 ≤ b.1)) l.length l).1.toArray := rfl
  have pm := msort_perm (fun a b : ℤ × ℤ × ℤ => decide (a.1 ≤ b.1)) l.length l
  have so := R3C.msort_pairwise (fun a b : ℤ × ℤ × ℤ => decide (a.1 ≤ b.1)) (fun a b c h h' => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l.length l le_rfl
  rw [e]
  generalize (msort (fun a b : ℤ × ℤ × ℤ => decide (a.1 ≤ b.1)) l.length l).1 = s at pm so
  have cl : ∀ i (h : i < s.length), cell s.toArray i = s[i] := fun i h => by simp [cell, h]
  constructor
  · intro x
    rw [← pm.mem_iff, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, h, rfl⟩
      exact ⟨i, by simpa using h, cl i h⟩
    · rintro ⟨i, h, rfl⟩
      have h' : i < s.length := by simpa using h
      exact ⟨i, h', (cl i h').symm⟩
  · intro i j ij hj
    have hj' : j < s.length := by simpa using hj
    rw [cl i (ij.trans hj'), cl j hj']
    exact of_decide_eq_true (List.pairwise_iff_getElem.mp so i j (ij.trans hj') hj' ij)

/-- The intervals `start < t ≤ stop` of the array say for each column which rows are in relation `D` to it. -/
structure Covers (X Y : ℤ) (A : Runs) (D : ℤ → ℤ → Prop) : Prop where
  sorted : ∀ i j, i < j → j < A.size → (cell A i).1 ≤ (cell A j).1
  order : ∀ i < A.size, -X ≤ (cell A i).2.1 ∧ (cell A i).2.1 < (cell A i).1 ∧ (cell A i).1 ≤ Y
  same : ∀ i < A.size, ∀ j < A.size, (cell A i).2.2 = (cell A j).2.2 → cell A i = cell A j
  hit : ∀ t e, IsV X Y t → (D e t ↔ ∃ i < A.size, (cell A i).2.2 = e ∧ (cell A i).2.1 < t ∧ t ≤ (cell A i).1)
  uniq : ∀ t e e', IsV X Y t → D e t → D e' t → e = e'

theorem seekS_val {A : Runs} (so : ∀ i j, i < j → j < A.size → (cell A i).1 ≤ (cell A j).1) (t : ℤ) :
    ((seekS A t).val < A.size → t ≤ (cell A (seekS A t).val).1) ∧ ∀ j < (seekS A t).val, (cell A j).1 < t := by
  have e : (seekS A t).val = (bsearch (fun i => decide (t ≤ (cell A i).1)) 0 A.size).1 := by
    simp only [seekS, val_bind, search_val, val_pure, cell]
    rfl
  obtain ⟨_, _, hit, miss⟩ := bsearch_spec (fun i => decide (t ≤ (cell A i).1)) (Nat.zero_le A.size) (fun x y _ xy yl h => by
    rcases xy.eq_or_lt with rfl | lt
    · exact h
    · exact decide_eq_true ((of_decide_eq_true h).trans (so x y lt yl)))
  rw [e]
  exact ⟨fun h => of_decide_eq_true (hit h), fun j h => not_le.mp (of_decide_eq_false (miss j (Nat.zero_le _) h))⟩

/-- The interval that is found contains the next covered column. -/
theorem seek_hit {A : Runs} {D : ℤ → ℤ → Prop} (C : Covers X Y A D) (ht : IsV X Y t) {i : ℕ} (hi : i = (seekS A t).val) :
    (i < A.size → IsV X Y (max t ((cell A i).2.1 + 1)) ∧ D (cell A i).2.2 (max t ((cell A i).2.1 + 1)) ∧
      ∀ u e, IsV X Y u → t ≤ u → D e u → max t ((cell A i).2.1 + 1) ≤ u) ∧
    (¬ i < A.size → ∀ u e, IsV X Y u → t ≤ u → ¬ D e u) := by
  subst hi
  obtain ⟨h1, h2⟩ := seekS_val C.sorted t
  generalize (seekS A t).val = i at h1 h2
  constructor
  · intro hi
    have ti := h1 hi
    obtain ⟨o1, o2, o3⟩ := C.order i hi
    have t1 := ht.1
    have v : IsV X Y (max t ((cell A i).2.1 + 1)) := ⟨by omega, by omega⟩
    refine ⟨v, (C.hit _ _ v).mpr ⟨i, hi, rfl, by omega, by omega⟩, fun u e hu tu d => ?_⟩
    obtain ⟨j, hj, rfl, j1, j2⟩ := (C.hit u e hu).mp d
    by_contra lt
    have ij : i ≤ j := by
      by_contra c
      have := h2 j (by omega)
      omega
    have le : (cell A i).1 ≤ (cell A j).1 := by
      rcases ij.eq_or_lt with rfl | c
      · exact le_rfl
      · exact C.sorted i j c hj
    have vc : IsV X Y ((cell A i).2.1 + 1) := ⟨by omega, by omega⟩
    have eq := C.same i hi j hj (C.uniq _ _ _ vc ((C.hit _ _ vc).mpr ⟨i, hi, rfl, by omega, by omega⟩)
      ((C.hit _ _ vc).mpr ⟨j, hj, rfl, by omega, by omega⟩))
    rw [← eq] at j1
    omega
  · intro no u e hu tu d
    obtain ⟨j, hj, _, _, j2⟩ := (C.hit u e hu).mp d
    have := h2 j (by omega)
    omega

/-! ### The look-up -/

variable {Ch : ℤ → ℤ → Prop} {A B : Runs}

/-- Either the next column with changed rows, with the edges before the first and after the last of them; or there is none. -/
theorem lookS_val (s : Shape X Y Ch) (CA : Covers X Y A (First X Y Ch)) (CB : Covers X Y B (Last X Y Ch)) (ht : IsV X Y t) {g : Guide}
    (hg : g = (lookS Y A B t).val) :
    (IsV X Y g.1 ∧ t ≤ g.1 ∧ First X Y Ch (g.2.1 - 1) g.1 ∧ Last X Y Ch g.2.2 g.1 ∧ ∀ u w, IsV X Y u → t ≤ u → IsV X Y w → Ch w u → g.1 ≤ u) ∨
    (g.1 = Y + 1 ∧ ∀ u w, IsV X Y u → t ≤ u → IsV X Y w → ¬ Ch w u) := by
  obtain ⟨h1, h2⟩ := seek_hit CA ht rfl
  subst hg
  simp only [lookS, val_bind, val_ite, val_pure]
  by_cases hi : (seekS A t).val < A.size
  · left
    obtain ⟨v, d, next⟩ := h1 hi
    simp only [hi, ite_true]
    change IsV X Y (max t ((cell A (seekS A t).val).2.1 + 1)) ∧ t ≤ max t ((cell A (seekS A t).val).2.1 + 1) ∧
      First X Y Ch ((cell A (seekS A t).val).2.2 + 1 - 1) (max t ((cell A (seekS A t).val).2.1 + 1)) ∧
      Last X Y Ch (cell B (seekS B (max t ((cell A (seekS A t).val).2.1 + 1))).val).2.2 (max t ((cell A (seekS A t).val).2.1 + 1)) ∧
      ∀ u w, IsV X Y u → t ≤ u → IsV X Y w → Ch w u → max t ((cell A (seekS A t).val).2.1 + 1) ≤ u
    have tc := le_max_left t ((cell A (seekS A t).val).2.1 + 1)
    generalize max t ((cell A (seekS A t).val).2.1 + 1) = c at v d next tc ⊢
    refine ⟨v, tc, by rwa [add_sub_cancel_right], ?_, fun u w hu tu hw c' => ?_⟩
    · obtain ⟨f, hf⟩ := last_exists s v (edge_right d.1) d.2.2
      obtain ⟨k1, k2⟩ := seek_hit CB v rfl
      by_cases hj : (seekS B c).val < B.size
      · obtain ⟨_, d', next'⟩ := k1 hj
        have e : max c ((cell B (seekS B c).val).2.1 + 1) = c := le_antisymm (next' c f v le_rfl hf) (le_max_left _ _)
        rwa [e] at d'
      · exact absurd hf (k2 hj c f v le_rfl)
    · obtain ⟨e, he⟩ := first_exists s hu hw c'
      exact next u e hu tu he
  · right
    simp only [hi, ite_false]
    refine ⟨trivial, fun u w hu tu hw c' => ?_⟩
    obtain ⟨e, he⟩ := first_exists s hu hw c'
    exact h2 hi u e hu tu he

theorem look_leads (s : Shape X Y Ch) (CA : Covers X Y A (First X Y Ch)) (CB : Covers X Y B (Last X Y Ch)) {T : Transfer} (unit : T.UnitChange)
    (rows : ∀ c, ∀ w ∈ T.live c, IsV X Y w) (ch : ∀ w t, IsV X Y t → w ∈ T.live t → (T.low w t < T.high w t ↔ Ch w t)) :
    Leads T X Y fun t => (lookS Y A B t).val := by
  refine ⟨fun t ht => ?_, fun t u ht hu tu near => ?_, fun t ht near => ?_, fun t ht lt hr d => ?_⟩
  · rcases lookS_val s CA CB ht rfl with h | h
    · exact h.2.1
    · have := ht.2
      omega
  · rcases lookS_val s CA CB hu rfl with ⟨vu, hu', fu, lu, _⟩ | h
    · rcases lookS_val s CA CB ht rfl with ⟨vt, _, ft, lt, next⟩ | h
      · have le := next _ _ vu (tu.trans hu') (edge_right fu.1) fu.2.2
        have a := first_anti s vt vu le ft fu
        exact ⟨le, by omega, last_anti s vt vu le lt lu⟩
      · exact absurd fu.2.2 (h.2 _ _ vu (tu.trans hu') (edge_right fu.1))
    · omega
  · rcases lookS_val s CA CB ht rfl with ⟨vt, _, ft, lt, _⟩ | h
    · intro w hw
      rw [ch w _ vt hw, band_iff s vt (rows _ w hw) ft lt, sub_add_cancel]
    · omega
  · have w := T.first_wins hr
    have c := (ch _ t ht (T.win w).1).mp ((T.drop_iff_all unit hr).mp d _ w)
    rcases lookS_val s CA CB ht rfl with ⟨_, _, _, _, next⟩ | h
    · have := next t _ ht le_rfl (rows _ _ (T.win w).1) c
      omega
    · exact h.2 t _ ht le_rfl (rows _ _ (T.win w).1) c

/-! ### The two arrays -/

theorem covers_runs {l : List (ℤ × ℤ × ℤ)} {D : ℤ → ℤ → Prop} (order : ∀ x ∈ l, -X ≤ x.2.1 ∧ x.2.1 < x.1 ∧ x.1 ≤ Y)
    (same : ∀ x ∈ l, ∀ y ∈ l, x.2.2 = y.2.2 → x = y) (hit : ∀ t e, IsV X Y t → (D e t ↔ ∃ x ∈ l, x.2.2 = e ∧ x.2.1 < t ∧ t ≤ x.1))
    (uniq : ∀ t e e', IsV X Y t → D e t → D e' t → e = e') : Covers X Y (runsS l).val D := by
  obtain ⟨mem, so⟩ := runsS_val l
  refine ⟨so, fun i hi => order _ ((mem _).mpr ⟨i, hi, rfl⟩), fun i hi j hj => same _ ((mem _).mpr ⟨i, hi, rfl⟩) _ ((mem _).mpr ⟨j, hj, rfl⟩),
    fun t e ht => (hit t e ht).trans ⟨?_, ?_⟩, uniq⟩
  · rintro ⟨x, hx, h⟩
    obtain ⟨i, hi, rfl⟩ := (mem x).mp hx
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨_, (mem _).mpr ⟨i, hi, rfl⟩, h⟩

variable {mv : List (ℤ × ℤ × ℤ)}

theorem both_covers (h₁ : StripStmt) (h₂ : UnitStmt) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (un : Under X Y P Q) (hh : InGrid X Y hi) (hz : z ∈ hi)
    (hm : ∀ e c c', (e, c, c') ∈ mv ↔ Moved X Y P Q hi z e c c') :
    Covers X Y (bothS mv).val.1 (First X Y (Uses P Q hi z)) ∧ Covers X Y (bothS mv).val.2 (Last X Y (Uses P Q hi z)) := by
  have s := shape hP hQ hh hz
  constructor
  · change Covers X Y (runsS ((mv.filter fun m => decide (m.2.2 < m.2.1)).map fun m => (m.2.1, m.2.2, m.1))).val _
    refine covers_runs ?_ ?_ (fun t e ht => (first_iff h₁ h₂ hP hQ un hh hz ht).trans ⟨?_, ?_⟩)
      fun t e e' ht a b => le_antisymm (first_anti s ht ht le_rfl b a) (first_anti s ht ht le_rfl a b)
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      rintro _ ⟨⟨e, c, c'⟩, ⟨h, lt⟩, rfl⟩
      obtain ⟨_, hc, hc', _⟩ := (hm _ _ _).mp h
      exact ⟨hc'.1, lt, hc.2.le⟩
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      rintro _ ⟨⟨e, c, c'⟩, ⟨h, _⟩, rfl⟩ _ ⟨⟨f, d, d'⟩, ⟨h', _⟩, rfl⟩ (rfl : e = f)
      obtain ⟨rfl, rfl⟩ := moved_unique h₂ hP hQ un hh ((hm _ _ _).mp h) ((hm _ _ _).mp h')
      rfl
    · rintro ⟨c, c', m, k⟩
      exact ⟨(c, c', e), List.mem_map.mpr ⟨(e, c, c'), List.mem_filter.mpr ⟨(hm _ _ _).mpr m, decide_eq_true (k.1.trans_le k.2)⟩, rfl⟩, rfl, k⟩
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      rintro ⟨_, ⟨⟨f, c, c'⟩, ⟨h, _⟩, rfl⟩, rfl, k⟩
      exact ⟨c, c', (hm _ _ _).mp h, k⟩
  · change Covers X Y (runsS ((mv.filter fun m => decide (m.2.1 < m.2.2)).map fun m => (m.2.2, m.2.1, m.1))).val _
    refine covers_runs ?_ ?_ (fun t e ht => (last_iff h₁ h₂ hP hQ un hh hz ht).trans ⟨?_, ?_⟩)
      fun t e e' ht a b => le_antisymm (last_anti s ht ht le_rfl b a) (last_anti s ht ht le_rfl a b)
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      rintro _ ⟨⟨e, c, c'⟩, ⟨h, lt⟩, rfl⟩
      obtain ⟨_, hc, hc', _⟩ := (hm _ _ _).mp h
      exact ⟨hc.1, lt, hc'.2.le⟩
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      rintro _ ⟨⟨e, c, c'⟩, ⟨h, _⟩, rfl⟩ _ ⟨⟨f, d, d'⟩, ⟨h', _⟩, rfl⟩ (rfl : e = f)
      obtain ⟨rfl, rfl⟩ := moved_unique h₂ hP hQ un hh ((hm _ _ _).mp h) ((hm _ _ _).mp h')
      rfl
    · rintro ⟨c, c', m, k⟩
      exact ⟨(c', c, e), List.mem_map.mpr ⟨(e, c, c'), List.mem_filter.mpr ⟨(hm _ _ _).mpr m, decide_eq_true (k.1.trans_le k.2)⟩, rfl⟩, rfl, k⟩
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      rintro ⟨_, ⟨⟨f, c, c'⟩, ⟨h, _⟩, rfl⟩, rfl, k⟩
      exact ⟨c, c', (hm _ _ _).mp h, k⟩

/-- The look-up of `editS` is right for every source. -/
theorem edit_leads (h₁ : StripStmt) (h₂ : UnitStmt) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (un : Under X Y P Q) (hh : InGrid X Y hi) (hz : z ∈ hi)
    (ne : -X ≤ Y) (hm : ∀ e c c', (e, c, c') ∈ mv ↔ Moved X Y P Q hi z e c c') :
    Leads (strip X Y P Q hi z p) X Y fun t => (lookS Y (bothS mv).val.1 (bothS mv).val.2 t).val := by
  obtain ⟨CA, CB⟩ := both_covers h₁ h₂ hP hQ un hh hz hm
  refine look_leads (shape hP hQ hh hz) CA CB (strip_regular hP hQ ne hh).unit (fun c w hw => live_rows c hw) fun w t ht hw => ?_
  rw [low_eq (live_rows t hw) ht, high_eq (live_rows t hw) ht, add_lt_add_iff_left]
  exact Iff.rfl

end K7

end DynLIS.CubeBlock
