import RangeLIS.Curve.RCount

/-!
# Lists of pieces: joining, cutting, coalescing

**Paper:** `lem:signed`, `lem:history`, `lem:new-maxima`.

`Splits g hi lo P` (`BelowHalf/StoreContracts.lean`): the pieces of `P` are adjacent and not empty, begin at `lo`, end at `hi`, and carry the values of `g`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Store (Splits)

variable {g f : ℤ → ℤ} {l m h q : ℤ} {P P' : List Piece}

theorem splits_one {v : ℤ} (hl : l ≤ h) (hv : ∀ i, l ≤ i → i ≤ h → g i = v) : Splits g h l [(l, h, v)] :=
  ⟨⟨rfl, hl, le_rfl⟩, hv, by simp only [Splits]; omega⟩

theorem splits_congr : ∀ {P : List Piece} {l : ℤ}, (∀ i, l ≤ i → i ≤ h → f i = g i) → Splits g h l P → Splits f h l P
  | [], _, _, H => H
  | r :: P, l, e, ⟨h1, h2, h3⟩ =>
    ⟨h1, fun i a b => (e i a (b.trans h1.2.2)).trans (h2 i a b), splits_congr (fun i a b => e i (by omega) b) h3⟩

theorem splits_append (hm : m ≤ h) : ∀ {P : List Piece} {l : ℤ}, l ≤ m + 1 → Splits g m l P → Splits g h (m + 1) P' → Splits g h l (P ++ P')
  | [], l, hl, H, H' => by
    have : l = m + 1 := by simp only [Splits] at H; omega
    subst this; exact H'
  | r :: P, l, _, ⟨h1, h2, h3⟩, H' => ⟨⟨h1.1, h1.2.1, h1.2.2.trans hm⟩, h2, splits_append hm (by omega) h3 H'⟩

/-- The value at the first place. -/
theorem splits_head (hl : l ≤ h) (H : Splits g h l P) : headV P = g l := by
  match P, H with
  | [], H => simp only [Splits] at H; omega
  | r :: P, ⟨h1, h2, _⟩ => exact (h2 l le_rfl h1.2.1).symm

/-- A store of pieces has the value of the function. -/
theorem splits_mem : ∀ {P : List Piece} {l : ℤ}, Splits g h l P → ∀ r ∈ P, (l ≤ r.1 ∧ r.1 ≤ r.2.1 ∧ r.2.1 ≤ h) ∧ ∀ i, r.1 ≤ i → i ≤ r.2.1 → g i = r.2.2
  | [], _, _, r, hr => by simp at hr
  | s :: P, l, ⟨h1, h2, h3⟩, r, hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨⟨h1.1.ge, h1.1.le.trans h1.2.1, h1.2.2⟩, fun i a b => h2 i (h1.1 ▸ a) b⟩
    · have := splits_mem h3 r hr
      exact ⟨⟨by omega, this.1.2⟩, this.2⟩

/-- The number of pieces is at least the number of runs, and pieces do not overlap: every place is in one. -/
theorem splits_cover : ∀ {P : List Piece} {l : ℤ}, Splits g h l P → ∀ i, l ≤ i → i ≤ h → ∃ r ∈ P, r.1 ≤ i ∧ i ≤ r.2.1
  | [], l, H, i, h1, h2 => by simp only [Splits] at H; omega
  | s :: P, l, ⟨h1, _, h3⟩, i, a, b => by
    rcases le_or_gt i s.2.1 with c | c
    · exact ⟨s, List.mem_cons_self, h1.1.le.trans a, c⟩
    · obtain ⟨r, hr, h4⟩ := splits_cover h3 i (by omega) b
      exact ⟨r, List.mem_cons_of_mem _ hr, h4⟩

/-! ### Cutting -/

def cutLow (q : ℤ) (P : List Piece) : List Piece := (P.filter fun p => decide (p.1 ≤ q)).map fun p => (p.1, min p.2.1 q, p.2.2)

def cutHigh (q : ℤ) (P : List Piece) : List Piece := (P.filter fun p => decide (q ≤ p.2.1)).map fun p => (max p.1 q, p.2.1, p.2.2)

theorem cutLowT_spec (q : ℤ) (P : List Piece) : (cutLowT q P).val = cutLow q P ∧ (cutLowT q P).cost ≤ 2 * P.length + 2 := by
  have := List.length_filter_le (fun p : Piece => decide (p.1 ≤ q)) P
  exact ⟨rfl, by simp only [cutLowT, cost_bind, cost_filterL, val_filterL, cost_mapL]; omega⟩

theorem cutHighT_spec (q : ℤ) (P : List Piece) : (cutHighT q P).val = cutHigh q P ∧ (cutHighT q P).cost ≤ 2 * P.length + 2 := by
  have := List.length_filter_le (fun p : Piece => decide (q ≤ p.2.1)) P
  exact ⟨rfl, by simp only [cutHighT, cost_bind, cost_filterL, val_filterL, cost_mapL]; omega⟩

theorem cutLow_length (q : ℤ) (P : List Piece) : (cutLow q P).length ≤ P.length := by
  rw [cutLow, List.length_map]; exact List.length_filter_le _ _

theorem cutHigh_length (q : ℤ) (P : List Piece) : (cutHigh q P).length ≤ P.length := by
  rw [cutHigh, List.length_map]; exact List.length_filter_le _ _

theorem cutLow_none : ∀ {P : List Piece} {l : ℤ}, q < l → Splits g h l P → cutLow q P = []
  | [], _, _, _ => rfl
  | r :: P, l, hq, ⟨h1, _, h3⟩ => by
    have := cutLow_none (by omega) h3
    simp only [cutLow, List.map_eq_nil_iff] at this ⊢
    rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega), this]

theorem cutLow_splits (hq : q ≤ h) : ∀ {P : List Piece} {l : ℤ}, Splits g h l P → Splits g q l (cutLow q P)
  | [], l, H => by simp only [Splits, cutLow, List.filter_nil, List.map_nil] at H ⊢; omega
  | r :: P, l, ⟨h1, h2, h3⟩ => by
    rcases lt_or_ge q l with c | c
    · rw [cutLow_none (g := g) (h := h) (P := r :: P) c ⟨h1, h2, h3⟩]; exact c
    · have e : cutLow q (r :: P) = (r.1, min r.2.1 q, r.2.2) :: cutLow q P := by
        rw [cutLow, List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega)]; rfl
      rw [e]
      refine ⟨⟨h1.1, le_min h1.2.1 c, min_le_right _ _⟩, fun i a b => h2 i a (b.trans (min_le_left _ _)), ?_⟩
      rcases le_or_gt r.2.1 q with c' | c'
      · simp only [min_eq_left c']; exact cutLow_splits hq h3
      · simp only [min_eq_right c'.le, cutLow_none (by omega : q < r.2.1 + 1) h3, Splits]; omega

theorem cutHigh_splits : ∀ {P : List Piece} {l : ℤ}, Splits g h l P → Splits g h (max l q) (cutHigh q P)
  | [], l, H => by simp only [Splits, cutHigh, List.filter_nil, List.map_nil] at H ⊢; exact lt_max_of_lt_left H
  | r :: P, l, ⟨h1, h2, h3⟩ => by
    have ih := cutHigh_splits h3
    rcases lt_or_ge r.2.1 q with c | c
    · have e : cutHigh q (r :: P) = cutHigh q P := by rw [cutHigh, List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega)]; rfl
      rw [e, max_eq_right (by omega)]
      rwa [max_eq_right (by omega)] at ih
    · have e : cutHigh q (r :: P) = (max r.1 q, r.2.1, r.2.2) :: cutHigh q P := by
        rw [cutHigh, List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega)]; rfl
      rw [max_eq_left (by omega)] at ih
      rw [e]
      exact ⟨⟨by rw [h1.1], max_le h1.2.1 c, h1.2.2⟩, fun i a b => h2 i ((le_max_left _ _).trans a) b, ih⟩

/-! ### Coalescing -/

theorem mergeT_spec : ∀ (n : ℕ) {P : List Piece} {l : ℤ}, P.length = n → Splits g h l P →
    (Splits g h l (mergeT P).val ∧ (mergeT P).val.IsChain fun a b => a.2.2 ≠ b.2.2) ∧ (mergeT P).cost ≤ P.length + 1 ∧
      ∀ p ∈ P.head?, ∃ r ∈ (mergeT P).val.head?, r.2.2 = p.2.2
  | 0, P, l, hn, H => by
    obtain rfl := List.length_eq_zero_iff.1 hn
    rw [mergeT]; exact ⟨⟨H, List.IsChain.nil⟩, by simp, by simp⟩
  | 1, P, l, hn, H => by
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hn
    rw [mergeT]; exact ⟨⟨H, List.IsChain.singleton _⟩, by simp, by simp⟩
  | n + 2, P, l, hn, H => by
    match P, hn, H with
    | p :: q :: P, hn, ⟨h1, h2, h3, h4, h5⟩ =>
    rw [mergeT]
    by_cases c : p.2.2 = q.2.2
    · have H' : Splits g h l ((p.1, q.2.1, p.2.2) :: P) := by
        refine ⟨⟨h1.1, by show l ≤ q.2.1; omega, h3.2.2⟩, fun i a b => ?_, h5⟩
        rcases le_or_gt i p.2.1 with d | d
        · exact h2 i a d
        · exact (h4 i (by omega) b).trans c.symm
      obtain ⟨a, b, e⟩ := mergeT_spec (n + 1) (by simpa using hn) H'
      simp only [val_bind, cost_bind, cost_tick, ite_eq_left c, List.length_cons] at b ⊢
      exact ⟨a, by omega, by simpa using e⟩
    · obtain ⟨a, b, e⟩ := mergeT_spec (n + 1) (P := q :: P) (by simpa using hn) ⟨h3, h4, h5⟩
      simp only [val_bind, cost_bind, cost_tick, ite_eq_right c, val_pure, cost_pure, List.length_cons] at b ⊢
      refine ⟨⟨⟨h1, h2, a.1⟩, ?_⟩, by omega, by simp⟩
      obtain ⟨r, hr, hv⟩ := e q (by simp)
      refine List.IsChain.cons a.2 fun y hy => ?_
      rw [Option.mem_def] at hr hy
      rw [hr] at hy
      obtain rfl := Option.some.inj hy
      rw [hv]; exact c

/-- **At most one run more than the variation.** -/
theorem runs_length : ∀ {P : List Piece} {l : ℤ}, l ≤ h → Runs g l h P → P.length ≤ vary g l h + 1
  | [], _, _, _ => by simp
  | [_], _, _, _ => by simp
  | p :: q :: P, l, hl, ⟨⟨h1, h2, h3, h4, h5⟩, hc⟩ => by
    rw [List.isChain_cons_cons] at hc
    have ih := runs_length (P := q :: P) (l := p.2.1 + 1) (by omega) ⟨⟨h3, h4, h5⟩, hc.2⟩
    have a1 := vary_add (g := g) (l := l) (m := p.2.1) (h := h) h1.2.1 h1.2.2
    have a2 := vary_add (g := g) (l := p.2.1) (m := p.2.1 + 1) (h := h) (by omega) (by omega)
    have a3 := jump_le_vary (g := g) (l := p.2.1) (h := p.2.1 + 1) (by omega)
    rw [h2 p.2.1 h1.2.1 le_rfl, h4 (p.2.1 + 1) le_rfl h3.2.1] at a3
    have := hc.1
    simp only [List.length_cons] at ih ⊢
    omega

end RangeLIS.Curve
