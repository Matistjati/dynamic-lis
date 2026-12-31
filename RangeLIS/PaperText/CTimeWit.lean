import RangeLIS.PaperText.CTimeText

/-! # Time, 39: the contract `Scores` can be fulfilled

The final theorem has the hypothesis `Scores` ((F1) and (F2) as a black box). A contract that asks for something false would make the theorem empty. `idealScores` has all values that
the contract asks for: they are taken from the definitions, so this file is **only a test of the contract and says nothing about time**. (The programs with the times of the text are those of
`F1_steps` and `lem_layer_printed` in the part "score changes".) The bound `b1` for the lengths of the lists is generous here; the lists of the text have `O(S)` entries (`F1_steps`, `card_bands_short`). -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {M Y : ℕ} {P P' : Finset (ℕ × ℕ)} {c : ℕ × ℕ} {W : ℕ × ℕ}

theorem inWin_inWin : inWin (inWin P W) W = inWin P W := by unfold inWin; rw [filter_filter]; simp

/-- Only the points with keys in the window count. -/
theorem ch_inWin {u v : ℕ × ℕ} (hu : W.1 ≤ u.2) (hv : v.2 ≤ W.2) : ch (inWin P W) u v = ch P u v := by
  have : box (inWin P W) u v = box P u v := by
    ext d; simp only [mem_box, inWin, mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, lt_of_le_of_lt hu h2.1.2, h2.2.2.trans hv⟩, h2⟩
  unfold ch; rw [this]

/-- The new points. -/
noncomputable def flip (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : Finset (ℕ × ℕ) := if c ∈ s then s.erase c else insert c s

theorem flip_inWin (h : Toggle c P P') (h1 : W.1 < c.2) (h2 : c.2 ≤ W.2) : flip (inWin P W) c = inWin P' W := by
  unfold flip
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · have h3 : c ∉ inWin P W := fun h3 => h (mem_filter.1 h3).1
    rw [ite_eq_right h3]; unfold inWin; rw [filter_insert, ite_eq_left ⟨h1, h2⟩]
  · have h3 : c ∈ inWin (insert c P') W := mem_filter.2 ⟨mem_insert_self _ _, h1, h2⟩
    have h4 : c ∉ inWin P' W := fun h3 => h (mem_filter.1 h3).1
    have h5 : inWin (insert c P') W = insert c (inWin P' W) := by unfold inWin; rw [filter_insert, ite_eq_left ⟨h1, h2⟩]
    rw [ite_eq_left h3, h5, erase_insert h4]

/-- An interval of numbers has two ends. -/
theorem convex_Icc (E : Finset ℕ) (h : ∀ a ∈ E, ∀ b ∈ E, ∀ x, a ≤ x → x ≤ b → x ∈ E) : ∃ I : ℕ × ℕ, ∀ x, x ∈ E ↔ I.1 ≤ x ∧ x ≤ I.2 := by
  rcases E.eq_empty_or_nonempty with rfl | hn
  · exact ⟨(1, 0), fun x => ⟨fun h => absurd h (notMem_empty _), fun h => absurd (h.1.trans h.2) (by norm_num)⟩⟩
  · exact ⟨(E.min' hn, E.max' hn), fun x => ⟨fun hx => ⟨min'_le _ _ hx, le_max' _ _ hx⟩, fun hx => h _ (min'_mem E hn) _ (max'_mem E hn) x hx.1 hx.2⟩⟩

/-- `lem:one-point`: the starts `(0,x)` for which `ch((0,x),p)` changes are an interval. -/
theorem first_conv (hc : c ∉ P) (hP : IsPts M Y (insert c P)) {p : ℕ × ℕ} (hp : IsVtx M Y p) {a b x : ℕ} (hb' : b ≤ Y) (ha : ch (insert c P) (0, a) p ≠ ch P (0, a) p)
    (hb : ch (insert c P) (0, b) p ≠ ch P (0, b) p) (h1 : a ≤ x) (h2 : x ≤ b) : ch (insert c P) (0, x) p ≠ ch P (0, x) p := by
  intro e
  have hbc : SLt (0, b) c ∧ c ≤ p := by by_contra h4; exact hb (ch_insert_of_not h4)
  have b2 := hbc.1.2; dsimp only at b2
  have vx : ∀ y, y ≤ b → IsVtx M Y (0, y) := fun y hy => ⟨Nat.zero_le _, by dsimp only; omega⟩
  rcases gain_dir hc hP (vx x h2) hp ⟨hbc.1.1, by dsimp only; omega⟩ hbc.2 e with d | d
  · exact ha (d (0, a) p (vx a (h1.trans h2)) hp le_rfl h1 le_rfl le_rfl)
  · exact hb (d (0, b) p (vx b le_rfl) hp le_rfl h2 le_rfl le_rfl)

/-- The columns `z` for which `ch(p,(M,z))` changes are an interval. -/
theorem second_conv (hc : c ∉ P) (hP : IsPts M Y (insert c P)) {p : ℕ × ℕ} (hp : IsVtx M Y p) {a b x : ℕ} (hb' : b ≤ Y) (ha : ch (insert c P) p (M, a) ≠ ch P p (M, a))
    (hb : ch (insert c P) p (M, b) ≠ ch P p (M, b)) (h1 : a ≤ x) (h2 : x ≤ b) : ch (insert c P) p (M, x) ≠ ch P p (M, x) := by
  intro e
  have hac : SLt p c ∧ c ≤ (M, a) := by by_contra h4; exact ha (ch_insert_of_not h4)
  have a2 := hac.2.2; dsimp only at a2
  have vx : ∀ y, y ≤ b → IsVtx M Y (M, y) := fun y hy => ⟨le_rfl, by dsimp only; omega⟩
  rcases gain_dir hc hP hp (vx x h2) hac.1 ⟨hac.2.1, by dsimp only; omega⟩ e with d | d
  · exact ha (d p (M, a) hp (vx a (h1.trans h2)) le_rfl le_rfl le_rfl h1)
  · exact hb (d p (M, b) hp (vx b le_rfl) le_rfl le_rfl le_rfl h2)

theorem Toggle.first (h : Toggle c P P') (hP : IsPts M Y P) (hP' : IsPts M Y P') {p : ℕ × ℕ} (hp : IsVtx M Y p) (α : ℕ) :
    ∃ I : ℕ × ℕ, ∀ x, α ≤ x → x < p.2 → (ch P' (0, x) p ≠ ch P (0, x) p ↔ I.1 ≤ x ∧ x ≤ I.2) := by
  classical
  obtain ⟨I, hI⟩ := convex_Icc ((Ico α p.2).filter fun x => ch P' (0, x) p ≠ ch P (0, x) p) (fun a ha b hb x h1 h2 => by
    obtain ⟨a1, a2⟩ := mem_filter.1 ha; obtain ⟨b1, b2⟩ := mem_filter.1 hb
    have b3 := (mem_Ico.1 b1).2
    refine mem_filter.2 ⟨mem_Ico.2 ⟨(mem_Ico.1 a1).1.trans h1, by omega⟩, ?_⟩
    have hY := hp.2
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact first_conv h hP' hp (by omega) a2 b2 h1 h2
    · exact (first_conv h hP hp (by omega) a2.symm b2.symm h1 h2).symm)
  exact ⟨I, fun x h1 h2 => ⟨fun h3 => (hI x).1 (mem_filter.2 ⟨mem_Ico.2 ⟨h1, h2⟩, h3⟩), fun h3 => (mem_filter.1 ((hI x).2 h3)).2⟩⟩

theorem Toggle.second (h : Toggle c P P') (hP : IsPts M Y P) (hP' : IsPts M Y P') {p : ℕ × ℕ} (hp : IsVtx M Y p) {β : ℕ} (hβ : β ≤ Y) :
    ∃ I : ℕ × ℕ, ∀ z, p.2 ≤ z → z ≤ β → (ch P' p (M, z) ≠ ch P p (M, z) ↔ I.1 ≤ z ∧ z ≤ I.2) := by
  classical
  obtain ⟨I, hI⟩ := convex_Icc ((Icc p.2 β).filter fun z => ch P' p (M, z) ≠ ch P p (M, z)) (fun a ha b hb x h1 h2 => by
    obtain ⟨a1, a2⟩ := mem_filter.1 ha; obtain ⟨b1, b2⟩ := mem_filter.1 hb
    have b3 := (mem_Icc.1 b1).2
    refine mem_filter.2 ⟨mem_Icc.2 ⟨(mem_Icc.1 a1).1.trans h1, by omega⟩, ?_⟩
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact second_conv h hP' hp (by omega) a2 b2 h1 h2
    · exact (second_conv h hP hp (by omega) a2.symm b2.symm h1 h2).symm)
  exact ⟨I, fun x h1 h2 => ⟨fun h3 => (hI x).1 (mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, h3⟩), fun h3 => (mem_filter.1 ((hI x).2 h3)).2⟩⟩

/-- All pairs of columns of the window, each with the least start that gains in the first one. -/
noncomputable def allBands (M : ℕ) (s s' : Finset (ℕ × ℕ)) (W : ℕ × ℕ) (k : ℕ) : List (ℕ × ℕ × ℕ) :=
  (((range (W.2+1) ×ˢ range (W.2+1)).filter fun e => e.1 ≤ e.2).toList).map fun e => (e.1, e.2, sInf (gain M (s ∪ s') (s ∩ s') W.1 k e.1 : Set ℕ))

theorem allBands_ok (k : ℕ) : F1b M (P ∪ P') (P ∩ P') W k (allBands M (inWin P W) (inWin P' W) W k) := by
  constructor
  · intro s0 s1 h
    have h1 := h.le; have h2 := h.hi; have h3 := h.lo
    refine List.mem_map.2 ⟨(s0, s1), mem_toList.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (by dsimp only; omega), mem_range.2 (by dsimp only; omega)⟩, h1⟩), ?_⟩
    have e1 : inWin P W ∪ inWin P' W = inWin (P ∪ P') W := by unfold inWin; rw [filter_union]
    have e2 : inWin P W ∩ inWin P' W = inWin (P ∩ P') W := by unfold inWin; rw [filter_inter_distrib]
    have : gain M (inWin P W ∪ inWin P' W) (inWin P W ∩ inWin P' W) W.1 k s0 = gain M (P ∪ P') (P ∩ P') W.1 k s0 := by
      ext x; rw [mem_gain, mem_gain, e1, e2]
      refine and_congr_right fun hx => ?_
      unfold T; rw [ch_inWin (u := (0, x)) (v := (M, s0)) hx (h1.trans h2), ch_inWin (u := (0, x)) (v := (M, s0)) hx (h1.trans h2)]
    dsimp only; rw [this]
  · intro b hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_toList.1 he)
    exact ⟨h2, Nat.le_of_lt_succ (mem_range.1 (mem_product.1 h1).2)⟩

theorem allBands_len {s s' : Finset (ℕ × ℕ)} {k : ℕ} (h : W.2 ≤ Y) : (allBands M s s' W k).length ≤ (Y+1)^2 := by
  unfold allBands; rw [List.length_map, length_toList]
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_range, pow_two]; exact Nat.mul_le_mul (by omega) (by omega)

theorem range_get {α : Type} [Inhabited α] {f : ℕ → α} {n i : ℕ} (h : i < n) : ((List.range n).map f)[i]! = f i := by
  rw [getElem!_pos _ i (by simpa using h), List.getElem_map, List.getElem_range]

theorem range_getA {α : Type} [Inhabited α] {f : ℕ → α} {n i : ℕ} (h : i < n) : ((List.range n).map f).toArray[i]! = f i := by
  rw [getElem!_pos _ i (by simpa using h), List.getElem_toArray, List.getElem_map, List.getElem_range]

/-- `s` holds the points with keys in `W`, and the pivots `R`. -/
def IdealIs (M : ℕ) (P : Finset (ℕ × ℕ)) (W : ℕ × ℕ) (R : Array (ℕ × ℕ)) (s : Finset (ℕ × ℕ) × (ℕ × ℕ) × Array (ℕ × ℕ)) : Prop :=
  s = (inWin P W, W, R) ∧ ∀ i < R.size, W.1 ≤ R[i]!.2 ∧ R[i]!.2 ≤ W.2 ∧ R[i]!.1 ≤ M

open Classical in
/-- **All values of the contract exist**, from the definitions and without steps. -/
noncomputable def idealScores (S M Y τ : ℕ) : Scores S M Y τ ((Y+1)^2) (fun _ _ => 0) where
  σ1 := Finset (ℕ × ℕ) × (ℕ × ℕ)
  σ2 := Finset (ℕ × ℕ) × (ℕ × ℕ) × Array (ℕ × ℕ)
  rt s x z := pure (T M s.1 x z)
  ra s j x := pure (ch s.1 (0, x) s.2.2[j]!)
  rb s i z := pure (ch s.1 s.2.2[i]! (M, z))
  tg1 s c := pure ((flip s.1 c, s.2), List.range (s.2.2 + 1), allBands M s.1 (flip s.1 c) s.2 c.2)
  tg2 s c := pure ((flip s.1 c, s.2),
    (List.range s.2.2.size).map fun i => Classical.epsilon fun I : ℕ × ℕ => ∀ x, s.2.1.1 ≤ x → x < s.2.2[i]!.2 →
      (ch (flip s.1 c) (0, x) s.2.2[i]! ≠ ch s.1 (0, x) s.2.2[i]! ↔ I.1 ≤ x ∧ x ≤ I.2),
    ((List.range s.2.2.size).map fun i => Classical.epsilon fun I : ℕ × ℕ => ∀ z, s.2.2[i]!.2 ≤ z → z ≤ s.2.1.2 →
      (ch (flip s.1 c) s.2.2[i]! (M, z) ≠ ch s.1 s.2.2[i]! (M, z) ↔ I.1 ≤ z ∧ z ≤ I.2)).toArray)
  is1 P W s := s = (inWin P W, W)
  is2 P W _ R _ s := IdealIs M P W R s
  rt_ok := by rintro P W s rfl x z h1 h2 h3; exact ⟨ch_inWin (u := (0, x)) (v := (M, z)) h1 h3, Nat.zero_le _⟩
  ra_ok := by rintro P W D R a s ⟨rfl, h⟩ j hj x h1 h2; exact ⟨ch_inWin (u := (0, x)) h1 (h j hj).2.1, Nat.zero_le _⟩
  rb_ok := by rintro P W D R a s ⟨rfl, h⟩ i hi z h1 h2; exact ⟨ch_inWin (v := (M, z)) (h i hi).1 h2, Nat.zero_le _⟩
  keep1 := by rintro P P' W s rfl e; rw [e]
  keep2 := by rintro P P' W D R a s ⟨rfl, h⟩ e; exact ⟨by rw [e], h⟩
  tg1_ok := by
    rintro P P' W s c rfl hP hP' ht h1 h2 h3 - -
    simp only [val_pure, cost_pure]
    rw [flip_inWin ht h1 h2]
    refine ⟨rfl, fun x z _ hx hz _ => List.mem_range.2 (by omega), allBands_ok _, ?_, allBands_len h3, Nat.zero_le _⟩
    rw [List.length_range]; exact (Nat.succ_le_succ h3).trans (Nat.le_self_pow (by norm_num) _)
  tg2_ok := by
    rintro P P' W D R a s c ⟨rfl, h⟩ - hP hP' ht h1 h2 h3
    simp only [val_pure, cost_pure]
    rw [flip_inWin ht h1 h2]
    have v : ∀ i < R.size, IsVtx M Y R[i]! := fun i hi => ⟨(h i hi).2.2, (h i hi).2.1.trans h3⟩
    refine ⟨⟨rfl, h⟩, ⟨by simp, fun i hi x hx hx' => ?_⟩, ⟨by simp, fun i hi z hz hz' => ?_⟩, le_rfl⟩
    · have := Classical.epsilon_spec (p := fun I : ℕ × ℕ => ∀ x, W.1 ≤ x → x < R[i]!.2 → (ch (inWin P' W) (0, x) R[i]! ≠ ch (inWin P W) (0, x) R[i]! ↔ I.1 ≤ x ∧ x ≤ I.2)) (by
        obtain ⟨I, hI⟩ := Toggle.first ht hP hP' (v i hi) W.1
        exact ⟨I, fun x a1 a2 => by rw [ch_inWin (u := (0, x)) a1 (h i hi).2.1, ch_inWin (u := (0, x)) a1 (h i hi).2.1]; exact hI x a1 a2⟩) x hx hx'
      rw [ch_inWin (u := (0, x)) hx (h i hi).2.1, ch_inWin (u := (0, x)) hx (h i hi).2.1] at this
      rw [range_get hi]; exact this
    · have := Classical.epsilon_spec (p := fun I : ℕ × ℕ => ∀ z, R[i]!.2 ≤ z → z ≤ W.2 → (ch (inWin P' W) R[i]! (M, z) ≠ ch (inWin P W) R[i]! (M, z) ↔ I.1 ≤ z ∧ z ≤ I.2)) (by
        obtain ⟨I, hI⟩ := Toggle.second ht hP hP' (v i hi) h3
        exact ⟨I, fun z a1 a2 => by rw [ch_inWin (v := (M, z)) (h i hi).1 a2, ch_inWin (v := (M, z)) (h i hi).1 a2]; exact hI z a1 a2⟩) z hz hz'
      rw [ch_inWin (v := (M, z)) (h i hi).1 hz', ch_inWin (v := (M, z)) (h i hi).1 hz'] at this
      rw [range_getA hi]; exact this

end RangeLIS.PaperText.Cube
