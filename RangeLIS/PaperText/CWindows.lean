import RangeLIS.PaperText.CTransfer

/-! # §"Windows, layers and sampling": the cuts `β_j` and `lem:windows` -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

variable {S M Y D : ℕ} {P0 : Finset (ℕ × ℕ)}

theorem IsScale.pos (hS : 1 ≤ S) (h : IsScale S M D) : 1 ≤ D ∧ S ≤ D ∧ D ≤ M := by
  obtain ⟨i, h1, h2⟩ := h
  have : S * 1 ≤ S * 2 ^ i := Nat.mul_le_mul_left _ Nat.one_le_two_pow
  omega

theorem cut_spec (j : ℕ) (hj : cut M Y P0 D j ≤ Y) : cut M Y P0 D j ≤ cut M Y P0 D (j+1) ∧ cut M Y P0 D (j+1) ≤ Y ∧
    T M P0 (cut M Y P0 D j) (cut M Y P0 D (j+1)) ≤ 400 * D := by
  have h := Nat.findGreatest_spec (P := fun b => cut M Y P0 D j ≤ b ∧ T M P0 (cut M Y P0 D j) b ≤ 400 * D) hj
    ⟨le_rfl, by rw [T_self]; positivity⟩
  exact ⟨h.1, Nat.findGreatest_le _, h.2⟩

theorem cut_le (j : ℕ) : cut M Y P0 D j ≤ Y := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => exact (cut_spec j ih).2.1

theorem cut_le_succ (j : ℕ) : cut M Y P0 D j ≤ cut M Y P0 D (j+1) := (cut_spec j (cut_le j)).1

theorem cut_mono {i j : ℕ} (h : i ≤ j) : cut M Y P0 D i ≤ cut M Y P0 D j := monotone_nat_of_le_succ cut_le_succ h

/-- `β_{j+1}` is the largest: one more would be too long. -/
theorem cut_max (j b : ℕ) (h1 : cut M Y P0 D (j+1) < b) (h2 : b ≤ Y) : 400 * (D : ℤ) < T M P0 (cut M Y P0 D j) b := by
  have h := Nat.findGreatest_is_greatest (P := fun b => cut M Y P0 D j ≤ b ∧ T M P0 (cut M Y P0 D j) b ≤ 400 * D) h1 h2
  by_contra h'
  exact h ⟨(cut_le_succ j).trans h1.le, not_lt.1 h'⟩

theorem cut_lt_succ (hP : IsPts M Y P0) (hD : 1 ≤ D) (j : ℕ) (h : cut M Y P0 D j < Y) : cut M Y P0 D j < cut M Y P0 D (j+1) := by
  by_contra h'
  have h1 := cut_max (M := M) (Y := Y) (P0 := P0) (D := D) j (cut M Y P0 D j + 1) (by omega) h
  have h2 := (T_end hP (le_refl (cut M Y P0 D j))).2
  rw [T_self] at h2; omega

/-- "As `T₀` grows in steps of `1`, we have `T₀(β_j,β_{j+1}) = 400 D` for all `j < g-1`": for all pieces that do not end at `Y`. -/
theorem cut_full (hP : IsPts M Y P0) (j : ℕ) (h : cut M Y P0 D (j+1) < Y) :
    T M P0 (cut M Y P0 D j) (cut M Y P0 D (j+1)) = 400 * D := by
  have h1 := cut_max (M := M) (Y := Y) (P0 := P0) (D := D) j (cut M Y P0 D (j+1) + 1) (by omega) h
  have h2 := (T_end hP (cut_le_succ (M := M) (Y := Y) (P0 := P0) (D := D) j)).2
  have h3 := (cut_spec j (cut_le (M := M) (Y := Y) (P0 := P0) (D := D) j)).2.2
  omega

/-- "… and `β_j + 1` is the key of a point of `P₀` for `0 < j < g`." -/
theorem cut_key (j : ℕ) (h : cut M Y P0 D (j+1) < Y) : ∃ c ∈ P0, c.2 = cut M Y P0 D (j+1) + 1 := by
  by_contra h'
  push Not at h'
  have h1 := cut_max (M := M) (Y := Y) (P0 := P0) (D := D) j (cut M Y P0 D (j+1) + 1) (by omega) h
  have h3 := (cut_spec j (cut_le (M := M) (Y := Y) (P0 := P0) (D := D) j)).2.2
  have h4 := cut_le_succ (M := M) (Y := Y) (P0 := P0) (D := D) j
  have h5 : T M P0 (cut M Y P0 D j) (cut M Y P0 D (j+1) + 1) ≤ T M P0 (cut M Y P0 D j) (cut M Y P0 D (j+1)) := by
    rw [T_eq_len h4, T_eq_len (z := cut M Y P0 D (j+1) + 1) (by omega)]
    exact_mod_cast len_mono fun c hc => by
      have := mem_box.1 hc; have h6 := h' c this.1; have h7 := this.2.2.2; dsimp at h7
      exact mem_box.2 ⟨this.1, this.2.1, this.2.2.1, by dsimp; omega⟩
  omega

theorem le_cut (hP : IsPts M Y P0) (hD : 1 ≤ D) (j : ℕ) : min j Y ≤ cut M Y P0 D j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := cut_le (M := M) (Y := Y) (P0 := P0) (D := D) j
    by_cases h : cut M Y P0 D j < Y
    · have := cut_lt_succ hP hD j h; omega
    · have := cut_le_succ (M := M) (Y := Y) (P0 := P0) (D := D) j; omega

/-- The number `g` of the pieces: `β_g = Y`, and `β_j < Y` before. -/
theorem pieces_spec (hP : IsPts M Y P0) (hD : 1 ≤ D) :
    cut M Y P0 D (pieces M Y P0 D) = Y ∧ ∀ j < pieces M Y P0 D, cut M Y P0 D j < Y := by
  have h : ({j | cut M Y P0 D j = Y} : Set ℕ).Nonempty :=
    ⟨Y, le_antisymm (cut_le _) (by have := le_cut (M := M) (Y := Y) hP hD Y; simpa using this)⟩
  exact ⟨Nat.sInf_mem h, fun j hj => lt_of_le_of_ne (cut_le j) fun e => Nat.notMem_of_lt_sInf hj e⟩

theorem pieces_pos (hP : IsPts M Y P0) (hD : 1 ≤ D) (hY : 1 ≤ Y) : 1 ≤ pieces M Y P0 D := by
  by_contra h
  have h1 := (pieces_spec hP hD).1
  rw [show pieces M Y P0 D = 0 by omega] at h1
  have : cut M Y P0 D 0 = 0 := rfl
  omega

theorem cut_strict (hP : IsPts M Y P0) (hD : 1 ≤ D) {i j : ℕ} (h : i < j) (hj : j ≤ pieces M Y P0 D) :
    cut M Y P0 D i < cut M Y P0 D j :=
  (cut_lt_succ hP hD i ((pieces_spec hP hD).2 i (by omega))).trans_le (cut_mono h)

theorem mem_windows {W : ℕ × ℕ} : W ∈ windows M Y P0 D ↔ (pieces M Y P0 D = 1 ∧ W = (0, Y)) ∨
    (pieces M Y P0 D ≠ 1 ∧ ∃ j, 0 < j ∧ j < pieces M Y P0 D ∧ W = (cut M Y P0 D (j-1), cut M Y P0 D (j+1))) := by
  unfold windows; split_ifs with h
  · simp [h]
  · simp [h, and_assoc, eq_comm]

/-- A window is not empty and ends at most at `Y`; it ends at `Y` or `β + 1` is the key of a point of `P₀`. -/
theorem windows_basic (hP : IsPts M Y P0) (hD : 1 ≤ D) (hY : 1 ≤ Y) {W : ℕ × ℕ} (hW : W ∈ windows M Y P0 D) :
    W.1 < W.2 ∧ W.2 ≤ Y ∧ (W.2 = Y ∨ ∃ c ∈ P0, c.2 = W.2 + 1) := by
  rcases mem_windows.1 hW with ⟨-, rfl⟩ | ⟨-, j, h1, h2, rfl⟩
  · exact ⟨hY, le_rfl, Or.inl rfl⟩
  · refine ⟨cut_strict hP hD (by omega) h2, cut_le _, ?_⟩
    by_cases h : cut M Y P0 D (j+1) < Y
    · exact Or.inr (cut_key j h)
    · exact Or.inl (le_antisymm (cut_le _) (not_lt.1 h))

theorem card_pts (hP : IsPts M Y P0) : #P0 ≤ M := by
  have := card_le_card_of_injOn (s := P0) (t := Icc 1 M) Prod.fst (fun c hc => by simpa using hP.pos c hc)
    fun a ha b hb h => hP.inj_pos a ha b hb h
  simpa using this

theorem T_le_card {x z : ℕ} (h : x ≤ z) : T M P0 x z ≤ #(P0.filter fun c => x < c.2 ∧ c.2 ≤ z) := by
  rw [T_eq_len h]
  exact_mod_cast (len_le_card _).trans (card_le_card fun c hc => by
    have := mem_box.1 hc; exact mem_filter.2 ⟨this.1, this.2.1.2, this.2.2.2⟩)

/-- "The pieces are disjoint. So the sum of all `T₀(β_j,β_{j+1})` is at most `|P₀| ≤ M`, and `400 D (g-1) ≤ M`." -/
theorem pieces_le (hP : IsPts M Y P0) (hD : 1 ≤ D) : 400 * D * (pieces M Y P0 D - 1) ≤ M := by
  classical
  have h : ∀ j ≤ pieces M Y P0 D - 1, 400 * D * j ≤ #(P0.filter fun c => c.2 ≤ cut M Y P0 D j) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := cut_full hP j ((pieces_spec hP hD).2 (j+1) (by omega))
      have h3 := T_le_card (M := M) (P0 := P0) (cut_le_succ (M := M) (Y := Y) (P0 := P0) (D := D) j)
      rw [h2] at h3
      have h4 : #(P0.filter fun c => c.2 ≤ cut M Y P0 D j) + #(P0.filter fun c => cut M Y P0 D j < c.2 ∧ c.2 ≤ cut M Y P0 D (j+1)) ≤
          #(P0.filter fun c => c.2 ≤ cut M Y P0 D (j+1)) := by
        rw [← card_union_of_disjoint (disjoint_left.2 fun c hc hc' => by simp only [mem_filter] at hc hc'; omega)]
        refine card_le_card fun c hc => ?_
        have h5 := cut_le_succ (M := M) (Y := Y) (P0 := P0) (D := D) j
        simp only [mem_union, mem_filter] at hc ⊢
        rcases hc with hc | hc
        · exact ⟨hc.1, by omega⟩
        · exact ⟨hc.1, hc.2.2⟩
      have h6 : 400 * D ≤ #(P0.filter fun c => cut M Y P0 D j < c.2 ∧ c.2 ≤ cut M Y P0 D (j+1)) := by exact_mod_cast h3
      calc 400 * D * (j+1) = 400 * D * j + 400 * D := by ring
        _ ≤ _ := by omega
  exact (h _ le_rfl).trans ((card_le_card (filter_subset _ _)).trans (card_pts hP))

theorem card_le_of_close {J : Finset ℕ} {k : ℕ} (h : ∀ i ∈ J, ∀ j ∈ J, j ≤ i + k) : #J ≤ k + 1 := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · simp
  · have : J ⊆ Icc (J.min' hne) (J.min' hne + k) := fun j hj => mem_Icc.2 ⟨J.min'_le j hj, h _ (J.min'_mem hne) j hj⟩
    have h2 := card_le_card this
    rw [Nat.card_Icc] at h2; omega

/-- For a property of windows, the number of windows with it is at most the number of the indices with it, or `1`. -/
theorem card_windows_filter (p : ℕ × ℕ → Prop) [DecidablePred p] (k : ℕ)
    (h : ∀ i j, 0 < i → 0 < j → i < pieces M Y P0 D → j < pieces M Y P0 D → p (cut M Y P0 D (i-1), cut M Y P0 D (i+1)) →
      p (cut M Y P0 D (j-1), cut M Y P0 D (j+1)) → j ≤ i + k) : #((windows M Y P0 D).filter p) ≤ k + 1 := by
  classical
  unfold windows; split_ifs with h1
  · exact (card_le_card (filter_subset _ _)).trans (by simp)
  · rw [filter_image]
    refine card_image_le.trans (card_le_of_close fun i hi j hj => ?_)
    simp only [mem_filter, mem_Ioo] at hi hj
    exact h i j hi.1.1 hj.1.1 hi.1.2 hj.1.2 hi.2 hj.2

end RangeLIS.PaperText.Cube

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube

/-- **`lem:windows`** (§"Windows, layers and sampling"): "For every scale `D` the following holds. (a) In each window the points of `P₀` have length at
most `800 D`. (b) There are at most `1 + M/(400 D)` windows. Every key lies in at most two of them, every `z ∈ [0,Y]` in at most three of the closed
intervals `[α,β]`, and `∑_W m_W ≤ 2M`. (c) If `T₀(x,z) < 400 D` and `x < z`, then there is a window with `α ≤ x` and `z ≤ β`." Difference: none.
(`M/(400 D)` is rounded down here, which is the same for a number of windows.) -/
theorem lem_windows {S M Y D : ℕ} (hS : 1 ≤ S) (hY : 1 ≤ Y) {P0 : Finset (ℕ × ℕ)} (hP : IsPts M Y P0) (hD : IsScale S M D) :
    (∀ W ∈ windows M Y P0 D, len (inWin P0 W) ≤ 800 * D) ∧
    (#(windows M Y P0 D) ≤ 1 + M / (400 * D) ∧ (∀ k, #{W ∈ windows M Y P0 D | W.1 < k ∧ k ≤ W.2} ≤ 2) ∧
      (∀ z ≤ Y, #{W ∈ windows M Y P0 D | W.1 ≤ z ∧ z ≤ W.2} ≤ 3) ∧ ∑ W ∈ windows M Y P0 D, #(inWin P0 W) ≤ 2 * M) ∧
    (∀ x z, x < z → z ≤ Y → T M P0 x z < 400 * D → ∃ W ∈ windows M Y P0 D, W.1 ≤ x ∧ z ≤ W.2) := by
  classical
  have hD1 := (hD.pos hS).1
  have hlen : ∀ j, len (P0.filter fun c => cut M Y P0 D j < c.2 ∧ c.2 ≤ cut M Y P0 D (j+1)) ≤ 400 * D := fun j => by
    have h1 := (cut_spec j (cut_le (M := M) (Y := Y) (P0 := P0) (D := D) j)).2.2
    rw [T_eq_len (cut_le_succ j)] at h1
    have h2 := len_mono (A := P0.filter fun c => cut M Y P0 D j < c.2 ∧ c.2 ≤ cut M Y P0 D (j+1))
      (B := box P0 (0, cut M Y P0 D j) (M, cut M Y P0 D (j+1))) fun c hc => by
        have h := mem_filter.1 hc; have h3 := hP.pos c h.1
        exact mem_box.2 ⟨h.1, ⟨h3.1, h.2.1⟩, h3.2, h.2.2⟩
    have h3 : len (box P0 (0, cut M Y P0 D j) (M, cut M Y P0 D (j+1))) ≤ 400 * D := by exact_mod_cast h1
    exact h2.trans h3
  have hc1 : cut M Y P0 D 0 = 0 := rfl
  have hkey : ∀ k, #{W ∈ windows M Y P0 D | W.1 < k ∧ k ≤ W.2} ≤ 2 := fun k =>
    card_windows_filter _ 1 fun i j hi hj hi' hj' h1 h2 => by
      by_contra h
      have := cut_mono (M := M) (Y := Y) (P0 := P0) (D := D) (show i + 1 ≤ j - 1 by omega)
      dsimp at h1 h2; omega
  refine ⟨fun W hW => ?_, ⟨?_, hkey, fun z hz => ?_, ?_⟩, fun x z hxz hz hT => ?_⟩
  · rcases mem_windows.1 hW with ⟨hg, rfl⟩ | ⟨-, j, h1, h2, rfl⟩
    · have h := hlen 0
      have h1 := (pieces_spec hP hD1).1
      rw [hg] at h1; rw [zero_add, h1, hc1] at h
      exact h.trans (by omega)
    · have a := hlen (j-1); have b := hlen j
      rw [show j - 1 + 1 = j by omega] at a
      refine (len_mono ?_).trans ((len_union_le _ _).trans ((Nat.add_le_add a b).trans (by omega)))
      intro c hc
      simp only [inWin, mem_union, mem_filter] at hc ⊢
      by_cases h : c.2 ≤ cut M Y P0 D j
      · exact Or.inl ⟨hc.1, hc.2.1, h⟩
      · exact Or.inr ⟨hc.1, by omega, hc.2.2⟩
  · have h1 := pieces_le (M := M) (Y := Y) hP hD1
    have h2 : pieces M Y P0 D - 1 ≤ M / (400 * D) := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact h1)
    unfold windows; split_ifs
    · simp
    · exact card_image_le.trans (by rw [Nat.card_Ioo]; omega)
  · refine card_windows_filter _ 2 fun i j hi hj hi' hj' h1 h2 => ?_
    by_contra h
    have := cut_strict (M := M) (Y := Y) hP hD1 (show i + 1 < j - 1 by omega) (by omega)
    dsimp at h1 h2; omega
  · have h1 : ∑ W ∈ windows M Y P0 D, #(inWin P0 W) = ∑ c ∈ P0, #{W ∈ windows M Y P0 D | W.1 < c.2 ∧ c.2 ≤ W.2} :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun (W : ℕ × ℕ) (c : ℕ × ℕ) => W.1 < c.2 ∧ c.2 ≤ W.2
    rw [h1]
    calc _ ≤ ∑ _c ∈ P0, 2 := sum_le_sum fun c _ => hkey c.2
      _ = 2 * #P0 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * M := Nat.mul_le_mul_left _ (card_pts hP)
  · have hg := pieces_spec (M := M) (Y := Y) hP hD1
    have hg1 := pieces_pos hP hD1 hY
    by_cases h1 : pieces M Y P0 D = 1
    · exact ⟨(0, Y), mem_windows.2 (Or.inl ⟨h1, rfl⟩), Nat.zero_le _, hz⟩
    · -- the piece of `x`
      set i := Nat.findGreatest (fun j => cut M Y P0 D j ≤ x) (pieces M Y P0 D) with hi
      have h2 : cut M Y P0 D i ≤ x := Nat.findGreatest_spec (P := fun j => cut M Y P0 D j ≤ x) (Nat.zero_le _) (by rw [hc1]; omega)
      have h3 : i < pieces M Y P0 D := lt_of_le_of_ne (Nat.findGreatest_le _) fun e => by rw [e, hg.1] at h2; omega
      have h4 : x < cut M Y P0 D (i+1) := by
        by_contra h; exact Nat.findGreatest_is_greatest (P := fun j => cut M Y P0 D j ≤ x) (Nat.lt_succ_self i) h3 (not_lt.1 h)
      by_cases h5 : i + 1 = pieces M Y P0 D
      · refine ⟨_, mem_windows.2 (Or.inr ⟨h1, i, by omega, h3, rfl⟩), (cut_mono (by omega : i - 1 ≤ i)).trans h2, ?_⟩
        rw [h5, hg.1]; exact hz
      · refine ⟨_, mem_windows.2 (Or.inr ⟨h1, i+1, by omega, by omega, rfl⟩), by simpa using h2, ?_⟩
        by_contra h6
        dsimp at h6
        have h7 := cut_full hP (i+1) (by omega : cut M Y P0 D (i+1+1) < Y)
        have h8 := T_mono (M := M) (P := P0) h4.le (cut_le_succ (i+1)) (not_le.1 h6).le
        omega

end RangeLIS.PaperText
