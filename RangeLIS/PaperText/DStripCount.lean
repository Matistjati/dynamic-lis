import RangeLIS.PaperText.DStrip

/-!
# `lem:strip`: the count `2Λ+2`, and which steps do not change (Appendix "The matrix of a strip under one change")
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y : ℕ} {Γ Γ' : Staircase M Y} {A : Finset Pair} {c : Pair}

/-- "In the third, the start has position `j*` and a key below `k*`, and the end has position `j*-1` and a key
`≥ k*`.  So `K(s₀-1,t₁+1) = -1`." -/
theorem strip_corner_se {s₀ t₁ : ℕ} (hs : WestAt Γ s₀ c.1) (hs' : (Γ (s₀ - 1)).2 < c.2)
    (ht : WestAt Γ' (t₁ + 1) c.1) (ht' : c.2 ≤ (Γ' (t₁ + 1)).2) (B : Finset Pair) :
    KM B Γ Γ' (s₀ - 1) (t₁ + 1) = -1 := by
  have h1 := hs.2.2.1
  have h2 := ht.2.2.2
  unfold KM
  rw [ch_of_not_le (fun h => by have := h.1; omega)]
  omega

/-- "In the same way `K(s₁+1,t₀-1) = -1`." -/
theorem strip_corner_nw {s₁ t₀ : ℕ} (hs : NorthAt Γ (s₁ + 1) c.2) (hs' : (Γ (s₁ + 1)).1 < c.1)
    (ht : NorthAt Γ' t₀ c.2) (ht' : c.1 ≤ (Γ' (t₀ - 1)).1) (B : Finset Pair) :
    KM B Γ Γ' (s₁ + 1) (t₀ - 1) = -1 := by
  have h1 := hs.2.2.2
  have h2 := ht.2.2.1
  unfold KM
  rw [ch_of_not_le (fun h => by have := h.2; omega)]
  omega

/-- The count of the appendix, in one state `B` (`B = A` or `B = insert c A`): at most `2Λ+2` steps
`ξ ∈ [s₀,s₁+1]` have `π(ξ) ∈ [t₀,t₁+1]`, where `Λ` bounds the length of `B`. -/
theorem strip_box_count (hle : StLe Γ Γ') (hc1 : 1 ≤ c.1 ∧ c.1 ≤ M) (hc2 : 1 ≤ c.2 ∧ c.2 ≤ Y)
    {s₀ s₁ t₀ t₁ : ℕ} (hs : ∀ s ≤ M + Y, Γ s ≺ c ↔ s₀ ≤ s ∧ s ≤ s₁)
    (ht : ∀ t ≤ M + Y, c ≤ Γ' t ↔ t₀ ≤ t ∧ t ≤ t₁) (hsN : s₀ ≤ s₁ ∧ s₁ ≤ M + Y) (htN : t₀ ≤ t₁ ∧ t₁ ≤ M + Y)
    {B : Finset Pair} {π : ℕ → ℕ} (hπ : IsKernel B Γ Γ' π) {Λ : ℕ} (hΛ : len B ≤ Λ) :
    ((Finset.Icc s₀ (s₁ + 1)).filter fun ξ => t₀ ≤ π ξ ∧ π ξ ≤ t₁ + 1).card ≤ 2 * Λ + 2 := by
  have hpast : ¬ Under Γ c := past_of_slt (hsN.1.trans hsN.2) ((hs s₀ (hsN.1.trans hsN.2)).mpr ⟨le_rfl, hsN.1⟩)
  have hund : Under Γ' c := ⟨t₁, htN.2, (ht t₁ htN.2).mpr ⟨htN.1, le_rfl⟩⟩
  obtain ⟨s₀', s₁', w1, n1, l1, e1⟩ := rows_box Γ hc1 hc2 hpast
  obtain ⟨t₀', t₁', n2, w2, l2, e2⟩ := cols_box Γ' hc1 hc2 hund
  have b1 := w1.1; have b2 := w1.2.1; have b3 := n1.2.1
  have b4 := n2.1; have b5 := n2.2.1; have b6 := w2.2.1
  -- the two descriptions of the intervals agree
  have i1 := (e1 s₀ (by omega)).mp ((hs s₀ (by omega)).mpr (by omega))
  have i2 := (e1 s₁ (by omega)).mp ((hs s₁ (by omega)).mpr (by omega))
  have i3 := (hs s₀' (by omega)).mp ((e1 s₀' (by omega)).mpr (by omega))
  have i4 := (hs s₁' (by omega)).mp ((e1 s₁' (by omega)).mpr (by omega))
  have j1 := (e2 t₀ (by omega)).mp ((ht t₀ (by omega)).mpr (by omega))
  have j2 := (e2 t₁ (by omega)).mp ((ht t₁ (by omega)).mpr (by omega))
  have j3 := (ht t₀' (by omega)).mp ((e2 t₀' (by omega)).mpr (by omega))
  have j4 := (ht t₁' (by omega)).mp ((e2 t₁' (by omega)).mpr (by omega))
  obtain rfl : s₀ = s₀' := by omega
  obtain rfl : s₁ = s₁' := by omega
  obtain rfl : t₀ = t₀' := by omega
  obtain rfl : t₁ = t₁' := by omega
  have g1 := (hs s₀ (by omega)).mpr (by omega)
  have g2 := (hs s₁ (by omega)).mpr (by omega)
  have g3 := (ht t₀ (by omega)).mpr (by omega)
  have g4 := (ht t₁ (by omega)).mpr (by omega)
  have c1 := strip_corner_se w1 (by have := (Γ.nw (show s₀ - 1 ≤ s₀ by omega) b2).2; have := g1.2; omega) w2
    (by have := (Γ'.nw (show t₁ ≤ t₁ + 1 by omega) b6).2; have := g4.2; omega) B
  have c2 := strip_corner_nw n1 (by have := (Γ.nw (show s₁ ≤ s₁ + 1 by omega) b3).1; have := g2.1; omega) n2
    (by have := (Γ'.nw (show t₀ - 1 ≤ t₀ by omega) b5).1; have := g3.1; omega) B
  have hb := hπ.box (a := s₀ - 1) (b := s₁ + 1) (a' := t₀ - 1) (b' := t₁ + 1) (by omega) b3 (by omega) b6
  rw [c1, c2, Nat.sub_add_cancel b1] at hb
  have k1 : KM B Γ Γ' (s₁ + 1) (t₁ + 1) ≤ len B := ch_le_len
  have k2 : KM B Γ Γ' (s₀ - 1) (t₀ - 1) ≤ len B := ch_le_len
  have he : ((Finset.Icc s₀ (s₁ + 1)).filter fun ξ => t₀ ≤ π ξ ∧ π ξ ≤ t₁ + 1) =
      (Finset.Icc s₀ (s₁ + 1)).filter fun ξ => t₀ - 1 < π ξ ∧ π ξ ≤ t₁ + 1 := by
    apply Finset.filter_congr
    intro x _
    omega
  rw [he]
  omega

/-- **lem:strip**, "If a point appears or disappears and the length of the strip is at most `Λ` before and after
that, then at most `2Λ+2` values `π(ξ)` change."
Difference: none.  `A` is the set without the point, so the length of `insert c A` bounds both. -/
theorem lem_strip_count (hle : StLe Γ Γ') (hA : IsStrip Γ Γ' (insert c A)) (Λ : ℕ)
    (hΛ : len (insert c A) ≤ Λ) (πu πd : ℕ → ℕ) (hu : IsKernel (insert c A) Γ Γ' πu)
    (hd : IsKernel A Γ Γ' πd) :
    ((Finset.Icc 1 (M + Y)).filter fun ξ => πu ξ ≠ πd ξ).card ≤ 2 * Λ + 2 := by
  have hcc : c ∈ insert c A := Finset.mem_insert_self _ _
  have hp := hA.pts.pos c hcc
  have hk := hA.pts.key c hcc
  obtain ⟨s₀, s₁, w1, n1, l1, e1⟩ := rows_box Γ hp hk (hA.past c hcc)
  obtain ⟨t₀, t₁, n2, w2, l2, e2⟩ := cols_box Γ' hp hk (hA.under c hcc)
  have b3 := n1.2.1; have b6 := w2.2.1
  refine le_trans (Finset.card_le_card ?_)
    (strip_box_count hle hp hk e1 e2 ⟨l1, by omega⟩ ⟨l2, by omega⟩ hu hΛ)
  intro ξ hξ
  rw [Finset.mem_filter, Finset.mem_Icc] at hξ ⊢
  have := strip_change_box hu hd e1 e2 hξ.1.1 hξ.1.2 hξ.2
  omega

/-- Lemma "Kernel", labels: a step to the west through a position without a point is mapped to the step of `Γ'`
through the same position. -/
theorem kernel_west {π : ℕ → ℕ} (hπ : IsKernel A Γ Γ' π) {ξ : ℕ} {j : ℤ} (hξ : WestAt Γ ξ j)
    (hj : ∀ a ∈ A, a.1 ≠ j) : WestAt Γ' (π ξ) j := by
  obtain ⟨h1, h2, h3, h4⟩ := hξ
  have hv := Γ.vert (show ξ - 1 ≤ M + Y by omega)
  have hv' := Γ.vert h2
  obtain ⟨η, hη, hη'⟩ := walk_west Γ' (j := j) (by have := hv'.1; omega) (by have := hv.2.1; omega)
  have hkey : (Γ ξ).2 = (Γ (ξ - 1)).2 := by
    have := Γ.diag h2; have := Γ.diag (show ξ - 1 ≤ M + Y by omega); omega
  have key : ∀ t ≤ M + Y, π ξ ≤ t ↔ η ≤ t := by
    intro t ht
    have e := hπ.step h1 h2 ht
    unfold KM at e
    rw [← hη' t ht]
    by_cases hlt : (Γ' t).1 < j
    · -- the score of the later start is one larger
      rw [ch_of_not_le (u := Γ (ξ - 1)) (v := Γ' t) (fun h => by have := h.1; omega)] at e
      by_cases hc : Γ ξ ≤ Γ' t
      · have h0 : ch A (Γ ξ) (Γ' t) = 0 := by
          apply ch_empty_rect _ hc
          rintro a _ ⟨a1, a2⟩
          have := a1.1; have := a2.1; have := hc.1; omega
        rw [h0] at e
        have := hc.1; have := hc.2
        split_ifs at e with h <;> [exact iff_of_true h hlt; omega]
      · rw [ch_of_not_le hc] at e
        split_ifs at e with h <;> [exact iff_of_true h hlt; omega]
    · have : ch A (Γ ξ) (Γ' t) = ch A (Γ (ξ - 1)) (Γ' t) := by
        by_cases hc : Γ ξ ≤ Γ' t
        · have hc' : Γ (ξ - 1) ≤ Γ' t := ⟨by omega, by have := hc.2; omega⟩
          apply ch_congr' hc hc'
          intro a
          constructor
          · rintro ⟨a1, a2, a3⟩
            have := hj a a1; have := a2.1; have := a2.2
            exact ⟨a1, ⟨by omega, by omega⟩, a3⟩
          · rintro ⟨a1, a2, a3⟩
            have := a2.1; have := a2.2
            exact ⟨a1, ⟨by omega, by omega⟩, a3⟩
        · have hc' : ¬ Γ (ξ - 1) ≤ Γ' t := fun h => hc ⟨by have := h.1; omega, by have := h.2; omega⟩
          rw [ch_of_not_le hc, ch_of_not_le hc']
          have : (Γ ξ).1 ≤ (Γ' t).1 ∧ (Γ (ξ - 1)).1 ≤ (Γ' t).1 := by omega
          omega
      split_ifs at e with h <;> [omega; exact iff_of_false h hlt]
  have r := hπ.range h1 h2
  have a := (key (π ξ) r.2).mp le_rfl
  have b := (key η hη.2.1).mpr le_rfl
  rwa [show π ξ = η by omega]

/-- The same for a step to the north through a key without a point. -/
theorem kernel_north {π : ℕ → ℕ} (hπ : IsKernel A Γ Γ' π) {ξ : ℕ} {k : ℤ} (hξ : NorthAt Γ ξ k)
    (hk : ∀ a ∈ A, a.2 ≠ k) : NorthAt Γ' (π ξ) k := by
  obtain ⟨h1, h2, h3, h4⟩ := hξ
  have hv := Γ.vert (show ξ - 1 ≤ M + Y by omega)
  have hv' := Γ.vert h2
  obtain ⟨η, hη, hη'⟩ := walk_north Γ' (k := k) (by have := hv.2.2.1; omega) (by have := hv'.2.2.2; omega)
  have hpos : (Γ ξ).1 = (Γ (ξ - 1)).1 := by
    have := Γ.diag h2; have := Γ.diag (show ξ - 1 ≤ M + Y by omega); omega
  have key : ∀ t ≤ M + Y, π ξ ≤ t ↔ η ≤ t := by
    intro t ht
    have e := hπ.step h1 h2 ht
    unfold KM at e
    rw [← hη' t ht]
    by_cases hlt : (Γ' t).2 < k
    · -- the score of the later start is one smaller
      rw [ch_of_not_le (u := Γ ξ) (v := Γ' t) (fun h => by have := h.2; omega)] at e
      by_cases hc : Γ (ξ - 1) ≤ Γ' t
      · have h0 : ch A (Γ (ξ - 1)) (Γ' t) = 0 := by
          apply ch_empty_rect _ hc
          rintro a _ ⟨a1, a2⟩
          have := a1.2; have := a2.2; have := hc.2; omega
        rw [h0] at e
        have := hc.1; have := hc.2
        split_ifs at e with h <;> [omega; exact iff_of_false h (by omega)]
      · rw [ch_of_not_le hc] at e
        split_ifs at e with h <;> [omega; exact iff_of_false h (by omega)]
    · have : ch A (Γ ξ) (Γ' t) = ch A (Γ (ξ - 1)) (Γ' t) := by
        by_cases hc : Γ ξ ≤ Γ' t
        · have hc' : Γ (ξ - 1) ≤ Γ' t := ⟨by have := hc.1; omega, by omega⟩
          apply ch_congr' hc hc'
          intro a
          constructor
          · rintro ⟨a1, a2, a3⟩
            have := a2.1; have := a2.2
            exact ⟨a1, ⟨by omega, by omega⟩, a3⟩
          · rintro ⟨a1, a2, a3⟩
            have := hk a a1; have := a2.1; have := a2.2
            exact ⟨a1, ⟨by omega, by omega⟩, a3⟩
        · have hc' : ¬ Γ (ξ - 1) ≤ Γ' t := fun h => hc ⟨by have := h.1; omega, by have := h.2; omega⟩
          rw [ch_of_not_le hc, ch_of_not_le hc']
          have : (Γ ξ).2 ≤ (Γ' t).2 ∧ (Γ (ξ - 1)).2 ≤ (Γ' t).2 := by omega
          omega
      split_ifs at e with h <;> [exact iff_of_true h (by omega); omega]
  have r := hπ.range h1 h2
  have a := (key (π ξ) r.2).mp le_rfl
  have b := (key η hη.2.1).mpr le_rfl
  rwa [show π ξ = η by omega]

/-- "We list the marked ones among them …, together with the two steps `s₀` and `s₁+1`.  By Lemma "Kernel" the others
do not change": a step whose position or key belongs to no point, and to `c` neither, keeps its value. -/
theorem strip_unmarked {πu πd : ℕ → ℕ} (hu : IsKernel (insert c A) Γ Γ' πu) (hd : IsKernel A Γ Γ' πd)
    {ξ : ℕ} (h1 : 1 ≤ ξ) (h2 : ξ ≤ M + Y) (h : ¬ Marked Γ (insert c A) ξ) : πu ξ = πd ξ := by
  unfold Marked at h
  rw [not_or] at h
  obtain ⟨hw, hn⟩ := h
  have hst := Γ.step (ξ - 1) (by omega)
  rw [Nat.sub_add_cancel h1] at hst
  rcases hst with e | e
  · have hξ : WestAt Γ ξ (Γ (ξ - 1)).1 := ⟨h1, h2, rfl, by rw [e]⟩
    have h3 : ∀ a ∈ insert c A, a.1 ≠ (Γ (ξ - 1)).1 := fun a ha e' => hw ⟨a, ha, by rwa [e']⟩
    exact (kernel_west hu hξ h3).unique (kernel_west hd hξ fun a ha => h3 a (Finset.mem_insert_of_mem ha))
  · have hξ : NorthAt Γ ξ ((Γ (ξ - 1)).2 + 1) := ⟨h1, h2, by omega, by rw [e]⟩
    have h3 : ∀ a ∈ insert c A, a.2 ≠ (Γ (ξ - 1)).2 + 1 := fun a ha e' => hn ⟨a, ha, by rwa [e']⟩
    exact (kernel_north hu hξ h3).unique (kernel_north hd hξ fun a ha => h3 a (Finset.mem_insert_of_mem ha))

end RangeLIS.PaperText
