import RangeLIS.PaperText.CLen

/-! # §"Points and staircases": the paragraph "Staircases" and `lem:cut-split` -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

variable {M Y : ℕ} {Γ Γ' : ℕ → ℕ × ℕ}

/-- "The vertex `Γ(s)` is on the diagonal `u₂ - u₁ = s - M`", and it is a vertex. -/
theorem IsStair.diag (h : IsStair M Y Γ) : ∀ s ≤ M + Y, (Γ s).1 ≤ M ∧ (Γ s).2 ≤ Y ∧ M + (Γ s).2 = s + (Γ s).1 := by
  have h1 : ∀ s ≤ M + Y, (Γ s).1 ≤ M ∧ M + (Γ s).2 = s + (Γ s).1 := by
    intro s; induction s with
    | zero => intro _; simp [h.first]
    | succ s ih => intro hs; have := ih (by omega); have := h.step s (by omega); omega
  have h2 : ∀ k ≤ M + Y, (Γ (M + Y - k)).2 ≤ Y := by
    intro k; induction k with
    | zero => intro _; simp [h.last]
    | succ k ih =>
      intro hk; have := ih (by omega); have h3 := h.step (M + Y - (k+1)) (by omega)
      rw [show M + Y - (k+1) + 1 = M + Y - k by omega] at h3; omega
  intro s hs
  have := h2 (M + Y - s) (by omega)
  rw [show M + Y - (M + Y - s) = s by omega] at this
  exact ⟨(h1 s hs).1, this, (h1 s hs).2⟩

theorem IsStair.vtx (h : IsStair M Y Γ) {s : ℕ} (hs : s ≤ M + Y) : IsVtx M Y (Γ s) := ⟨(h.diag s hs).1, (h.diag s hs).2.1⟩

/-- Along a staircase the position falls and the key grows. -/
theorem IsStair.mono (h : IsStair M Y Γ) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ M + Y) : (Γ t).1 ≤ (Γ s).1 ∧ (Γ s).2 ≤ (Γ t).2 := by
  induction t, hst using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ t hst ih => have := ih (by omega); have := h.step t (by omega); omega

theorem dg_le {u : ℕ × ℕ} (hu : IsVtx M Y u) : dg M u ≤ M + Y := by unfold dg; have := hu.1; have := hu.2; omega

theorem IsStair.dg (h : IsStair M Y Γ) {s : ℕ} (hs : s ≤ M + Y) : dg M (Γ s) = s := by
  have := h.diag s hs; unfold Cube.dg; omega

/-- "… and otherwise it is past `Γ`; then `u > Γ(s)`." -/
theorem IsStair.past (h : IsStair M Y Γ) {u : ℕ × ℕ} (hu : IsVtx M Y u) (h' : ¬ Under M Γ u) : SLt (Γ (Cube.dg M u)) u := by
  have h1 := h.diag _ (dg_le hu)
  have h2 : ¬ (u.1 ≤ (Γ (Cube.dg M u)).1 ∧ u.2 ≤ (Γ (Cube.dg M u)).2) := h'
  have := hu.1
  unfold SLt; unfold Cube.dg at *; omega

theorem IsStair.past_iff (h : IsStair M Y Γ) {u : ℕ × ℕ} (hu : IsVtx M Y u) : ¬ Under M Γ u ↔ SLt (Γ (Cube.dg M u)) u :=
  ⟨h.past hu, fun h1 h2 => absurd h1.1 (not_lt.2 h2.1)⟩

/-- "If `u ≤ Γ(t)` for any `t`, then `u` is under `Γ`." -/
theorem IsStair.under_iff (h : IsStair M Y Γ) {u : ℕ × ℕ} (hu : IsVtx M Y u) : Under M Γ u ↔ ∃ t ≤ M + Y, u ≤ Γ t := by
  refine ⟨fun h' => ⟨_, dg_le hu, h'⟩, fun ⟨t, ht, h'⟩ => ?_⟩
  by_contra hc
  have h1 := h.past hu hc
  rcases le_total t (Cube.dg M u) with h2 | h2
  · have := (h.mono h2 (dg_le hu)).2; have := h1.2; have := h'.2; omega
  · have := (h.mono h2 ht).1; have := h1.1; have := h'.1; omega

/-- "So the set of vertices under `Γ` is closed downwards." -/
theorem IsStair.under_of_le (h : IsStair M Y Γ) {u v : ℕ × ℕ} (hv : IsVtx M Y v) (huv : u ≤ v) (h' : Under M Γ v) : Under M Γ u := by
  have hu : IsVtx M Y u := ⟨huv.1.trans hv.1, huv.2.trans hv.2⟩
  obtain ⟨t, ht, h1⟩ := (h.under_iff hv).1 h'
  exact (h.under_iff hu).2 ⟨t, ht, huv.trans h1⟩

/-- "It contains the axes." -/
theorem IsStair.under_axis (h : IsStair M Y Γ) {u : ℕ × ℕ} (hu : IsVtx M Y u) (h0 : u.1 = 0 ∨ u.2 = 0) : Under M Γ u := by
  by_contra hc
  have := h.past hu hc
  rcases h0 with h0 | h0
  · have := this.1; omega
  · have := this.2; omega

theorem IsStair.under_self (h : IsStair M Y Γ) {s : ℕ} (hs : s ≤ M + Y) : Under M Γ (Γ s) := by
  unfold Under; rw [h.dg hs]

/-- The vertices of `Γ` are those under `Γ` that are at the same time `≥ Γ(s)` on their diagonal. -/
theorem IsStair.on_of (h : IsStair M Y Γ) {u : ℕ × ℕ} (hu : IsVtx M Y u) (h1 : Under M Γ u) (h2 : ¬ SLt u (Γ (Cube.dg M u))) :
    Γ (Cube.dg M u) = u := by
  have h3 := h.diag _ (dg_le hu)
  have h4 := h1.1; have h5 := h1.2; have := hu.1
  unfold SLt at h2; unfold Cube.dg at *
  exact Prod.ext (by omega) (by omega)

/-- "… and every such set belongs to a staircase": a set of vertices that is closed downwards and contains the axes is the set of the
vertices under a staircase. -/
theorem exists_stair (A : ℕ × ℕ → Prop) (hA : ∀ u v, IsVtx M Y v → u ≤ v → A v → A u) (h0 : ∀ u, IsVtx M Y u → u.1 = 0 ∨ u.2 = 0 → A u) :
    ∃ Γ, IsStair M Y Γ ∧ ∀ u, IsVtx M Y u → (Under M Γ u ↔ A u) := by
  classical
  let p : ℕ → ℕ → Prop := fun s i => M ≤ i + s ∧ i + s - M ≤ Y ∧ A (i, i + s - M)
  let i : ℕ → ℕ := fun s => Nat.findGreatest (p s) M
  have hp : ∀ s ≤ M + Y, p s (i s) := fun s hs => by
    refine Nat.findGreatest_spec (P := p s) (m := M - s) (by omega) ⟨by omega, by omega, h0 _ ⟨by dsimp; omega, by dsimp; omega⟩ ?_⟩
    dsimp; omega
  have hiM : ∀ s, i s ≤ M := fun s => Nat.findGreatest_le M
  have hmax : ∀ s j, j ≤ M → p s j → j ≤ i s := fun s j hj h => Nat.le_findGreatest hj h
  have hst : IsStair M Y fun s => (i s, i s + s - M) := by
    refine ⟨?_, ?_, fun s hs => ?_⟩
    · have := hp 0 (by omega); have := hiM 0
      simp only [Nat.add_zero] at this ⊢
      have h := (hp 0 (by omega)).1
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · have h := hp (M+Y) le_rfl
      have := h.2.1
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · have h1 := hp s (by omega); have h2 := hp (s+1) (by omega)
      have h3 := hiM s; have h4 := hiM (s+1)
      have h5 : i (s+1) ≤ i s := by
        by_cases hc : M ≤ i (s+1) + s
        · refine hmax s _ h4 ⟨hc, by have := h2.2.1; omega, hA _ (i (s+1), i (s+1) + (s+1) - M) ⟨h4, h2.2.1⟩ ⟨le_rfl, ?_⟩ h2.2.2⟩
          dsimp; omega
        · have := h1.1; omega
      have h6 : i s ≤ i (s+1) + 1 := by
        by_cases hc : i s = 0
        · omega
        · have := hmax (s+1) (i s - 1) (by omega) ⟨by have := h1.1; omega, by have := h1.2.1; omega,
            hA _ (i s, i s + s - M) ⟨h3, h1.2.1⟩ ⟨by dsimp; omega, by dsimp; omega⟩ h1.2.2⟩
          omega
      have h7 := h1.1; have h8 := h2.1
      dsimp only; omega
  refine ⟨_, hst, fun u hu => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := hp _ (dg_le hu)
    exact hA _ (i (dg M u), i (dg M u) + dg M u - M) ⟨hiM _, h1.2.1⟩ h h1.2.2
  · have h1 := hu.1; have h2 := hu.2
    have h3 : i (dg M u) ≥ u.1 := hmax _ _ h1 ⟨by unfold dg; omega, by unfold dg; omega, by
      have : (u.1, u.1 + dg M u - M) = u := Prod.ext rfl (by dsimp; unfold dg; omega)
      rw [this]; exact h⟩
    refine ⟨h3, ?_⟩
    dsimp; unfold dg at *; omega

/-- The walk of the proof of `lem:cut-split`: between a vertex under `Γ` and one past `Γ` or on it there is a vertex of `Γ`. -/
theorem IsStair.between (h : IsStair M Y Γ) {a b : ℕ × ℕ} (hb : IsVtx M Y b) (hab : a ≤ b) (h1 : Under M Γ a)
    (h2 : ¬ Under M Γ b ∨ OnStair M Y Γ b) : ∃ w, OnStair M Y Γ w ∧ a ≤ w ∧ w ≤ b := by
  induction hn : (b.1 - a.1) + (b.2 - a.2) generalizing a with
  | zero =>
    have e : a = b := le_antisymm hab ⟨by omega, by omega⟩
    subst e
    rcases h2 with h2 | h2
    · exact absurd h1 h2
    · exact ⟨a, h2, le_rfl, le_rfl⟩
  | succ n ih =>
    have ha : IsVtx M Y a := ⟨hab.1.trans hb.1, hab.2.trans hb.2⟩
    by_cases hs : SLt a (Γ (Cube.dg M a))
    · have hv := h.vtx (dg_le ha)
      have hab1 := hab.1; have hab2 := hab.2
      have hs1 := hs.1; have hs2 := hs.2
      by_cases hc : a.1 < b.1
      · obtain ⟨w, hw, h3, h4⟩ := ih (a := (a.1 + 1, a.2)) ⟨hc, hab2⟩
          ((h.under_iff ⟨by have := hb.1; dsimp; omega, by have := hb.2; dsimp; omega⟩).2 ⟨_, dg_le ha, ⟨hs1, hs2.le⟩⟩) (by dsimp; omega)
        exact ⟨w, hw, ⟨by have := h3.1; dsimp at this; omega, h3.2⟩, h4⟩
      · obtain ⟨w, hw, h3, h4⟩ := ih (a := (a.1, a.2 + 1)) ⟨hab1, by dsimp; omega⟩
          ((h.under_iff ⟨by have := hb.1; dsimp; omega, by have := hb.2; dsimp; omega⟩).2 ⟨_, dg_le ha, ⟨hs1.le, hs2⟩⟩) (by dsimp; omega)
        exact ⟨w, hw, ⟨h3.1, by have := h3.2; dsimp at this; omega⟩, h4⟩
    · exact ⟨a, ⟨_, dg_le ha, h.on_of ha h1 hs⟩, le_rfl, hab⟩

end RangeLIS.PaperText.Cube

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube

/-- **`lem:cut-split`** (§"Points and staircases"): "Let `u ≤ v` be vertices, `u` under `Γ`, and `v` past `Γ` or on it. Then
`ch(u,v) = max{ch(u,w)+ch(w,v) : w ∈ Γ, u ≤ w ≤ v}`." Difference: none (the maximum exists, that is part of the claim). -/
theorem lem_cut_split {M Y : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsPts M Y P) {Γ : ℕ → ℕ × ℕ} (hΓ : IsStair M Y Γ)
    {u v : ℕ × ℕ} (hu : IsVtx M Y u) (hv : IsVtx M Y v) (huv : u ≤ v) (h1 : Under M Γ u) (h2 : ¬ Under M Γ v ∨ OnStair M Y Γ v) :
    IsGreatest {n : ℤ | ∃ w, OnStair M Y Γ w ∧ u ≤ w ∧ w ≤ v ∧ n = ch P u w + ch P w v} (ch P u v) := by
  classical
  refine ⟨?_, by rintro n ⟨w, -, h3, h4, rfl⟩; exact ch_add_le h3 h4⟩
  obtain ⟨B, hB, hc, hl⟩ := exists_len (box P u v)
  have hBv : ∀ c ∈ B, c ∈ P ∧ SLt u c ∧ c ≤ v := fun c hc => mem_box.1 (hB hc)
  have hBx : ∀ c ∈ B, IsVtx M Y c := fun c hc => ⟨(hP.pos c (hBv c hc).1).2, (hP.key c (hBv c hc).1).2⟩
  set Bu := B.filter (Under M Γ) with hBu
  set Bp := B.filter (fun c => ¬ Under M Γ c) with hBp
  have key : ∀ w, u ≤ w → w ≤ v → (∀ c ∈ Bu, c ≤ w) → (∀ c ∈ Bp, SLt w c) → ch P u v = ch P u w + ch P w v := by
    intro w h3 h4 h5 h6
    apply le_antisymm _ (ch_add_le h3 h4)
    rw [ch_of_le h3, ch_of_le h4, ch_of_le huv, ← hl]
    have e : #Bu + #Bp = #B := card_filter_add_card_filter_not (s := B) (Under M Γ)
    have h7 : #Bu ≤ len (box P u w) := card_le_len (hc.mono (filter_subset _ _)) fun c hc =>
      mem_box.2 ⟨(hBv c (mem_filter.1 hc).1).1, (hBv c (mem_filter.1 hc).1).2.1, h5 c hc⟩
    have h8 : #Bp ≤ len (box P w v) := card_le_len (hc.mono (filter_subset _ _)) fun c hc =>
      mem_box.2 ⟨(hBv c (mem_filter.1 hc).1).1, h6 c hc, (hBv c (mem_filter.1 hc).1).2.2⟩
    push_cast [← e]; exact_mod_cast Nat.add_le_add h7 h8
  -- the last vertex under `Γ` and the first one behind it
  obtain ⟨a, ha1, ha2, ha3, ha4⟩ : ∃ a, u ≤ a ∧ a ≤ v ∧ Under M Γ a ∧ (∀ c ∈ Bu, c ≤ a) ∧ (a = u ∨ a ∈ Bu) := by
    rcases Bu.eq_empty_or_nonempty with he | he
    · exact ⟨u, le_rfl, huv, h1, by simp [he], Or.inl rfl⟩
    · obtain ⟨m, hm, h3⟩ := (hc.mono (filter_subset _ _)).exists_max he
      have h4 := mem_filter.1 hm
      exact ⟨m, (hBv m h4.1).2.1.le, (hBv m h4.1).2.2, h4.2, fun c hc => (h3 c hc).elim (fun e => e.le) SLt.le, Or.inr hm⟩
  obtain ⟨b, hb1, hb2, hb3, hb4⟩ : ∃ b, a ≤ b ∧ b ≤ v ∧ (¬ Under M Γ b ∨ OnStair M Y Γ b) ∧ ∀ c ∈ Bp, SLt b c := by
    rcases Bp.eq_empty_or_nonempty with he | he
    · exact ⟨v, ha2, le_rfl, h2, by simp [he]⟩
    · obtain ⟨m, hm, h3⟩ := (hc.mono (filter_subset _ _)).exists_min he
      have h4 := mem_filter.1 hm
      have hm1 := (hBv m h4.1).2.1
      have hmx := hBx m h4.1
      have hm2 : SLt a m := by
        rcases ha4.2 with rfl | h5
        · exact hm1
        · have h6 := mem_filter.1 h5
          rcases hc a h6.1 m h4.1 (fun e => h4.2 (e ▸ ha3)) with h7 | h7
          · exact h7
          · exact absurd (hΓ.under_of_le (hBx a h6.1) h7.le ha3) h4.2
      have hm3 := hm2.1; have hm4 := hm2.2
      have hbv : IsVtx M Y (m.1 - 1, m.2 - 1) := ⟨by have := hmx.1; dsimp; omega, by have := hmx.2; dsimp; omega⟩
      refine ⟨(m.1 - 1, m.2 - 1), ⟨by dsimp; omega, by dsimp; omega⟩, ?_, ?_, fun c hc => ?_⟩
      · have := (hBv m h4.1).2.2; exact ⟨by have := this.1; dsimp; omega, by have := this.2; dsimp; omega⟩
      · by_cases h5 : Under M Γ (m.1 - 1, m.2 - 1)
        · right
          have h6 := hΓ.past hmx h4.2
          have e : dg M (m.1 - 1, m.2 - 1) = dg M m := by have := hmx.1; unfold dg; dsimp; omega
          refine ⟨_, dg_le hbv, hΓ.on_of hbv h5 fun h7 => ?_⟩
          rw [e] at h7
          have := h6.1; have := h7.1; dsimp at this; omega
        · exact Or.inl h5
      · have : SLt (m.1 - 1, m.2 - 1) m := ⟨by dsimp; omega, by dsimp; omega⟩
        rcases h3 c hc with rfl | h5
        · exact this
        · exact this.trans h5
  obtain ⟨w, hw, h3, h4⟩ := hΓ.between ⟨hb2.1.trans hv.1, hb2.2.trans hv.2⟩ hb1 ha3 hb3
  exact ⟨w, hw, ha1.trans h3, h4.trans hb2, key w (ha1.trans h3) (h4.trans hb2) (fun c hc => (ha4.1 c hc).trans h3)
    fun c hc => (hb4 c hc).of_le h4⟩

end RangeLIS.PaperText
