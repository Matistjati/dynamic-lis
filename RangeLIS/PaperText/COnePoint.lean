import RangeLIS.PaperText.CKernelThm

/-! # `lem:one-point`

The text derives it from `lem:interval` and `lem:winners` for the rows `w ∈ Γ*`, where `Γ*` is a staircase through the new point. The proof here has
the same content in one step, `gain_dir`: if a pair does not gain, then no pair south-east of it gains, or no pair north-west of it. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {M Y : ℕ} {P : Finset (ℕ × ℕ)} {c : ℕ × ℕ}

/-- "If `Γ(s) < c* ≤ Γ'(t)` does not hold, then `c*` is not between `Γ(s)` and `Γ'(t)`": nothing changes. -/
theorem ch_insert_of_not {u v : ℕ × ℕ} (h : ¬ (SLt u c ∧ c ≤ v)) : ch (insert c P) u v = ch P u v := by
  have : box (insert c P) u v = box P u v := by
    ext d; rw [mem_box, mem_box, mem_insert]
    constructor
    · rintro ⟨rfl | h1, h2, h3⟩
      · exact absurd ⟨h2, h3⟩ h
      · exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
  unfold ch; rw [this]

/-- The displayed formula for the state with the point: the best chain without `c*`, or the best one through it. -/
theorem ch_insert (hc : c ∉ P) (hP : IsPts M Y (insert c P)) {u v : ℕ × ℕ} (h1 : SLt u c) (h2 : c ≤ v) :
    ch (insert c P) u v = max (ch P u v) (ch P u c + 1 + ch P c v) := by
  classical
  apply le_antisymm
  · obtain ⟨B, hB, hb, hl⟩ := exists_len (box (insert c P) u v)
    rw [ch_of_le (h1.le.trans h2), ← hl]
    by_cases hcB : c ∈ B
    · refine le_max_of_le_right ?_
      rw [ch_of_le h1.le, ch_of_le h2]
      have e1 : #(B.filter (SLt · c)) ≤ len (box P u c) := card_le_len (hb.mono (filter_subset _ _)) fun b hb' => by
        obtain ⟨h3, h4⟩ := mem_filter.1 hb'
        have h5 := mem_box.1 (hB h3)
        exact mem_box.2 ⟨(mem_insert.1 h5.1).resolve_left fun e => SLt.irrefl c (e ▸ h4), h5.2.1, h4.le⟩
      have e2 : #(B.filter (SLt c ·)) ≤ len (box P c v) := card_le_len (hb.mono (filter_subset _ _)) fun b hb' => by
        obtain ⟨h3, h4⟩ := mem_filter.1 hb'
        have h5 := mem_box.1 (hB h3)
        exact mem_box.2 ⟨(mem_insert.1 h5.1).resolve_left fun e => SLt.irrefl c (e ▸ h4), h4, h5.2.2⟩
      have e3 : #B ≤ #(B.filter (SLt · c)) + 1 + #(B.filter (SLt c ·)) := by
        have : B ⊆ (B.filter (SLt · c) ∪ {c}) ∪ B.filter (SLt c ·) := fun b hb' => by
          by_cases e : b = c
          · simp [e]
          · rcases hb b hb' c hcB e with h' | h' <;> simp [hb', h']
        refine (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans ?_) _))
        simp
      exact_mod_cast e3.trans (by omega)
    · refine le_max_of_le_left ?_
      rw [ch_of_le (h1.le.trans h2)]
      exact_mod_cast card_le_len hb fun b hb' => by
        have h5 := mem_box.1 (hB hb')
        exact mem_box.2 ⟨(mem_insert.1 h5.1).resolve_left fun e => hcB (e ▸ hb'), h5.2⟩
  · refine max_le (ch_mono_set (subset_insert _ _) _ _) ?_
    have h3 := ch_add_le (P := insert c P) h1.le h2
    have h4 := ch_mono_set (subset_insert c P) c v
    have h5 : ch P u c + 1 ≤ ch (insert c P) u c := by
      rw [ch_of_le h1.le, ch_of_le h1.le]
      have h6 : len (box P u c) + len {c} ≤ len (box P u c ∪ {c}) := by
        refine len_add_le fun a ha b hb => ?_
        rw [mem_singleton] at hb; subst hb
        have h7 := mem_box.1 ha
        have h8 : a ≠ b := fun e => hc (e ▸ h7.1)
        have h9 : a.1 ≠ b.1 := fun e => h8 (hP.inj_pos a (mem_insert_of_mem h7.1) b (mem_insert_self _ _) e)
        have h10 : a.2 ≠ b.2 := fun e => h8 (hP.inj_key a (mem_insert_of_mem h7.1) b (mem_insert_self _ _) e)
        exact ⟨lt_of_le_of_ne h7.2.2.1 h9, lt_of_le_of_ne h7.2.2.2 h10⟩
      have h7 : 1 ≤ len {c} := by
        have : IsCh {c} := fun a ha b hb hab => absurd ((mem_singleton.1 ha).trans (mem_singleton.1 hb).symm) hab
        simpa using card_le_len this Subset.rfl
      have h8 : box P u c ∪ {c} ⊆ box (insert c P) u c := by
        intro d hd
        rcases mem_union.1 hd with hd | hd
        · have := mem_box.1 hd; exact mem_box.2 ⟨mem_insert_of_mem this.1, this.2⟩
        · rw [mem_singleton] at hd; subst hd; exact mem_box.2 ⟨mem_insert_self _ _, h1, le_rfl⟩
      have := len_mono h8
      exact_mod_cast (by omega : len (box P u c) + 1 ≤ len (box (insert c P) u c))
    linarith

/-- One point changes a score by `0` or `1`. -/
theorem ch_insert_le (u v : ℕ × ℕ) : ch P u v ≤ ch (insert c P) u v ∧ ch (insert c P) u v ≤ ch P u v + 1 := by
  classical
  refine ⟨ch_mono_set (subset_insert _ _) u v, ?_⟩
  unfold ch; split_ifs with h
  · have h1 : box (insert c P) u v ⊆ insert c (box P u v) := fun d hd => by
      have := mem_box.1 hd
      rcases mem_insert.1 this.1 with rfl | h2
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_box.2 ⟨h2, this.2⟩)
    have h2 := (len_mono h1).trans (len_insert_le _ _)
    exact_mod_cast h2
  · linarith

/-- If the pair `(u,v)`, with `u < c* ≤ v`, does not gain, then no pair south-east of it gains, or no pair north-west of it. -/
theorem gain_dir (hc : c ∉ P) (hP : IsPts M Y (insert c P)) {u v : ℕ × ℕ} (hu : IsVtx M Y u) (hv : IsVtx M Y v) (h1 : SLt u c) (h2 : c ≤ v)
    (h0 : ch (insert c P) u v = ch P u v) :
    (∀ u' v', IsVtx M Y u' → IsVtx M Y v' → u.1 ≤ u'.1 → u'.2 ≤ u.2 → v.1 ≤ v'.1 → v'.2 ≤ v.2 → ch (insert c P) u' v' = ch P u' v') ∨
    (∀ u' v', IsVtx M Y u' → IsVtx M Y v' → u'.1 ≤ u.1 → u.2 ≤ u'.2 → v'.1 ≤ v.1 → v.2 ≤ v'.2 → ch (insert c P) u' v' = ch P u' v') := by
  have hP0 : IsPts M Y P := hP.mono (subset_insert _ _)
  have hcv : IsVtx M Y c := ⟨(hP.pos c (mem_insert_self _ _)).2, (hP.key c (mem_insert_self _ _)).2⟩
  -- "Let `Γ*` be a staircase that arrives at `c*` by a step north and leaves it by a step west."
  obtain ⟨Γ, hΓ, e1, -, hA⟩ := exists_lowest hcv hcv le_rfl le_rfl
  have hcp := hP.pos c (mem_insert_self _ _); have hck := hP.key c (mem_insert_self _ _)
  have hvp : ¬ Under M Γ v ∨ OnStair M Y Γ v := by
    by_cases h : Under M Γ v
    · right
      have h3 := h2.1; have h4 := h2.2
      rcases (hA v hv).1 h with h | h | h | h
      · exact ⟨_, dg_le hcv, e1.trans (le_antisymm h2 h)⟩
      · exact ⟨_, dg_le hcv, e1.trans (le_antisymm h2 h)⟩
      · omega
      · omega
    · exact Or.inl h
  obtain ⟨⟨w, hw, hw1, hw2, hw3⟩, -⟩ := lem_cut_split hP0 hΓ hu hv (h1.le.trans h2) ((hA u hu).2 (Or.inl h1.le)) hvp
  obtain ⟨s, hs, rfl⟩ := hw
  have hwv := hΓ.vtx hs
  have h3 := ch_insert hc hP h1 h2
  rw [h0] at h3
  have h4 : ch P u c + 1 + ch P c v ≤ ch P u v := by rw [h3]; exact le_max_right _ _
  rcases le_total s (dg M c) with h5 | h5
  · -- `w` is before `c*`
    left
    have h6 := hΓ.mono h5 (dg_le hcv)
    rw [e1] at h6
    intro u' v' hu' hv' a1 a2 a3 a4
    by_cases h7 : SLt u' c ∧ c ≤ v'
    · rw [ch_insert hc hP h7.1 h7.2]
      refine max_eq_left ?_
      have b1 := h7.1.1; have b2 := h7.1.2; have b3 := h7.2.1; have b4 := h7.2.2
      have b5 := hw1.1; have b6 := hw1.2; have b7 := hw2.1; have b8 := hw2.2
      have m1 := lem_cut_monge hP0 hu' hu hwv hcv a1 a2 h6.1 h6.2 hw1 h7.1.le
      have m2 := lem_cut_monge hP0 hwv hcv hv' hv h6.1 h6.2 a3 a4 h7.2 hw2
      have m3 := ch_add_le (P := P) m1.1.1 m2.1.1
      have := m1.2; have := m2.2
      linarith
    · exact ch_insert_of_not h7
  · right
    have h6 := hΓ.mono h5 hs
    rw [e1] at h6
    intro u' v' hu' hv' a1 a2 a3 a4
    by_cases h7 : SLt u' c ∧ c ≤ v'
    · rw [ch_insert hc hP h7.1 h7.2]
      refine max_eq_left ?_
      have m1 := lem_cut_monge hP0 hu hu' hcv hwv a1 a2 h6.1 h6.2 h7.1.le hw1
      have m2 := lem_cut_monge hP0 hcv hwv hv hv' h6.1 h6.2 a3 a4 hw2 h7.2
      have m3 := ch_add_le (P := P) m1.1.2.2.2 m2.1.2.2.2
      have := m1.2; have := m2.2
      linarith
    · exact ch_insert_of_not h7

end RangeLIS.PaperText.Cube

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube

/-- **`lem:one-point`** (§"Points and staircases"): "Let `Γ ≤ Γ'`, and let `c*` be a point past `Γ` and under `Γ'`. Let `K↑` and `K↓` be the matrices
with and without `c*`. Then `K↑(s,t) - K↓(s,t) ∈ {0,1}`, and it is `0` unless `Γ(s) < c* ≤ Γ'(t)`. For fixed `s` the columns `t` where it is `1` form
an interval. For fixed `t` the rows where it is `1` form an interval `[r₀(t),r₁(t)]` or the empty set, and where they are not empty, `r₀(t)` and `r₁(t)`
do not increase with `t`." Difference: none. (The hypotheses `Γ ≤ Γ'`, "past `Γ`" and "under `Γ'`" are not needed for these claims.) -/
theorem lem_one_point {M Y : ℕ} {P : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∉ P) (hP : IsPts M Y (insert c P)) {Γ Γ' : ℕ → ℕ × ℕ}
    (hΓ : IsStair M Y Γ) (hΓ' : IsStair M Y Γ') (_hle : StairLe M Y Γ Γ') (_h1 : ¬ Under M Γ c) (_h2 : Under M Γ' c) :
    let up := fun s t => ch (insert c P) (Γ s) (Γ' t)
    let dn := fun s t => ch P (Γ s) (Γ' t)
    (∀ s ≤ M+Y, ∀ t ≤ M+Y, up s t - dn s t = 0 ∨ up s t - dn s t = 1) ∧
    (∀ s ≤ M+Y, ∀ t ≤ M+Y, up s t - dn s t ≠ 0 → SLt (Γ s) c ∧ c ≤ Γ' t) ∧
    (∀ s ≤ M+Y, Set.OrdConnected {t | t ≤ M+Y ∧ up s t - dn s t = 1}) ∧
    (∀ t ≤ M+Y, Set.OrdConnected {s | s ≤ M+Y ∧ up s t - dn s t = 1}) ∧
    (∀ t t', t ≤ t' → t' ≤ M+Y → ∀ r r', IsLeast {s | s ≤ M+Y ∧ up s t - dn s t = 1} r →
      IsLeast {s | s ≤ M+Y ∧ up s t' - dn s t' = 1} r' → r' ≤ r) ∧
    (∀ t t', t ≤ t' → t' ≤ M+Y → ∀ r r', IsGreatest {s | s ≤ M+Y ∧ up s t - dn s t = 1} r →
      IsGreatest {s | s ≤ M+Y ∧ up s t' - dn s t' = 1} r' → r' ≤ r) := by
  intro up dn
  have h01 : ∀ s t, up s t - dn s t = 0 ∨ up s t - dn s t = 1 := fun s t => by
    have := ch_insert_le (P := P) (c := c) (Γ s) (Γ' t); simp only [up, dn]; omega
  have hz : ∀ s t, up s t - dn s t ≠ 0 → SLt (Γ s) c ∧ c ≤ Γ' t := fun s t h => by
    by_contra h'; exact h (sub_eq_zero.2 (ch_insert_of_not h'))
  -- a pair between two pairs that gain gains, too: `(s,t)` south-east of `(s₁,t₁)` and north-west of `(s₀,t₀)`
  have hdir : ∀ s t s0 t0 s1 t1, s0 ≤ s → s ≤ s1 → t0 ≤ t → t ≤ t1 → s1 ≤ M+Y → t1 ≤ M+Y → SLt (Γ s) c → c ≤ Γ' t →
      up s0 t0 - dn s0 t0 = 1 → up s1 t1 - dn s1 t1 = 1 → up s t - dn s t = 1 := by
    intro s t s0 t0 s1 t1 a1 a2 a3 a4 a5 a6 b1 b2 g0 g1
    rcases h01 s t with h | h
    · exfalso
      have m1 := hΓ.mono a1 (a2.trans a5); have m2 := hΓ.mono a2 a5
      have m3 := hΓ'.mono a3 (a4.trans a6); have m4 := hΓ'.mono a4 a6
      rcases gain_dir hc hP (hΓ.vtx (a2.trans a5)) (hΓ'.vtx (a4.trans a6)) b1 b2 (sub_eq_zero.1 h) with h' | h'
      · have := h' (Γ s0) (Γ' t0) (hΓ.vtx (by omega)) (hΓ'.vtx (by omega)) m1.1 m1.2 m3.1 m3.2
        simp only [up, dn] at g0; omega
      · have := h' (Γ s1) (Γ' t1) (hΓ.vtx a5) (hΓ'.vtx a6) m2.1 m2.2 m4.1 m4.2
        simp only [up, dn] at g1; omega
    · exact h
  have hcol : ∀ {s t}, up s t - dn s t = 1 → SLt (Γ s) c ∧ c ≤ Γ' t := fun {s t} h => hz s t (by omega)
  refine ⟨fun s _ t _ => h01 s t, fun s _ t _ => hz s t, fun s hs => ⟨?_⟩, fun t ht => ⟨?_⟩, ?_, ?_⟩
  · rintro t0 ⟨-, g0⟩ t1 ⟨h1, g1⟩ t ⟨a, b⟩
    have c0 := hcol g0; have c1 := hcol g1
    have m3 := hΓ'.mono a (b.trans h1); have m4 := hΓ'.mono b h1
    exact ⟨b.trans h1, hdir s t s t0 s t1 le_rfl le_rfl a b hs h1 c0.1 ⟨c1.2.1.trans m4.1, c0.2.2.trans m3.2⟩ g0 g1⟩
  · rintro s0 ⟨-, g0⟩ s1 ⟨h1, g1⟩ s ⟨a, b⟩
    have c0 := hcol g0; have c1 := hcol g1
    have m1 := hΓ.mono a (b.trans h1); have m2 := hΓ.mono b h1
    exact ⟨b.trans h1, hdir s t s0 t s1 t a b le_rfl le_rfl h1 ht ⟨m1.1.trans_lt c0.1.1, m2.2.trans_lt c1.1.2⟩ c0.2 g0 g1⟩
  · rintro t t' htt ht' r r' ⟨⟨h1, g1⟩, -⟩ ⟨⟨h2, g2⟩, h3⟩
    by_contra hlt
    have c1 := hcol g1; have c2 := hcol g2
    exact hlt (h3 ⟨h1, hdir r t' r t r' t' le_rfl (by omega) htt le_rfl h2 ht' c1.1 c2.2 g1 g2⟩)
  · rintro t t' htt ht' r r' ⟨⟨h1, g1⟩, h3⟩ ⟨⟨h2, g2⟩, -⟩
    by_contra hlt
    have c1 := hcol g1; have c2 := hcol g2
    exact hlt (h3 ⟨h2, hdir r' t r t r' t' (by omega) le_rfl le_rfl htt h2 ht' c2.1 c1.2 g1 g2⟩)

/-- The hypotheses of `lem:one-point` hold in a small case: `M = Y = 2`, the point `(1,1)`, the lowest and the highest staircase. -/
example : ∃ (P : Finset (ℕ × ℕ)) (c : ℕ × ℕ) (Γ Γ' : ℕ → ℕ × ℕ), c ∉ P ∧ IsPts 2 2 (insert c P) ∧ IsStair 2 2 Γ ∧ IsStair 2 2 Γ' ∧
    StairLe 2 2 Γ Γ' ∧ ¬ Under 2 Γ c ∧ Under 2 Γ' c := by
  refine ⟨{(2, 2)}, (1, 1), fun s => (2 - s, s - 2), fun s => (min 2 (4 - s), min 2 s), by decide,
    ⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, ?_⟩, ⟨by decide, by decide, ?_⟩, ?_, ?_, ?_⟩
  · intro s hs; dsimp; omega
  · intro s hs; dsimp; omega
  · intro s hs; exact ⟨by dsimp; omega, by dsimp; omega⟩
  · unfold Under dg; decide
  · unfold Under dg; decide

end RangeLIS.PaperText
