import RangeLIS.PaperText.DLayerDefs
import RangeLIS.PaperText.DStair

/-!
# Staircases from sets that are closed downwards, and the staircases of a layer

"So the set of vertices under `Γ` is closed downwards.  It contains the axes, and every such set belongs to a
staircase" (Section "Points and staircases"): `stairOf`, `under_stairOf`.  With it the extremal definitions of
`Γ₀, …, Γ_g` (Section "Strips") are turned into descriptions of the vertices under them: `under_zero`, `under_mid`,
`under_top`.  `exists_layerStairs` says that the staircases of a layer exist.
-/

namespace RangeLIS.PaperText.Legs

variable {M Y r : ℕ}

/-- A set of vertices that is closed downwards and contains the axes. -/
structure DownSet (M Y : ℕ) (D : Pair → Prop) : Prop where
  down : ∀ u v, IsVertex M Y u → IsVertex M Y v → u ≤ v → D v → D u
  axis₁ : ∀ u, IsVertex M Y u → u.1 = 0 → D u
  axis₂ : ∀ u, IsVertex M Y u → u.2 = 0 → D u

/-- Walk from `(M,0)`: north if this stays in `D`, and otherwise west. -/
noncomputable def walk (M Y : ℕ) (D : Pair → Prop) : ℕ → Pair
  | 0 => ((M : ℤ), 0)
  | s + 1 => by
      classical exact
        let u := walk M Y D s
        if u.2 + 1 ≤ Y ∧ D (u.1, u.2 + 1) then (u.1, u.2 + 1) else (u.1 - 1, u.2)

theorem walk_succ (D : Pair → Prop) (s : ℕ) :
    ((walk M Y D s).2 + 1 ≤ Y ∧ D ((walk M Y D s).1, (walk M Y D s).2 + 1) ∧
      walk M Y D (s + 1) = ((walk M Y D s).1, (walk M Y D s).2 + 1)) ∨
    (¬ ((walk M Y D s).2 + 1 ≤ Y ∧ D ((walk M Y D s).1, (walk M Y D s).2 + 1)) ∧
      walk M Y D (s + 1) = ((walk M Y D s).1 - 1, (walk M Y D s).2)) := by
  by_cases h : (walk M Y D s).2 + 1 ≤ Y ∧ D ((walk M Y D s).1, (walk M Y D s).2 + 1)
  · left; refine ⟨h.1, h.2, ?_⟩; simp only [walk]; rw [ite_eq_left h]
  · right; refine ⟨h, ?_⟩; simp only [walk]; rw [ite_eq_right h]

/-- The vertex number `s` of the walk is the last vertex of its diagonal that is in `D`. -/
theorem walk_inv {D : Pair → Prop} (hD : DownSet M Y D) : ∀ s ≤ M + Y,
    IsVertex M Y (walk M Y D s) ∧ (walk M Y D s).2 - (walk M Y D s).1 = (s : ℤ) - M ∧ D (walk M Y D s) ∧
      ∀ u, IsVertex M Y u → u = ((walk M Y D s).1 + 1, (walk M Y D s).2 + 1) → ¬ D u := by
  intro s
  induction s with
  | zero =>
    intro _
    have hv : IsVertex M Y (walk M Y D 0) := by simp [walk, IsVertex]
    refine ⟨hv, by simp [walk], hD.axis₂ _ hv rfl, fun u hu e => ?_⟩
    have := hu.2.1
    rw [e] at this
    simp only [walk] at this
    omega
  | succ s ih =>
    intro hs
    obtain ⟨v, d, m, g⟩ := ih (by omega)
    obtain ⟨v1, v2, v3, v4⟩ := v
    rcases walk_succ (M := M) (Y := Y) D s with ⟨h1, h2, e⟩ | ⟨h, e⟩
    · rw [e]
      refine ⟨⟨v1, v2, by simp only; omega, h1⟩, by simp only; push_cast; omega, h2, fun u hu e' hu' => ?_⟩
      subst e'
      obtain ⟨w1, w2, w3, w4⟩ := hu
      simp only at w1 w2 w3 w4
      have hw : IsVertex M Y ((walk M Y D s).1 + 1, (walk M Y D s).2 + 1) := ⟨by simp only; omega, w2,
        by simp only; omega, by simp only; omega⟩
      have hle : ((walk M Y D s).1 + 1, (walk M Y D s).2 + 1) ≤
          ((walk M Y D s).1 + 1, (walk M Y D s).2 + 1 + 1) := ⟨le_rfl, by simp only; omega⟩
      exact g _ hw rfl (hD.down _ _ hw ⟨w1, w2, w3, w4⟩ hle hu')
    · have hpos : 1 ≤ (walk M Y D s).1 := by
        by_contra h0
        have h0' : (walk M Y D s).1 = 0 := by omega
        apply h
        have : (walk M Y D s).2 + 1 ≤ Y := by omega
        exact ⟨this, hD.axis₁ _ ⟨v1, v2, by simp only; omega, this⟩ h0'⟩
      rw [e]
      have hv' : IsVertex M Y ((walk M Y D s).1 - 1, (walk M Y D s).2) :=
        ⟨by simp only; omega, by simp only; omega, v3, v4⟩
      refine ⟨hv', by simp only; push_cast; omega, hD.down _ _ hv' ⟨v1, v2, v3, v4⟩
        ⟨by simp only; omega, le_rfl⟩ m, fun u hu e' hu' => ?_⟩
      subst e'
      obtain ⟨w1, w2, w3, w4⟩ := hu
      simp only [sub_add_cancel] at w1 w2 w3 w4 hu'
      exact h ⟨w4, hu'⟩

/-- "every such set belongs to a staircase". -/
noncomputable def stairOf {D : Pair → Prop} (hD : DownSet M Y D) : Staircase M Y where
  at_ := walk M Y D
  start := rfl
  stop := by
    obtain ⟨⟨v1, v2, v3, v4⟩, d, _⟩ := walk_inv hD (M + Y) le_rfl
    push_cast at d
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  step := by
    intro s _
    rcases walk_succ (M := M) (Y := Y) D s with ⟨_, _, e⟩ | ⟨_, e⟩
    · exact Or.inr e
    · exact Or.inl e

theorem under_stairOf {D : Pair → Prop} (hD : DownSet M Y D) {u : Pair} (hu : IsVertex M Y u) :
    Under (stairOf hD) u ↔ D u := by
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨v, _, m, _⟩ := walk_inv hD t ht
    exact hD.down _ _ hu v h m
  · intro h
    have hs := dg_le hu
    have e := dg_eq hu
    by_contra hn
    have hslt := slt_of_past hs e hn
    obtain ⟨⟨v1, v2, v3, v4⟩, d, m, g⟩ := walk_inv hD _ hs
    obtain ⟨u1, u2, u3, u4⟩ := hu
    have h1 : (walk M Y D (dg M u)).1 < u.1 := hslt.1
    have h2 : (walk M Y D (dg M u)).2 < u.2 := hslt.2
    have hw : IsVertex M Y ((walk M Y D (dg M u)).1 + 1, (walk M Y D (dg M u)).2 + 1) :=
      ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩
    exact g _ hw rfl (hD.down _ _ hw ⟨u1, u2, u3, u4⟩ ⟨by simp only; omega, by simp only; omega⟩ h)

theorem onSt_under {Γ : Staircase M Y} {u : Pair} (h : OnSt Γ u) : Under Γ u := by
  obtain ⟨s, hs, rfl⟩ := h; exact ⟨s, hs, le_rfl⟩

/-- The vertices under a staircase: closed downwards, with the axes. -/
theorem under_downSet (Γ : Staircase M Y) : DownSet M Y (Under Γ) where
  down := fun _ _ _ _ h h' => under_mono h h'
  axis₁ := fun u hu e => ⟨M + Y, le_rfl, by rw [Γ.stop]; exact ⟨e.le, hu.2.2.2⟩⟩
  axis₂ := fun u hu e => ⟨0, by omega, by rw [Γ.start]; exact ⟨hu.2.1, e.le⟩⟩

/-! ### The staircases of a layer -/

variable {p : Fin r → Pair} {P₀ : Finset Pair} {S g : ℕ} {Γ : ℕ → Staircase M Y}

theorem down_zero (p : Fin r → Pair) : DownSet M Y fun u => u.1 = 0 ∨ u.2 = 0 ∨ ∃ i, u ≤ p i where
  down := by
    rintro u v ⟨u1, _, u3, _⟩ _ ⟨h1, h2⟩ (h | h | ⟨i, h⟩)
    · left; omega
    · right; left; omega
    · exact Or.inr (Or.inr ⟨i, ⟨h1.trans h.1, h2.trans h.2⟩⟩)
  axis₁ := fun _ _ h => Or.inl h
  axis₂ := fun _ _ h => Or.inr (Or.inl h)

theorem down_above (C : Finset Pair) (hC : ∀ c ∈ C, 1 ≤ c.1 ∧ 1 ≤ c.2) : DownSet M Y fun u => ∀ c ∈ C, ¬ c ≤ u where
  down := fun _ _ _ _ h h' c hc hcu => h' c hc (hcu.trans h)
  axis₁ := fun u _ h c hc hcu => by have := hcu.1; have := (hC c hc).1; omega
  axis₂ := fun u _ h c hc hcu => by have := hcu.2; have := (hC c hc).2; omega

/-- The staircase of the set "on an axis or `≤` a pivot" goes through all pivots. -/
theorem zero_through (hp : Pivots M Y p) (i : Fin r) : OnSt (stairOf (down_zero (M := M) (Y := Y) p)) (p i) := by
  have hv := hp.vert i
  have hu : Under (stairOf (down_zero (M := M) (Y := Y) p)) (p i) :=
    (under_stairOf _ hv).mpr (Or.inr (Or.inr ⟨i, le_rfl⟩))
  have hs := dg_le hv
  have hle := (under_iff_diag hs (dg_eq hv)).mp hu
  have hd := (stairOf (down_zero (M := M) (Y := Y) p)).diag hs
  have hv' := (stairOf (down_zero (M := M) (Y := Y) p)).vert hs
  have hD := (under_stairOf (down_zero (M := M) (Y := Y) p) hv').mp ⟨_, hs, le_rfl⟩
  have e := dg_eq hv
  obtain ⟨v1, v2, v3, v4⟩ := hv
  have l1 := hle.1
  have l2 := hle.2
  refine ⟨dg M (p i), hs, ?_⟩
  rcases hD with h | h | ⟨j, h⟩
  · exact Prod.ext (by omega) (by omega)
  · exact Prod.ext (by omega) (by omega)
  · have hij : p i ≤ p j := hle.trans h
    have h1 := hij.1; have h2 := hij.2
    have : i = j := by
      rcases lt_trichotomy i j with h' | h' | h'
      · have := (hp.anti _ _ h').1; omega
      · exact h'
      · have := (hp.anti _ _ h').2; omega
    subst this
    have h3 := h.1; have h4 := h.2
    exact Prod.ext (by omega) (by omega)

/-- What is under `Γ₀`: the axes, and what is `≤` a pivot. -/
theorem under_zero (hp : Pivots M Y p) (hΓ : LayerStairs p P₀ S g Γ) {u : Pair} (hu : IsVertex M Y u) :
    Under (Γ 0) u ↔ u.1 = 0 ∨ u.2 = 0 ∨ ∃ i, u ≤ p i := by
  constructor
  · intro h
    exact (under_stairOf (down_zero p) hu).mp (under_of_stLe (hΓ.low_min _ (zero_through hp)) h)
  · rintro (h | h | ⟨i, h⟩)
    · exact (under_downSet (Γ 0)).axis₁ u hu h
    · exact (under_downSet (Γ 0)).axis₂ u hu h
    · exact under_mono h (onSt_under (hΓ.low_on i))

/-- "The vertices under `Γ_ν` are thus those that are not `≥` any of these points." -/
theorem under_mid (h₀ : PointSet M Y P₀) (hΓ : LayerStairs p P₀ S g Γ) {ν : ℕ} (h1 : 0 < ν) (h2 : ν < g)
    {u : Pair} (hu : IsVertex M Y u) :
    Under (Γ ν) u ↔ ∀ c ∈ rel p P₀, rankIn (rel p P₀) c = ν * S + 1 → ¬ c ≤ u := by
  constructor
  · intro h c hc e hcu
    exact hΓ.mid_past ν h1 h2 c hc e (under_mono hcu h)
  · intro h
    have hC : ∀ c ∈ (rel p P₀).filter (fun c => rankIn (rel p P₀) c = ν * S + 1), 1 ≤ c.1 ∧ 1 ≤ c.2 := by
      intro c hc
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
      exact ⟨(h₀.pos c this).1, (h₀.key c this).1⟩
    refine under_of_stLe (hΓ.mid_max ν h1 h2 (stairOf (down_above _ hC)) ?_) ((under_stairOf _ hu).mpr ?_)
    · intro c hc e h'
      have hcv := h₀.isVertex (Finset.mem_filter.mp hc).1
      exact (under_stairOf (down_above _ hC) hcv).mp h' c (Finset.mem_filter.mpr ⟨hc, e⟩) le_rfl
    · intro c hc
      rw [Finset.mem_filter] at hc
      exact h c hc.1 hc.2

/-- Everything is under `Γ_g`. -/
theorem under_top (hΓ : LayerStairs p P₀ S g Γ) {u : Pair} (hu : IsVertex M Y u) : Under (Γ g) u := by
  have hD : DownSet M Y fun _ => True := ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  exact under_of_stLe (hΓ.top _) ((under_stairOf hD hu).mpr trivial)

end RangeLIS.PaperText.Legs
