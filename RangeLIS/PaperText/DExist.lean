import RangeLIS.PaperText.DRank
import RangeLIS.PaperText.DStrip
import RangeLIS.CubeBlock.GridUnit

/-!
# The objects of the hypotheses exist

* `exists_layerStairs`: the staircases `Γ₀,…,Γ_g` of a layer;
* `exists_rows`: the intervals `[r₀(t), r₁(t)]` (Lemma "One point");
* `exists_kernel`: the permutation `π` (Lemma "Kernel"), from the library's `unitStmt`.

So no lemma of this part is about nothing.
-/

namespace RangeLIS.PaperText.Legs

open DynLIS.CubeBlock

variable {M Y r : ℕ}

/-- The staircases of a layer exist, for every antichain of vertices and every set of points. -/
theorem exists_layerStairs {p : Fin r → Pair} (hp : Pivots M Y p) {P₀ : Finset Pair} (h₀ : PointSet M Y P₀)
    (S : ℕ) : ∃ (g : ℕ) (Γ : ℕ → Staircase M Y), LayerStairs p P₀ S g Γ := by
  classical
  let C := fun ν => (rel p P₀).filter fun c => rankIn (rel p P₀) c = ν * S + 1
  have hC : ∀ ν, ∀ c ∈ C ν, 1 ≤ c.1 ∧ 1 ≤ c.2 := fun ν c hc => by
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
    exact ⟨(h₀.pos c this).1, (h₀.key c this).1⟩
  have hT : DownSet M Y fun _ => True := ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  let g := max 1 ⌈(((rel p P₀).sup (rankIn (rel p P₀)) : ℕ) : ℚ) / S⌉₊
  have hg : 1 ≤ g := le_max_left _ _
  refine ⟨g, fun ν => if ν = 0 then stairOf (down_zero p) else
    if ν < g then stairOf (down_above (C ν) (hC ν)) else stairOf hT, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp only [↓reduceIte]; exact zero_through hp i
  · intro G hG
    simp only [↓reduceIte]
    apply stLe_of_under
    intro s hs
    have hv := (stairOf (down_zero (M := M) (Y := Y) p)).vert hs
    rcases (under_stairOf (down_zero p) hv).mp ⟨s, hs, le_rfl⟩ with h | h | ⟨i, h⟩
    · exact (under_downSet G).axis₁ _ hv h
    · exact (under_downSet G).axis₂ _ hv h
    · exact under_mono h (onSt_under (hG i))
  · intro G
    rw [ite_eq_right (by omega), ite_eq_right (lt_irrefl g)]
    exact stLe_of_under fun s hs => (under_stairOf hT (G.vert hs)).mpr trivial
  · intro ν h1 h2 c hc e h
    rw [ite_eq_right (by omega), ite_eq_left h2] at h
    exact (under_stairOf _ (h₀.isVertex (Finset.mem_filter.mp hc).1)).mp h c
      (Finset.mem_filter.mpr ⟨hc, e⟩) le_rfl
  · intro ν h1 h2 G hG
    rw [ite_eq_right (by omega), ite_eq_left h2]
    refine stLe_of_under fun s hs => (under_stairOf _ (G.vert hs)).mpr fun c hc hcs => ?_
    exact hG c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2 ⟨s, hs, hcs⟩

/-- A set of numbers `≤ N` without holes is an interval (an empty one is `[1,0]`). -/
theorem exists_interval (N : ℕ) (Q : ℕ → Prop)
    (h : ∀ a b x, a ≤ x → x ≤ b → b ≤ N → Q a → Q b → Q x) : ∃ a b, ∀ s ≤ N, Q s ↔ a ≤ s ∧ s ≤ b := by
  classical
  by_cases hex : ∃ s, s ≤ N ∧ Q s
  · have h1 := Nat.find_spec hex
    have h2 : ∀ m < Nat.find hex, ¬ (m ≤ N ∧ Q m) := fun m hm => Nat.find_min hex hm
    refine ⟨Nat.find hex, Nat.findGreatest Q N, fun s hs => ⟨fun hQ => ⟨?_, Nat.le_findGreatest hs hQ⟩, ?_⟩⟩
    · by_contra hlt; exact h2 s (by omega) ⟨hs, hQ⟩
    · rintro ⟨h3, h4⟩
      have h5 : Q (Nat.findGreatest Q N) := Nat.findGreatest_spec h1.1 h1.2
      exact h _ _ s h3 h4 (Nat.findGreatest_le N) h1.2 h5
  · exact ⟨1, 0, fun s hs => iff_of_false (fun hQ => hex ⟨s, hs, hQ⟩) (by omega)⟩

/-- "For fixed `t` the rows where it is `1` form an interval `[r₀(t), r₁(t)]` or the empty set." -/
theorem exists_rows {Γ Γ' : Staircase M Y} {A : Finset Pair} {c : Pair} (hc : c ∉ A)
    (hA : InjPos (insert c A)) : ∃ r₀ r₁ : ℕ → ℕ, IsRows Γ Γ' A c r₀ r₁ := by
  have key : ∀ t, ∃ a b, t ≤ M + Y → ∀ s ≤ M + Y, Gain A c (Γ s) (Γ' t) ↔ a ≤ s ∧ s ≤ b := by
    intro t
    obtain ⟨a, b, h⟩ := exists_interval (M + Y) (fun s => Gain A c (Γ s) (Γ' t)) fun a b x h1 h2 h3 g1 g2 =>
      gain_box hc hA g1 g2 (Γ.nw h1 (h2.trans h3)) (Γ.nw h2 h3) ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    exact ⟨a, b, fun _ => h⟩
  choose r₀ r₁ h using key
  exact ⟨r₀, r₁, fun t ht s hs => h t ht s hs⟩

/-- Lemma "Kernel": the permutation exists, for any `Γ ≤ Γ'` and any set of points between them. -/
theorem exists_kernel {Γ Γ' : Staircase M Y} (hle : StLe Γ Γ') {A : Finset Pair} (hA : IsStrip Γ Γ' A) :
    ∃ π, IsKernel A Γ Γ' π := by
  have inj : InjPos A := hA.pts.injPos
  have hZ : InGrid M Y (gridOf A) := by
    refine ⟨gridOf_sorted inj, ?_, fun z hz => ?_⟩
    · exact List.Nodup.map_on (fun x hx y hy e => hA.pts.injKey x (mem_gridOf.mp hx) y (mem_gridOf.mp hy) e)
        (gridOf_nodup A)
    · have a := hA.pts.pos z (mem_gridOf.mp hz); have b := hA.pts.key z (mem_gridOf.mp hz)
      exact ⟨a.1, a.2, b.1, b.2⟩
  have hu : DynLIS.CubeBlock.Under (M : ℤ) Y (cutOf Γ) (cutOf Γ') := by
    intro s hs
    obtain ⟨h1, h2⟩ := hs
    exact (hle (s + M).toNat (by omega)).1
  obtain ⟨z, row, col⟩ := unitStmt M Y (cutOf Γ) (cutOf Γ') (gridOf A) hZ isCut isCut hu
  -- all points of `A` are between the cuts, so the library's matrix is `K`
  have hb : between (cutOf Γ) (cutOf Γ') (gridOf A) = gridOf A := by
    unfold between
    rw [List.filter_eq_self]
    intro x hx
    have hxA := mem_gridOf.mp hx
    have hv := hA.pts.isVertex hxA
    have d := dg_eq hv
    have hs := dg_le hv
    have h1 := (slt_of_past hs d (hA.past x hxA)).1
    have h2 := ((under_iff_diag hs d).mp (hA.under x hxA)).1
    simp only [decide_eq_true_eq]
    unfold Past
    rw [d, cutOf_at, cutOf_at]
    omega
  have hm : ∀ s ≤ M + Y, ∀ t ≤ M + Y, KM A Γ Γ' s t =
      mat (cutOf Γ) (cutOf Γ') (gridOf A) ((s : ℤ) - M) ((t : ℤ) - M) := by
    intro s hs t ht
    unfold KM mat
    rw [hb, vertex_cutOf hs, vertex_cutOf ht, ch_eq_ext inj]
  generalize mat (cutOf Γ) (cutOf Γ') (gridOf A) = m at z row col hm
  have row' : ∀ ξ, ∃ η, 1 ≤ ξ → ξ ≤ M + Y → (1 ≤ η ∧ η ≤ M + Y) ∧ raw m ((ξ : ℤ) - 1 - M) ((η : ℤ) - 1 - M) = 1 ∧
      ∀ η', 1 ≤ η' → η' ≤ M + Y → raw m ((ξ : ℤ) - 1 - M) ((η' : ℤ) - 1 - M) = 1 → η' = η := by
    intro ξ
    by_cases h : 1 ≤ ξ ∧ ξ ≤ M + Y
    · obtain ⟨c, ⟨⟨c1, c2⟩, c3⟩, c4⟩ := row ((ξ : ℤ) - 1 - M) ⟨by omega, by omega⟩
      refine ⟨(c + 1 + M).toNat, fun _ _ => ⟨⟨by omega, by omega⟩, ?_, fun η' h1 h2 e => ?_⟩⟩
      · rw [show (((c + 1 + M).toNat : ℕ) : ℤ) - 1 - M = c by omega]; exact c3
      · have := c4 ((η' : ℤ) - 1 - M) ⟨⟨by omega, by omega⟩, e⟩
        omega
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose π hπ using row'
  refine ⟨π, ⟨fun ξ hξ => (hπ ξ hξ.1 hξ.2).1, ?_, ?_⟩, ?_⟩
  · intro ξ hξ ξ' hξ' e
    have a := hπ ξ hξ.1 hξ.2
    have a' := hπ ξ' hξ'.1 hξ'.2
    obtain ⟨x, _, hx⟩ := col ((π ξ : ℤ) - 1 - M) ⟨by omega, by omega⟩
    have h1 := hx ((ξ : ℤ) - 1 - M) ⟨⟨by have := hξ.1; omega, by have := hξ.2; omega⟩, a.2.1⟩
    have h2 := hx ((ξ' : ℤ) - 1 - M) ⟨⟨by have := hξ'.1; omega, by have := hξ'.2; omega⟩, by
      rw [e]; exact a'.2.1⟩
    omega
  · rintro η ⟨h1, h2⟩
    obtain ⟨x, ⟨⟨x1, x2⟩, x3⟩, _⟩ := col ((η : ℤ) - 1 - M) ⟨by omega, by omega⟩
    refine ⟨(x + 1 + M).toNat, ⟨by omega, by omega⟩, ?_⟩
    refine ((hπ _ (by omega) (by omega)).2.2 η h1 h2 ?_).symm
    rw [show (((x + 1 + M).toNat : ℕ) : ℤ) - 1 - M = x by omega]; exact x3
  · -- the formula: both sides agree at `t = 0` and at `s = 0`, and have the same second differences
    have s0 : ∀ t ≤ M + Y, KM A Γ Γ' 0 t = -((M : ℤ) - (Γ' t).1) := by
      intro t ht
      have hv := Γ'.vert ht
      unfold KM; rw [Γ.start]
      by_cases h : ((M : ℤ), (0 : ℤ)) ≤ Γ' t
      · rw [ch_empty_rect _ h]
        · have := h.1; have := hv.2.1; simp only at *; omega
        · rintro x _ ⟨a, b⟩; have := a.1; have := b.1; have := hv.2.1; simp only at *; omega
      · rw [ch_of_not_le h]; have := hv.2.1; have := hv.2.2.1; simp only; omega
    have t0 : ∀ s ≤ M + Y, KM A Γ Γ' s 0 = -(Γ s).2 := by
      intro s hs
      have hv := Γ.vert hs
      unfold KM; rw [Γ'.start]
      by_cases h : Γ s ≤ ((M : ℤ), (0 : ℤ))
      · rw [ch_empty_rect _ h]
        · have := h.2; have := hv.2.2.1; simp only at *; omega
        · rintro x _ ⟨a, b⟩; have := a.2; have := b.2; have := hv.2.2.1; simp only at *; omega
      · rw [ch_of_not_le h]; have := hv.2.1; have := hv.2.2.1; simp only; omega
    intro s
    induction s with
    | zero => intro _ t ht; rw [s0 t ht, Γ.start]; simp
    | succ s ih =>
      intro hs t ht
      have ih := ih (by omega) t ht
      have hI : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      -- the row difference, by induction over the column
      have hrow : ∀ t ≤ M + Y, KM A Γ Γ' (s + 1) t - KM A Γ Γ' s t =
          -(Γ (s + 1)).2 + (Γ s).2 + if π (s + 1) ≤ t then 1 else 0 := by
        intro t
        induction t with
        | zero =>
          intro _
          have := (hπ (s + 1) (by omega) hs).1.1
          rw [t0 _ hs, t0 _ (by omega), ite_eq_right (by omega)]; ring
        | succ t iht =>
          intro ht
          have iht := iht (by omega)
          have h1 := hπ (s + 1) (by omega) hs
          have e : raw m (((s + 1 : ℕ) : ℤ) - 1 - M) (((t + 1 : ℕ) : ℤ) - 1 - M) =
              KM A Γ Γ' (s + 1) (t + 1) + KM A Γ Γ' s t - KM A Γ Γ' s (t + 1) - KM A Γ Γ' (s + 1) t := by
            rw [hm _ hs _ ht, hm _ (by omega) _ (by omega), hm _ (by omega) _ ht, hm _ hs _ (by omega)]
            unfold raw
            rw [show ((s + 1 : ℕ) : ℤ) - 1 - M + 1 = ((s + 1 : ℕ) : ℤ) - M by ring,
              show ((t + 1 : ℕ) : ℤ) - 1 - M + 1 = ((t + 1 : ℕ) : ℤ) - M by ring,
              show ((s + 1 : ℕ) : ℤ) - 1 - M = (s : ℤ) - M by push_cast; ring,
              show ((t + 1 : ℕ) : ℤ) - 1 - M = (t : ℤ) - M by push_cast; ring]
          by_cases hp : π (s + 1) = t + 1
          · have := h1.2.1
            rw [hp] at this
            rw [this] at e
            rw [ite_eq_right (by omega)] at iht
            rw [ite_eq_left (by omega)]; omega
          · have h0 : raw m (((s + 1 : ℕ) : ℤ) - 1 - M) (((t + 1 : ℕ) : ℤ) - 1 - M) = 0 := by
              rcases z (((s + 1 : ℕ) : ℤ) - 1 - M) (((t + 1 : ℕ) : ℤ) - 1 - M) ⟨by push_cast; omega, by push_cast; omega⟩
                ⟨by push_cast; omega, by push_cast; omega⟩ with h | h
              · exact h
              · exact absurd (h1.2.2 (t + 1) (by omega) ht h).symm hp
            rw [h0] at e
            by_cases hq : π (s + 1) ≤ t
            · rw [ite_eq_left hq] at iht; rw [ite_eq_left (by omega)]; omega
            · rw [ite_eq_right hq] at iht; rw [ite_eq_right (by omega)]; omega
      have h := hrow t ht
      rw [hI, Finset.filter_insert]
      split_ifs at h ⊢ with hp
      · rw [Finset.card_insert_of_notMem (by simp)]; push_cast; omega
      · omega

end RangeLIS.PaperText.Legs
