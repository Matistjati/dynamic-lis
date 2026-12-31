import RangeLIS.PaperText.DLayerStep

/-!
# "Nodes without marked steps" (Section "Selecting the best row"), and the tree over the rows

`selector_corner`: if no step inside the node `κ = [s₁,s₂]` is marked, then within `κ` the staircase `Γ_{ν-1}` goes
north first and then west, and its corner `s*` is a best row for every source and every column of the node.
"Marked" means marked at the build or now ("A step stays marked until the next build, even if its point disappears").
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y r : ℕ} {p : Fin r → Pair} {P₀ P : Finset Pair} {S g ν : ℕ} {Γ : ℕ → Staircase M Y}

namespace Legs

theorem ch_mono_end {u v v' : Pair} (h : u ≤ v) (h' : v ≤ v') : ch P u v ≤ ch P u v' := by
  unfold ch
  rw [ite_eq_left h, ite_eq_left (h.trans h')]
  refine Nat.cast_le.mpr (len_mono fun x hx => ?_)
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.trans h'⟩

end Legs

/-- "suppose that it goes west into a vertex `u` and then north.  Because `Γ = Γ_{ν-1}` is the highest staircase that
has certain points past it, `u+(1,1)` is one of these points.  They belong to strip `ν`, so both steps are marked." -/
theorem selector_turn (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hS : 1 ≤ S) (hΓ : LayerStairs p P₀ S g Γ)
    (h1 : 2 ≤ ν) (h2 : ν ≤ g) {s : ℕ} (hs1 : 1 ≤ s) (hs : s + 1 ≤ M + Y)
    (hw : Γ (ν - 1) s = ((Γ (ν - 1) (s - 1)).1 - 1, (Γ (ν - 1) (s - 1)).2))
    (hn : Γ (ν - 1) (s + 1) = ((Γ (ν - 1) s).1, (Γ (ν - 1) s).2 + 1)) :
    ((Γ (ν - 1) s).1 + 1, (Γ (ν - 1) s).2 + 1) ∈ strip p Γ P₀ ν ∧
      Marked (Γ (ν - 1)) (strip p Γ P₀ ν) s ∧ Marked (Γ (ν - 1)) (strip p Γ P₀ ν) (s + 1) := by
  have v0 := (Γ (ν - 1)).vert (show s - 1 ≤ M + Y by omega)
  have v1 := (Γ (ν - 1)).vert (show s ≤ M + Y by omega)
  have v2 := (Γ (ν - 1)).vert hs
  have e0 : (Γ (ν - 1) s).1 = (Γ (ν - 1) (s - 1)).1 - 1 := by rw [hw]
  have e0' : (Γ (ν - 1) s).2 = (Γ (ν - 1) (s - 1)).2 := by rw [hw]
  have e2 : (Γ (ν - 1) (s + 1)).2 = (Γ (ν - 1) s).2 + 1 := by rw [hn]
  have e2' : (Γ (ν - 1) (s + 1)).1 = (Γ (ν - 1) s).1 := by rw [hn]
  have hv : IsVertex M Y ((Γ (ν - 1) s).1 + 1, (Γ (ν - 1) s).2 + 1) := by
    obtain ⟨a1, a2, a3, a4⟩ := v0; obtain ⟨b1, b2, b3, b4⟩ := v1; obtain ⟨c1, c2, c3, c4⟩ := v2
    exact ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩
  have hpast : ¬ Under (Γ (ν - 1)) ((Γ (ν - 1) s).1 + 1, (Γ (ν - 1) s).2 + 1) :=
    past_of_slt (show s ≤ M + Y by omega) ⟨by simp only; omega, by simp only; omega⟩
  rw [under_mid h₀ hΓ (by omega) (by omega) hv] at hpast
  push Not at hpast
  obtain ⟨c, hc, hrank, hle⟩ := hpast
  have n1 := (under_mid h₀ hΓ (by omega) (by omega) v0).mp ⟨s - 1, by omega, le_rfl⟩ c hc hrank
  have n2 := (under_mid h₀ hΓ (by omega) (by omega) v2).mp ⟨s + 1, hs, le_rfl⟩ c hc hrank
  have l1 := hle.1; have l2 := hle.2
  simp only at l1 l2
  have k1 : c.2 = (Γ (ν - 1) s).2 + 1 := by
    by_contra h; exact n1 ⟨by omega, by omega⟩
  have k2 : c.1 = (Γ (ν - 1) s).1 + 1 := by
    by_contra h; exact n2 ⟨by omega, by omega⟩
  have hce : c = ((Γ (ν - 1) s).1 + 1, (Γ (ν - 1) s).2 + 1) := Prod.ext k2 k1
  have hcs : c ∈ strip p Γ P₀ ν := by
    rw [mem_strip_build hp h₀ hS hΓ (by omega) h2 hc, hrank]
    have : ν * S = (ν - 1) * S + S := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ ν by omega)
      rw [Nat.add_sub_cancel_left]; ring
    omega
  rw [← hce]
  refine ⟨hcs, Or.inl ⟨c, hcs, hs1, by omega, by omega, by omega⟩, Or.inr ⟨c, hcs, by omega, hs, ?_, by omega⟩⟩
  rw [Nat.add_sub_cancel]; omega

/-- "Let `κ` have no marked step inside.  Then within `κ` the staircase `Γ` goes north first and then west. … Let
`Γ(s*)` be the corner. … So `s*` is a best row in `κ` for all `i ∈ I_κ` and `t ∈ J_κ`."  Difference: none. -/
theorem selector_corner (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hP : PointSet M Y P) (hS : 1 ≤ S)
    (hΓ : LayerStairs p P₀ S g Γ) (h1 : 2 ≤ ν) (h2 : ν ≤ g) {s₁ s₂ : ℕ} (h12 : s₁ ≤ s₂) (h3 : s₂ ≤ M + Y)
    (hn₀ : ∀ ξ, s₁ < ξ → ξ ≤ s₂ → ¬ Marked (Γ (ν - 1)) (strip p Γ P₀ ν) ξ)
    (hn : ∀ ξ, s₁ < ξ → ξ ≤ s₂ → ¬ Marked (Γ (ν - 1)) (strip p Γ P ν) ξ) :
    ∃ s', s₁ ≤ s' ∧ s' ≤ s₂ ∧
      (∀ s, s₁ ≤ s → s < s' → Γ (ν - 1) (s + 1) = ((Γ (ν - 1) s).1, (Γ (ν - 1) s).2 + 1)) ∧
      (∀ s, s' ≤ s → s < s₂ → Γ (ν - 1) (s + 1) = ((Γ (ν - 1) s).1 - 1, (Γ (ν - 1) s).2)) ∧
      ∀ i t, InI p (Γ (ν - 1)) s₁ s₂ i → InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ t → ∀ s, s₁ ≤ s → s ≤ s₂ →
        val p Γ P ν i t s ≤ val p Γ P ν i t s' := by
  classical
  let West := fun s => Γ (ν - 1) (s + 1) = ((Γ (ν - 1) s).1 - 1, (Γ (ν - 1) s).2)
  have hex : ∃ s, s₁ ≤ s ∧ (s = s₂ ∨ West s) := ⟨s₂, h12, Or.inl rfl⟩
  have k1 := Nat.find_spec hex
  have k2 : ∀ m < Nat.find hex, ¬ (s₁ ≤ m ∧ (m = s₂ ∨ West m)) := fun m hm => Nat.find_min hex hm
  have k3 : Nat.find hex ≤ s₂ := Nat.find_min' hex ⟨h12, Or.inl rfl⟩
  generalize Nat.find hex = s' at k1 k2 k3
  have north : ∀ s, s₁ ≤ s → s < s' → Γ (ν - 1) (s + 1) = ((Γ (ν - 1) s).1, (Γ (ν - 1) s).2 + 1) := by
    intro s a b
    rcases (Γ (ν - 1)).step s (by omega) with e | e
    · exact absurd ⟨a, Or.inr e⟩ (k2 s b)
    · exact e
  have west : ∀ s, s' ≤ s → s < s₂ → West s := by
    intro s a
    induction s, a using Nat.le_induction with
    | base => intro b; rcases k1.2 with e | e; · omega
              · exact e
    | succ s a ih =>
      intro b
      have e := ih (by omega)
      rcases (Γ (ν - 1)).step (s + 1) (by omega) with e' | e'
      · exact e'
      · have hs1 := k1.1
        have := selector_turn hp h₀ hS hΓ h1 h2 (s := s + 1) (by omega) (by omega) (by
          rw [Nat.add_sub_cancel]; exact e) e'
        exact absurd this.2.1 (hn₀ (s + 1) (by omega) (by omega))
  refine ⟨s', k1.1, k3, north, west, fun i t hi hJ s a b => ?_⟩
  -- coordinates along the two arms
  have armN : ∀ x, s₁ ≤ s → s ≤ x → x ≤ s' → (Γ (ν - 1) s).1 = (Γ (ν - 1) x).1 := by
    intro x a b
    induction x, b using Nat.le_induction with
    | base => intro _; rfl
    | succ x hx ih => intro hx'; rw [north x (by omega) (by omega)]; exact ih (by omega)
  have armW : ∀ x, s' ≤ x → x ≤ s₂ → (Γ (ν - 1) x).2 = (Γ (ν - 1) s').2 := by
    intro x b
    induction x, b using Nat.le_induction with
    | base => intro _; rfl
    | succ x hx ih => intro hx'; rw [west x hx (by omega)]; exact ih (by omega)
  have hle : Γ (ν - 1) s ≤ Γ (ν - 1) s' := by
    rcases le_total s s' with h | h
    · exact ⟨(armN s' a h le_rfl).le, ((Γ (ν - 1)).nw h (by omega)).2⟩
    · exact ⟨((Γ (ν - 1)).nw h (by omega)).1, (armW s h b).le⟩
  have hd : dd p Γ P (ν - 1) i s ≤ dd p Γ P (ν - 1) i s' := ch_mono_end (hi s a b) hle
  have hK : KK p Γ P ν s t = KK p Γ P ν s' t := by
    unfold KK KM
    apply ch_congr' (hJ.2 s a b) (hJ.2 s' k1.1 k3)
    intro x
    constructor
    · rintro ⟨hx, h4, h5⟩
      have hxP := (strip_pts (p := p) (Γ := Γ) (ν := ν) hP)
      refine ⟨hx, ?_, h5⟩
      by_contra hns
      rcases le_total s s' with h | h
      · -- the key of `x` is on the arm to the north
        have e := armN s' a h le_rfl
        obtain ⟨ξ, hξ, hξ'⟩ := walk_north (Γ (ν - 1)) (hxP.key x hx).1 (hxP.key x hx).2
        have c1 : ¬ ξ ≤ s := fun h' => by have := (hξ' s (by omega)).mpr h'; have := h4.2; omega
        have c2 : ξ ≤ s' := (hξ' s' (by omega)).mp (by
          by_contra h'; exact hns ⟨by have := h4.1; omega, by omega⟩)
        exact hn ξ (by omega) (by omega) (Or.inr ⟨x, hx, hξ⟩)
      · have e := armW s h b
        obtain ⟨ξ, hξ, hξ'⟩ := walk_west (Γ (ν - 1)) (hxP.pos x hx).1 (hxP.pos x hx).2
        have c1 : ξ ≤ s := (hξ' s (by omega)).mp h4.1
        have c2 : ¬ ξ ≤ s' := fun h' => hns ⟨(hξ' s' (by omega)).mpr h', by have := h4.2; omega⟩
        exact hn ξ (by omega) (by omega) (Or.inl ⟨x, hx, hξ⟩)
    · rintro ⟨hx, h4, h5⟩
      exact ⟨hx, ⟨hle.1.trans_lt h4.1, hle.2.trans_lt h4.2⟩, h5⟩
  unfold val
  omega

end RangeLIS.PaperText
