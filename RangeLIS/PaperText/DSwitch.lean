import RangeLIS.PaperText.DProc
import RangeLIS.PaperText.DStripCount

/-!
# `lem:switches` (Section "Selecting the best row")

The node `κ` is `[s₁,s₂]` with the halves `[s₁,m]` and `[m+1,s₂]`; `Γ = Γ_{ν-1}`, `Γ' = Γ_ν`; the value of row `s` at
column `t` for the source `i` is `d_{ν-1}(i,s) + K_ν(s,t)`.
Difference to the text: the lemma is proved for *all* staircases `Γ_{ν-1}`, `Γ_ν` (`ν ≥ 1`) and all halvings of a node,
so also for those of a layer with `ν ≥ 2`.  Nothing about how the staircases were chosen is needed.
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y r : ℕ} {p : Fin r → Pair} {Γ : ℕ → Staircase M Y} {P : Finset Pair} {ν s₁ m s₂ : ℕ}

namespace Legs

/-! ### Facts about `J_κ` and `Ahead` -/

theorem InJ.convex {G G' : Staircase M Y} {a b t t' u : ℕ} (h : InJ G G' a b t) (h' : InJ G G' a b t')
    (h1 : t ≤ u) (h2 : u ≤ t') : InJ G G' a b u := by
  refine ⟨h2.trans h'.1, fun s hs hs' => ?_⟩
  have e1 := h.2 s hs hs'
  have e2 := h'.2 s hs hs'
  have n1 := G'.nw h1 (h2.trans h'.1)
  have n2 := G'.nw h2 h'.1
  exact ⟨e2.1.trans n2.1, e1.2.trans n1.2⟩

/-- If the differences of neighbouring rows are the same, the same half is ahead. -/
theorem ahead_congr {v w : ℕ → ℤ} (h : ∀ s, s₁ < s → s ≤ s₂ → v s - v (s - 1) = w s - w (s - 1))
    (h1 : s₁ ≤ m) (h2 : m < s₂) : Ahead v s₁ m s₂ → Ahead w s₁ m s₂ := by
  have key : ∀ s, s₁ ≤ s → s ≤ s₂ → v s - w s = v s₁ - w s₁ := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => intro _; rfl
    | succ s hs ih =>
      intro hs'
      have := ih (by omega)
      have := h (s + 1) (by omega) hs'
      rw [Nat.add_sub_cancel] at this
      omega
  intro ha s hs hs'
  obtain ⟨s', a, b, c⟩ := ha s hs hs'
  have e1 := key s hs (by omega)
  have e2 := key s' (by omega) b
  exact ⟨s', a, b, by omega⟩

/-- `Ahead` is the text's "the best value in `κ''` is at least the one in `κ'`". -/
theorem ahead_iff {v : ℕ → ℤ} (h1 : s₁ ≤ m) (h2 : m + 1 ≤ s₂) :
    Ahead v s₁ m s₂ ↔ bestVal v s₁ m h1 ≤ bestVal v (m + 1) s₂ h2 := by
  unfold bestVal
  rw [Finset.sup'_le_iff]
  constructor
  · intro h s hs
    rw [Finset.mem_Icc] at hs
    obtain ⟨s', a, b, c⟩ := h s hs.1 hs.2
    exact c.trans (Finset.le_sup' v (Finset.mem_Icc.mpr ⟨a, b⟩))
  · intro h s hs hs'
    obtain ⟨s', hs2, e⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr h2) v
    rw [Finset.mem_Icc] at hs2
    exact ⟨s', hs2.1, hs2.2, e ▸ h s (Finset.mem_Icc.mpr ⟨hs, hs'⟩)⟩

/-! ### Facts about `θ` -/

variable {G G' : Staircase M Y} {v w : ℕ → ℕ → ℤ}

theorem theta_cases (G G' : Staircase M Y) (v : ℕ → ℕ → ℤ) (s₁ m s₂ : ℕ) :
    (theta G G' v s₁ m s₂ = ⊤ ∧ ∀ t, InJ G G' s₁ s₂ t → ¬ Ahead (v t) s₁ m s₂) ∨
    ∃ t : ℕ, theta G G' v s₁ m s₂ = t ∧ InJ G G' s₁ s₂ t ∧ Ahead (v t) s₁ m s₂ ∧
      ∀ t', InJ G G' s₁ s₂ t' → Ahead (v t') s₁ m s₂ → t ≤ t' := by
  classical
  by_cases h : ∃ t, InJ G G' s₁ s₂ t ∧ Ahead (v t) s₁ m s₂
  · right
    refine ⟨Nat.find h, ?_, (Nat.find_spec h).1, (Nat.find_spec h).2, fun t' a b => Nat.find_min' h ⟨a, b⟩⟩
    apply le_antisymm
    · exact sInf_le ⟨_, Nat.find_spec h, rfl⟩
    · apply le_sInf
      rintro _ ⟨t', ht', rfl⟩
      exact Nat.cast_le.mpr (Nat.find_min' h ht')
  · left
    refine ⟨?_, fun t a b => h ⟨t, a, b⟩⟩
    unfold theta
    rw [sInf_eq_top]
    rintro _ ⟨t, ht, rfl⟩
    exact absurd ⟨t, ht⟩ h

theorem theta_congr (h : ∀ t, InJ G G' s₁ s₂ t → (Ahead (v t) s₁ m s₂ ↔ Ahead (w t) s₁ m s₂)) :
    theta G G' v s₁ m s₂ = theta G G' w s₁ m s₂ := by
  unfold theta
  congr 2
  ext t
  exact ⟨fun h' => ⟨h'.1, (h t h'.1).mp h'.2⟩, fun h' => ⟨h'.1, (h t h'.1).mpr h'.2⟩⟩

/-! ### The values in a strip -/

theorem strip_insert {c : Pair} (h : c ∈ strip p Γ (insert c P) ν) :
    strip p Γ (insert c P) ν = insert c (strip p Γ P ν) := by
  unfold strip at h ⊢
  rw [Finset.filter_insert, ite_eq_left (Finset.mem_filter.mp h).2]

/-- A point that is past `Γ_μ` does not change the scores to `Γ_μ`. -/
theorem dd_insert {c : Pair} {μ : ℕ} (h : ¬ Under (Γ μ) c) (i : Fin r) {s : ℕ} (hs : s ≤ M + Y) :
    dd p Γ (insert c P) μ i s = dd p Γ P μ i s := by
  unfold dd
  apply ch_congr
  intro x _ hx
  rw [Finset.mem_insert]
  constructor
  · rintro (rfl | h')
    · exact absurd ⟨s, hs, hx⟩ h
    · exact h'
  · exact Or.inr

theorem strip_pts (hP : PointSet M Y P) : PointSet M Y (strip p Γ P ν) := hP.mono (Finset.filter_subset _ _)

theorem isStrip_strip (hP : PointSet M Y P) : IsStrip (Γ (ν - 1)) (Γ ν) (strip p Γ P ν) :=
  ⟨strip_pts hP, fun _ hc => (Finset.mem_filter.mp hc).2.2.1, fun _ hc => (Finset.mem_filter.mp hc).2.2.2⟩

/-- `κ''` stays ahead when the column increases. -/
theorem ahead_col (hP : PointSet M Y P) (i : Fin r) (h3 : s₂ ≤ M + Y) {t t' : ℕ} (htt : t ≤ t')
    (ht : t' ≤ M + Y) (h : Ahead (val p Γ P ν i t) s₁ m s₂) : Ahead (val p Γ P ν i t') s₁ m s₂ := by
  intro s hs hs'
  obtain ⟨s', a, b, c⟩ := h s hs hs'
  refine ⟨s', a, b, ?_⟩
  have := ch_monge (strip_pts (p := p) (Γ := Γ) (ν := ν) hP).injPos
    ((Γ (ν - 1)).nw (show s ≤ s' by omega) (by omega)) ((Γ ν).nw htt ht)
  unfold val KK KM at c ⊢
  omega

/-- `κ''` stays ahead when the source increases. -/
theorem ahead_source (hp : Pivots M Y p) (hP : PointSet M Y P) {i i' : Fin r} (hii : i ≤ i') (h3 : s₂ ≤ M + Y)
    {t : ℕ} (h : Ahead (val p Γ P ν i t) s₁ m s₂) : Ahead (val p Γ P ν i' t) s₁ m s₂ := by
  intro s hs hs'
  obtain ⟨s', a, b, c⟩ := h s hs hs'
  refine ⟨s', a, b, ?_⟩
  have hpp : NorthWest (p i) (p i') := by
    rcases hii.lt_or_eq with h | rfl
    · exact ⟨(hp.anti i i' h).1.le, (hp.anti i i' h).2.le⟩
    · exact ⟨le_rfl, le_rfl⟩
  have := ch_monge hP.injPos hpp ((Γ (ν - 1)).nw (show s ≤ s' by omega) (by omega))
  unfold val dd at c ⊢
  omega

end Legs

/-- **lem:switches (a)**: "`θ_κ(i)` does not increase with `i`".  Here `i ≤ i'` are sources of the node. -/
theorem lem_switches_a (hp : Pivots M Y p) (hP : PointSet M Y P) (h3 : s₂ ≤ M + Y) {i i' : Fin r} (hii : i ≤ i') :
    th p Γ P ν s₁ m s₂ i' ≤ th p Γ P ν s₁ m s₂ i := by
  unfold th theta
  apply sInf_le_sInf
  rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩
  exact ⟨t, ⟨h1, ahead_source hp hP hii h3 h2⟩, rfl⟩

/-- "Which half is ahead can change with `t` only … at `t = π(s)`": if it differs between `t-1` and `t`, then
`t = π(ξ)` for a step `ξ` inside `κ`. -/
theorem switches_change {π : ℕ → ℕ} (hπ : IsKernel (strip p Γ P ν) (Γ (ν - 1)) (Γ ν) π)
    (h1 : s₁ ≤ m) (h2 : m < s₂) (h3 : s₂ ≤ M + Y) (i : Fin r) {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ M + Y)
    (ha : Ahead (val p Γ P ν i t) s₁ m s₂) (hb : ¬ Ahead (val p Γ P ν i (t - 1)) s₁ m s₂) :
    ∃ ξ, s₁ < ξ ∧ ξ ≤ s₂ ∧ π ξ = t := by
  by_contra hc
  push Not at hc
  refine hb (ahead_congr (fun s hs hs' => ?_) h1 h2 ha)
  have e1 := hπ.step (ξ := s) (t := t) (by omega) (by omega) ht
  have e2 := hπ.step (ξ := s) (t := t - 1) (by omega) (by omega) (by omega)
  have := hc s hs hs'
  unfold val KK
  split_ifs at e1 e2 <;> omega

/-- "For an unmarked step … `π(s)` is not in `J_κ` or it is its first element": if `t-1` and `t = π(ξ)` are both in
`J_κ`, then `ξ` is marked. -/
theorem switches_marked {π : ℕ → ℕ} (hπ : IsKernel (strip p Γ P ν) (Γ (ν - 1)) (Γ ν) π)
    (h3 : s₂ ≤ M + Y) {ξ : ℕ} (hξ : s₁ < ξ) (hξ' : ξ ≤ s₂) (hJ : InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ (π ξ))
    (hJ' : InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ (π ξ - 1)) : Marked (Γ (ν - 1)) (strip p Γ P ν) ξ := by
  by_contra h
  unfold Marked at h
  rw [not_or] at h
  obtain ⟨hw, hn⟩ := h
  have hst := (Γ (ν - 1)).step (ξ - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hst
  rcases hst with e | e
  · have hs : WestAt (Γ (ν - 1)) ξ ((Γ (ν - 1)) (ξ - 1)).1 := ⟨by omega, by omega, rfl, by rw [e]⟩
    have := (kernel_west hπ hs fun a ha e' => hw ⟨a, ha, by rwa [e']⟩).2.2.2
    have := (hJ.2 (ξ - 1) (by omega) (by omega)).1
    omega
  · have hs : NorthAt (Γ (ν - 1)) ξ (((Γ (ν - 1)) (ξ - 1)).2 + 1) := ⟨by omega, by omega, by omega, by rw [e]⟩
    have := (kernel_north hπ hs fun a ha e' => hn ⟨a, ha, by rwa [e']⟩).2.2.1
    have := (hJ'.2 ξ (by omega) hξ').2
    have := hs.2.2.2
    omega

/-- **lem:switches (b)**: "`θ_κ(i)` is `∞`, the first element of `J_κ`, or `π(ξ)` for a marked step `ξ` inside `κ`." -/
theorem lem_switches_b {π : ℕ → ℕ} (hπ : IsKernel (strip p Γ P ν) (Γ (ν - 1)) (Γ ν) π)
    (h1 : s₁ ≤ m) (h2 : m < s₂) (h3 : s₂ ≤ M + Y) (i : Fin r) :
    th p Γ P ν s₁ m s₂ i = ⊤ ∨
    (∃ t : ℕ, th p Γ P ν s₁ m s₂ i = t ∧ InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ t ∧
      ∀ t', InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ t' → t ≤ t') ∨
    (∃ ξ, s₁ < ξ ∧ ξ ≤ s₂ ∧ Marked (Γ (ν - 1)) (strip p Γ P ν) ξ ∧ th p Γ P ν s₁ m s₂ i = (π ξ : ℕ)) := by
  rcases theta_cases (Γ (ν - 1)) (Γ ν) (val p Γ P ν i) s₁ m s₂ with h | ⟨t, h, hJ, ha, hmin⟩
  · exact Or.inl h.1
  · right
    by_cases hf : ∀ t', InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ t' → t ≤ t'
    · exact Or.inl ⟨t, h, hJ, hf⟩
    · right
      push Not at hf
      obtain ⟨t', hJ', hlt⟩ := hf
      have hJ1 : InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ (t - 1) := hJ'.convex hJ (by omega) (by omega)
      have hb : ¬ Ahead (val p Γ P ν i (t - 1)) s₁ m s₂ := fun h' => by have := hmin _ hJ1 h'; omega
      obtain ⟨ξ, a, b, rfl⟩ := switches_change hπ h1 h2 h3 i (by omega) hJ.1 ha hb
      exact ⟨ξ, a, b, switches_marked hπ h3 a b hJ hJ1, h⟩

end RangeLIS.PaperText
