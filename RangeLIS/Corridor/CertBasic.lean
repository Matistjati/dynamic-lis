module

public import RangeLIS.Corridor.Contracts

/-!
# Certificates, part 1: paths, uncrossing, and optimal paths between two others

Helper lemmas of `CertStmt`, `ApartStmt` and `CertWStmt` (`Corridor/Contracts.lean`). They live in the namespace
`RangeLIS.Corridor.Cert`; the three statements are proved in `Corridor/CertFinal.lean`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Cert

open Finset

variable {k : ℕ} {A A₀ : ℕ → ℕ → ℕ → ℤ} {C C₀ : ℕ → ℕ → ℤ} {β : ℕ → ℤ} {b : Box}

/-! ### Paths -/

theorem path_mono {p : ℕ → ℕ} {x z : ℕ} (h : IsPath k p x z) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ k) : p s ≤ p t := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t hst ih => exact (ih (by omega)).trans (h.2.2 t (by omega))

theorem path_le {p : ℕ → ℕ} {x z : ℕ} (h : IsPath k p x z) : x ≤ z := by
  have := path_mono h (Nat.zero_le k) le_rfl
  rwa [h.1, h.2.1] at this

theorem path_min {p r : ℕ → ℕ} {x z x' z' : ℕ} (hp : IsPath k p x z) (hr : IsPath k r x' z') :
    IsPath k (fun t => min (p t) (r t)) (min x x') (min z z') := by
  refine ⟨by simp only [hp.1, hr.1], by simp only [hp.2.1, hr.2.1], fun t ht => ?_⟩
  have h1 := hp.2.2 t ht
  have h2 := hr.2.2 t ht
  change min (p t) (r t) ≤ min (p (t + 1)) (r (t + 1))
  omega

theorem path_max {p r : ℕ → ℕ} {x z x' z' : ℕ} (hp : IsPath k p x z) (hr : IsPath k r x' z') :
    IsPath k (fun t => max (p t) (r t)) (max x x') (max z z') := by
  refine ⟨by simp only [hp.1, hr.1], by simp only [hp.2.1, hr.2.1], fun t ht => ?_⟩
  have h1 := hp.2.2 t ht
  have h2 := hr.2.2 t ht
  change max (p t) (r t) ≤ max (p (t + 1)) (r (t + 1))
  omega

/-- Uncrossing inside one transfer. The pairs need only be feasible themselves. -/
theorem swap_step {B : ℕ → ℕ → ℤ} (hB : IsTransfer B) {a a' c c' : ℕ} (ha : a ≤ a') (hc : c ≤ c') :
    B a a' + B c c' ≤ B (min a c) (min a' c') + B (max a c) (max a' c') := by
  rcases le_total a c with h | h <;> rcases le_total a' c' with h' | h'
  · simp [h, h']
  · have := hB.monge a c c' a' h hc h'
    simp only [min_eq_left h, max_eq_right h, min_eq_right h', max_eq_left h']
    linarith
  · have := hB.monge c a a' c' h ha h'
    simp only [min_eq_right h, max_eq_left h, min_eq_left h', max_eq_right h']
    linarith
  · simp only [min_eq_right h, max_eq_left h, min_eq_right h', max_eq_left h']
    linarith

/-- Uncrossing two paths loses nothing. -/
theorem pathVal_min_max (hA : ∀ t < k, IsTransfer (A t)) {p r : ℕ → ℕ} {x z x' z' : ℕ}
    (hp : IsPath k p x z) (hr : IsPath k r x' z') :
    pathVal A k p + pathVal A k r ≤
      pathVal A k (fun t => min (p t) (r t)) + pathVal A k (fun t => max (p t) (r t)) := by
  unfold pathVal
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have ht := mem_range.1 ht
  exact swap_step (hA t ht) (hp.2.2 t ht) (hr.2.2 t ht)

/-! ### Optimal paths between two others -/

/-- Between two ordered best paths there is a best path for every feasible pair of the box. -/
theorem exists_between (hA : ∀ t < k, IsTransfer (A t)) (hJ : Joins A k C) {p p' : ℕ → ℕ} {x0 x1 z0 z1 x z : ℕ}
    (hp : IsOpt A k C p x0 z0) (hp' : IsOpt A k C p' x1 z1) (hpp : ∀ t ≤ k, p t ≤ p' t)
    (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hz0 : z0 ≤ z) (hz1 : z ≤ z1) (hxz : x ≤ z) :
    ∃ r, IsOpt A k C r x z ∧ ∀ t ≤ k, p t ≤ r t ∧ r t ≤ p' t := by
  obtain ⟨-, s, hs, hsv⟩ := hJ x z hxz
  -- push `s` above `p`
  have h1 := pathVal_min_max hA hp.1 hs
  have hlo := path_min hp.1 hs
  have hup := path_max hp.1 hs
  rw [min_eq_left hx0, min_eq_left hz0] at hlo
  rw [max_eq_right hx0, max_eq_right hz0] at hup
  have h2 := (hJ x0 z0 (path_le hp.1)).1 _ hlo
  have h3 := hp.2
  -- and the result below `p'`
  have h4 := pathVal_min_max hA hup hp'.1
  have hlo' := path_min hup hp'.1
  have hup' := path_max hup hp'.1
  rw [min_eq_left hx1, min_eq_left hz1] at hlo'
  rw [max_eq_right hx1, max_eq_right hz1] at hup'
  have h5 := (hJ x1 z1 (path_le hp'.1)).1 _ hup'
  have h6 := hp'.2
  have h7 := (hJ x z hxz).1 _ hlo'
  refine ⟨_, ⟨hlo', le_antisymm h7 (by linarith)⟩, fun t ht => ?_⟩
  have := hpp t ht
  change p t ≤ min (max (p t) (s t)) (p' t) ∧ min (max (p t) (s t)) (p' t) ≤ p' t
  omega

/-! ### Weighted ends -/

theorem le_opt_of_mem {f : ℕ → ℤ} {lo hi t : ℕ} (h1 : lo ≤ t) (h2 : t ≤ hi) : f t ≤ opt f lo hi := by
  have hm : t ∈ Icc lo hi := mem_Icc.2 ⟨h1, h2⟩
  unfold opt
  rw [dite_eq_left ⟨t, hm⟩]
  exact le_sup' f hm

theorem exists_opt_val (f : ℕ → ℤ) {lo hi : ℕ} (h : lo ≤ hi) : ∃ t, lo ≤ t ∧ t ≤ hi ∧ f t = opt f lo hi := by
  have hne : (Icc lo hi).Nonempty := nonempty_Icc.2 h
  obtain ⟨t, ht, he⟩ := exists_mem_eq_sup' hne f
  refine ⟨t, (mem_Icc.1 ht).1, (mem_Icc.1 ht).2, ?_⟩
  unfold opt
  rw [dite_eq_left hne, he]

/-- A path from `x` to an admissible end is worth at most the gain. -/
theorem val_le_gain (hJ : Joins A k C) {r : ℕ → ℕ} {x y : ℕ} (hr : IsPath k r x y) (h1 : b.z0 ≤ y) (h2 : y ≤ b.z1) :
    pathVal A k r + β y ≤ gain C β b x := by
  have hxy := path_le hr
  have h3 := (hJ x y hxy).1 r hr
  have h4 : C x y + β y ≤ gain C β b x := le_opt_of_mem (f := fun z => C x z + β z) (max_le hxy h1) h2
  linarith

theorem optW_val {p : ℕ → ℕ} {x : ℕ} (h : IsOptW A k C β b p x) : pathVal A k p + β (p k) = gain C β b x := by
  rw [h.1.2]
  exact h.2.2.2

theorem optW_of_ge (hJ : Joins A k C) {r : ℕ → ℕ} {x : ℕ} (hr : IsPath k r x (r k)) (h1 : b.z0 ≤ r k) (h2 : r k ≤ b.z1)
    (h : gain C β b x ≤ pathVal A k r + β (r k)) : IsOptW A k C β b r x := by
  have hxy := path_le hr
  have h3 := (hJ x _ hxy).1 r hr
  have h4 : C x (r k) + β (r k) ≤ gain C β b x := le_opt_of_mem (f := fun z => C x z + β z) (max_le hxy h1) h2
  exact ⟨⟨hr, by linarith⟩, max_le hxy h1, h2, by linarith⟩

theorem exists_optW (hJ : Joins A k C) (β : ℕ → ℤ) {x : ℕ} (h : max x b.z0 ≤ b.z1) : ∃ r, IsOptW A k C β b r x := by
  obtain ⟨z, h1, h2, h3⟩ := exists_opt_val (fun z => C x z + β z) h
  obtain ⟨-, r, hr, hrv⟩ := hJ x z ((le_max_left _ _).trans h1)
  have he : r k = z := hr.2.1
  subst he
  exact ⟨r, ⟨hr, hrv⟩, h1, h2, h3⟩

/-- `f (min a c) + f (max a c) = f a + f c`. -/
theorem weight_min_max (f : ℕ → ℤ) (a c : ℕ) : f (min a c) + f (max a c) = f a + f c := by
  rcases le_total a c with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm]

/-- Between two ordered best paths with weighted ends there is one for every start between theirs. -/
theorem exists_betweenW (hA : ∀ t < k, IsTransfer (A t)) (hJ : Joins A k C) {p p' : ℕ → ℕ} {x0 x1 x : ℕ}
    (hp : IsOptW A k C β b p x0) (hp' : IsOptW A k C β b p' x1) (hpp : ∀ t ≤ k, p t ≤ p' t)
    (hx0 : x0 ≤ x) (hx1 : x ≤ x1) :
    ∃ r, IsOptW A k C β b r x ∧ ∀ t ≤ k, p t ≤ r t ∧ r t ≤ p' t := by
  have hb1 := hp.2.1
  have hb2 := hp.2.2.1
  have hb1' := hp'.2.1
  have hb2' := hp'.2.2.1
  obtain ⟨s, hs⟩ := exists_optW (b := b) hJ β (x := x) (by omega)
  have hs1 := hs.2.1
  have hs2 := hs.2.2.1
  -- push `s` above `p`
  have h1 := pathVal_min_max hA hp.1.1 hs.1.1
  have hlo := path_min hp.1.1 hs.1.1
  have hup := path_max hp.1.1 hs.1.1
  rw [min_eq_left hx0] at hlo
  rw [max_eq_right hx0] at hup
  have h2 := val_le_gain (b := b) (β := β) hJ hlo (by omega) (by omega)
  have h3 := weight_min_max β (p k) (s k)
  have h4 := optW_val hp
  have h5 := optW_val hs
  -- and the result below `p'`
  have g1 := pathVal_min_max hA hup hp'.1.1
  have hlo' := path_min hup hp'.1.1
  have hup' := path_max hup hp'.1.1
  rw [min_eq_left hx1] at hlo'
  rw [max_eq_right hx1] at hup'
  have g2 := val_le_gain (b := b) (β := β) hJ hup' (by omega) (by omega)
  have g3 := weight_min_max β (max (p k) (s k)) (p' k)
  have g4 := optW_val hp'
  refine ⟨fun t => min (max (p t) (s t)) (p' t), optW_of_ge hJ hlo' ?_ ?_ ?_, fun t ht => ?_⟩
  · omega
  · omega
  · linarith
  · have := hpp t ht
    change p t ≤ min (max (p t) (s t)) (p' t) ∧ min (max (p t) (s t)) (p' t) ≤ p' t
    omega

end RangeLIS.Corridor.Cert
