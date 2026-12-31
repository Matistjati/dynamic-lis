import RangeLIS.PaperText.EMeeting

/-!
# `E*.lean`, part 9: one change of scores or weights (a section of an earlier version of the text, "A change"): `eq:fchange`, `eq:newcontact`, `eq:drops`, and "no row is in both"

A change has a lower state `(ωd,σd)` and a higher state `(ωu,σu)`. In an increase the lower one is the old state, in a decrease the new one. The table `eq:drops` has the same rows in both
cases if it is written for the two states: `h↑(s) = h↓(s) - 1` is about the contact in the lower state, `h↑(s) = h↓(s) + 1` about the contact in the higher one. So everything is proved once.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

/-- A change, with the ends `κ₀ s`, `κ₁ s` of the columns at which row `s` of the patch changes: any functions with the properties of `lem:ends` (`RowEnds`), so the numbers of `eq:ends` (`rowEnds_c`)
or clipped ones (`RowEnds.clip`). "If the weights change, the patch is empty, and we take `c₁(s) < c₀(s)` greater than all columns." -/
inductive RaiseC (F : Frame) (ωd : ℤ → ℤ) (σd : ℤ → ℤ → ℤ) (ωu : ℤ → ℤ) (σu : ℤ → ℤ → ℤ) (κ₀ κ₁ : ℤ → ℤ) : Prop
  | scores : F.ByPatch σu σd → ωu = ωd → RowEnds F σu σd κ₀ κ₁ → RaiseC F ωd σd ωu σu κ₀ κ₁
  | weights (x y : ℤ) : F.Crossing σd → σu = σd → (∀ s, ωu s = ωd s + if x ≤ s ∧ s ≤ y then 1 else 0) → κ₀ = (fun _ => F.c₁ + 2) → κ₁ = (fun _ => F.c₁ + 1) →
      RaiseC F ωd σd ωu σu κ₀ κ₁

variable {F : Frame} {ωd ωu : ℤ → ℤ} {σd σu : ℤ → ℤ → ℤ} {κ₀ κ₁ : ℤ → ℤ} {s s' z y y₁ y₂ : ℤ}

theorem RaiseC.raise (h : RaiseC F ωd σd ωu σu κ₀ κ₁) : ∃ ρ₀ ρ₁, Raise F ωd σd ωu σu ρ₀ ρ₁ := by
  cases h with
  | scores hp e _ => exact ⟨_, _, .scores hp e (colEnds_exact hp)⟩
  | weights x y c e hw _ _ => exact ⟨_, _, .weights x y c e hw rfl rfl⟩

theorem RaiseC.crossDn (h : RaiseC F ωd σd ωu σu κ₀ κ₁) : F.Crossing σd := by obtain ⟨_, _, r⟩ := h.raise; exact r.crossDn
theorem RaiseC.crossUp (h : RaiseC F ωd σd ωu σu κ₀ κ₁) : F.Crossing σu := by obtain ⟨_, _, r⟩ := h.raise; exact r.crossUp

theorem RaiseC.anti (h : RaiseC F ωd σd ωu σu κ₀ κ₁) (r : F.Row s) (r' : F.Row s') (hs : s ≤ s') : κ₀ s' ≤ κ₀ s ∧ κ₁ s' ≤ κ₁ s := by
  cases h with
  | scores _ _ he => exact he.anti s s' r r' hs
  | weights _ _ _ _ _ e0 e1 => rw [e0, e1]; exact ⟨le_rfl, le_rfl⟩

theorem RaiseC.pred (h : RaiseC F ωd σd ωu σu κ₀ κ₁) (hs : F.Row s) : κ₀ s - 1 ≤ κ₁ s := by
  cases h with
  | scores _ _ he => exact he.pred hs
  | weights _ _ _ _ _ e0 e1 => rw [e0, e1]; change F.c₁ + 2 - 1 ≤ F.c₁ + 1; omega

/-- the score of row `s` grows at the columns of `A_s = [κ₀ s, κ₁ s]` -/
theorem RaiseC.score (h : RaiseC F ωd σd ωu σu κ₀ κ₁) (hf : F.Feas s z) : σu s z = σd s z + if κ₀ s ≤ z ∧ z ≤ κ₁ s then 1 else 0 := by
  classical
  cases h with
  | scores hp _ he =>
    have u := hp.up_eq hf
    simp only [he.iff hf.1 z] at u
    exact u
  | weights _ _ _ e _ e0 e1 =>
    have := hf.2.1.2
    rw [e, e0, e1, ite_eq_right (by beta_reduce; omega), add_zero]

/-- the columns at which the maximum changes, for a frame in which every column has a feasible row -/
theorem mem_J (hfull : F.Full) : z ∈ J F ωd σd ωu σu ↔ F.Col z ∧ F.g ωu σu z ≠ F.g ωd σd z := ⟨fun m => ⟨J_col m, m.2⟩, fun m => ⟨hfull.has m.1, m.2⟩⟩

open Classical in
theorem RaiseC.g_eq (h : RaiseC F ωd σd ωu σu κ₀ κ₁) (hfull : F.Full) (hz : F.Col z) : F.g ωu σu z = F.g ωd σd z + if z ∈ J F ωd σd ωu σu then 1 else 0 := by
  obtain ⟨_, _, r⟩ := h.raise
  have u := r.unit (hfull.has hz)
  have m := mem_J (ωd := ωd) (σd := σd) (ωu := ωu) (σu := σu) (z := z) hfull
  split_ifs with c
  · have := (m.1 c).2; omega
  · by_contra n
    exact c (m.2 ⟨hz, by omega⟩)

open Classical in
/-- **`eq:fchange`**: `f'_s(z) - f_s(z) = τ (1_J(z) - [c₀(s) ≤ z ≤ c₁(s)])`. Here `f↑ - f↓`; so the difference is this for `τ = 1` and its negative for `τ = -1`. Difference: none. -/
theorem eq_fchange (h : RaiseC F ωd σd ωu σu κ₀ κ₁) (hfull : F.Full) (hf : F.Feas s z) :
    f F ωu σu s z - f F ωd σd s z = (if z ∈ J F ωd σd ωu σu then 1 else 0) - if κ₀ s ≤ z ∧ z ≤ κ₁ s then 1 else 0 := by
  have a := h.g_eq hfull hf.2.1
  have b := h.score hf
  unfold f; omega

/-- `J` is an interval. -/
theorem J_convex (h : RaiseC F ωd σd ωu σu κ₀ κ₁) : (J F ωd σd ωu σu).OrdConnected := by obtain ⟨_, _, r⟩ := h.raise; exact (lem_change r).2.2.2

/-! ### `eq:newcontact` -/

/-- "On each of them `f'_s` is smallest at the column nearest to `u(s)`, because `f_s` does not increase before `u(s)` and does not decrease behind it": on an interval `[k₀,k₁]` of
columns of the row, on which `f'` and `f` differ by a constant `δ`. -/
theorem nearest_least {ω ω' : ℤ → ℤ} {σ σ' : ℤ → ℤ → ℤ} (hF : F.Mono) (hfull : F.Full) (hσ : F.Crossing σ) {u k₀ k₁ δ : ℤ} (hu : u ∈ I F ω σ s) (hk : k₀ ≤ k₁)
    (h0 : F.Feas s k₀) (h1 : F.Col k₁) (hδ : ∀ z, k₀ ≤ z → z ≤ k₁ → f F ω' σ' s z = f F ω σ s z + δ) :
    ∀ z, k₀ ≤ z → z ≤ k₁ → f F ω' σ' s (min (max u k₀) k₁) ≤ f F ω' σ' s z := by
  intro z z0 z1
  have hz : F.Col z := ⟨h0.2.1.1.trans z0, z1.trans h1.2⟩
  rw [hδ z z0 z1, hδ _ (by omega) (by omega)]
  refine add_le_add_left ?_ _
  rcases le_total u k₀ with c | c
  · have : min (max u k₀) k₁ = k₀ := by omega
    rw [this]; exact f_rises hF hσ hfull hu c z0 hz
  rcases le_total k₁ u with d | d
  · have : min (max u k₀) k₁ = k₁ := by omega
    rw [this]; exact f_falls hF hσ hfull hu (h0.later z0 hz) z1 d
  · have : min (max u k₀) k₁ = u := by omega
    rw [this, hu.2]; exact h_le hfull (h0.later z0 hz)

/-- **`eq:newcontact`**: "one of at most five columns is in `I'(s)`": the columns of the row are cut into at most five intervals, given by the ends of `J = [j₀,j₁]` and of `A_s = [k₀,k₁]`
(empty ones are written with `j₁ = j₀ - 1`), and one of the columns nearest to `u` in these intervals is in the new contact. Difference: none. The list depends on six numbers only. -/
theorem eq_newcontact : ∃ cand : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → List ℤ, (∀ u a b j₀ j₁ k₀ k₁, (cand u a b j₀ j₁ k₀ k₁).length ≤ 5) ∧
    ∀ (F : Frame) (ω ω' : ℤ → ℤ) (σ σ' : ℤ → ℤ → ℤ) (s u τ j₀ j₁ k₀ k₁ : ℤ), F.Mono → F.Full → F.Crossing σ → F.Row s → u ∈ I F ω σ s → j₀ ≤ j₁ + 1 → k₀ ≤ k₁ + 1 →
      (∀ z, F.Feas s z → f F ω' σ' s z - f F ω σ s z = τ * ((if j₀ ≤ z ∧ z ≤ j₁ then 1 else 0) - if k₀ ≤ z ∧ z ≤ k₁ then 1 else 0)) →
      ∃ y ∈ cand u (max (F.a s) F.c₀) F.c₁ j₀ j₁ k₀ k₁, y ∈ I F ω' σ' s := by
  -- the four cuts in order
  let q₁ : ℤ → ℤ → ℤ → ℤ → ℤ := fun j₀ _ k₀ _ => min j₀ k₀
  let q₂ : ℤ → ℤ → ℤ → ℤ → ℤ := fun j₀ j₁ k₀ k₁ => min (max j₀ k₀) (min (j₁ + 1) (k₁ + 1))
  let q₃ : ℤ → ℤ → ℤ → ℤ → ℤ := fun j₀ j₁ k₀ k₁ => max (max j₀ k₀) (min (j₁ + 1) (k₁ + 1))
  let q₄ : ℤ → ℤ → ℤ → ℤ → ℤ := fun _ j₁ _ k₁ => max (j₁ + 1) (k₁ + 1)
  let cl : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ := fun u a b x y => min (max u (max a x)) (min b y)
  refine ⟨fun u a b j₀ j₁ k₀ k₁ => [cl u a b a (q₁ j₀ j₁ k₀ k₁ - 1), cl u a b (q₁ j₀ j₁ k₀ k₁) (q₂ j₀ j₁ k₀ k₁ - 1), cl u a b (q₂ j₀ j₁ k₀ k₁) (q₃ j₀ j₁ k₀ k₁ - 1),
    cl u a b (q₃ j₀ j₁ k₀ k₁) (q₄ j₀ j₁ k₀ k₁ - 1), cl u a b (q₄ j₀ j₁ k₀ k₁) b], fun _ _ _ _ _ _ _ => le_rfl, ?_⟩
  intro F ω ω' σ σ' s u τ j₀ j₁ k₀ k₁ hF hfull hσ hs hu hj hk hd
  obtain ⟨y, hy⟩ := I_nonempty (ω := ω') (σ := σ') hfull hs
  have ya : max (F.a s) F.c₀ ≤ y := max_le hy.1.2.2 hy.1.2.1.1
  have yb := hy.1.2.1.2
  -- if `y` lies in the piece `[x, x']`, its nearest column is in the new contact
  have key : ∀ x x', x ≤ y → y ≤ x' →
      (∀ z, x ≤ z → z ≤ x' → ((j₀ ≤ z ∧ z ≤ j₁) ↔ (j₀ ≤ y ∧ y ≤ j₁)) ∧ ((k₀ ≤ z ∧ z ≤ k₁) ↔ (k₀ ≤ y ∧ y ≤ k₁))) →
      cl u (max (F.a s) F.c₀) F.c₁ x x' ∈ I F ω' σ' s := by
    intro x x' x1 x2 same
    have g0 : F.Feas s (max (max (F.a s) F.c₀) x) := ⟨hs, ⟨by omega, by omega⟩, by omega⟩
    have g1 : F.Col (min F.c₁ x') := ⟨by omega, by omega⟩
    have n := nearest_least (ω' := ω') (σ' := σ') hF hfull hσ (k₀ := max (max (F.a s) F.c₀) x) (k₁ := min F.c₁ x')
      (δ := τ * ((if j₀ ≤ y ∧ y ≤ j₁ then 1 else 0) - if k₀ ≤ y ∧ y ≤ k₁ then 1 else 0)) hu (by omega) g0 g1 (fun z z1 z2 => by
        have hz : F.Feas s z := ⟨hs, ⟨by omega, by omega⟩, by omega⟩
        have := hd z hz
        have sm := same z (by omega) (by omega)
        simp only [sm.1, sm.2] at this
        omega) y (by omega) (by omega)
    exact (mem_I_iff hfull).2 ⟨⟨hs, ⟨by simp only [cl]; omega, by simp only [cl]; omega⟩, by simp only [cl]; omega⟩, n.trans hy.2.le⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  rcases lt_or_ge y (q₁ j₀ j₁ k₀ k₁) with c1 | c1
  · exact Or.inl (key _ _ ya (by omega) (by simp only [q₁] at c1 ⊢; intro z z1 z2; omega))
  rcases lt_or_ge y (q₂ j₀ j₁ k₀ k₁) with c2 | c2
  · exact Or.inr (Or.inl (key _ _ c1 (by omega) (by simp only [q₁, q₂] at c1 c2 ⊢; intro z z1 z2; omega)))
  rcases lt_or_ge y (q₃ j₀ j₁ k₀ k₁) with c3 | c3
  · exact Or.inr (Or.inr (Or.inl (key _ _ c2 (by omega) (by simp only [q₂, q₃] at c2 c3 ⊢; intro z z1 z2; omega))))
  rcases lt_or_ge y (q₄ j₀ j₁ k₀ k₁) with c4 | c4
  · exact Or.inr (Or.inr (Or.inr (Or.inl (key _ _ c3 (by omega) (by simp only [q₃, q₄] at c3 c4 ⊢; intro z z1 z2; omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (key _ _ c4 yb (by simp only [q₄] at c4 ⊢; intro z z1 z2; omega)))))

end E
end RangeLIS.PaperText
