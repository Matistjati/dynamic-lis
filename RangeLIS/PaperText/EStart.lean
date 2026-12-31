import RangeLIS.PaperText.EContact

/-!
# `E*.lean`, part 13: `lem:live`, "Start": the minimum of the initial slack over an interval of rows from two columns, and the first witness

In the library: `Meet.cold_exchange`, `Meet.cold_probe`, `Meet.cold_witness`; the counted version is `Sel.coldGood`. Proved here directly, as in the text.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

/-- the frame with the rows of the interval `Z = [x,y]` only. So `g_Z(z) = max {ω(s) + σ(s,z) : s ∈ Z feasible at z}` is `(cut F x y).g`. -/
def cut (F : Frame) (x y : ℤ) : Frame := { F with r₀ := x, r₁ := y }

/-- the bracket `g(z) - g_Z(z)` -/
noncomputable def br (F : Frame) (x y : ℤ) (ω : ℤ → ℤ) (σ : ℤ → ℤ → ℤ) (z : ℤ) : ℤ := F.g ω σ z - (cut F x y).g ω σ z

variable {F : Frame} {ω : ℤ → ℤ} {σ : ℤ → ℤ → ℤ} {x y s z z' : ℤ}

theorem cut_feas (hx : F.r₀ ≤ x) (hy : y ≤ F.r₁) : (cut F x y).Feas s z ↔ F.Feas s z ∧ x ≤ s ∧ s ≤ y :=
  ⟨fun h => ⟨⟨⟨hx.trans h.1.1, h.1.2.trans hy⟩, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

theorem cut_has (hxy : x ≤ y) (h : F.Feas x z) : ∃ s, (cut F x y).Feas s z := ⟨x, ⟨le_rfl, hxy⟩, h.2⟩

theorem br_nonneg (hx : F.r₀ ≤ x) (hy : y ≤ F.r₁) (hxy : x ≤ y) (h : F.Feas x z) : 0 ≤ br F x y ω σ z := by
  obtain ⟨s, hs⟩ := Frame.exists_best (cut_has hxy h) ω σ
  have := Frame.le_g (ω := ω) (σ := σ) ((cut_feas hx hy).1 hs.1).1
  have := hs.g_eq
  unfold br; omega

/-- "By exchanging the two minima we get `min_{s ∈ Z} e(s) = min_{z ≥ a(s₁)} (g(z) - g_Z(z))`." Difference: none. -/
theorem start_exchange (hF : F.Mono) (hfull : F.Full) (hx : F.r₀ ≤ x) (hy : y ≤ F.r₁) (hxy : x ≤ y) :
    ∃ m, IsLeast {v | ∃ s, x ≤ s ∧ s ≤ y ∧ v = e F ω σ s} m ∧ IsLeast {v | ∃ z, F.Feas x z ∧ v = br F x y ω σ z} m := by
  have rx : F.Row x := ⟨hx, hxy.trans hy⟩
  have row : ∀ s, x ≤ s → s ≤ y → F.Row s := fun s a b => ⟨hx.trans a, b.trans hy⟩
  -- each side is at least the other
  have A : ∀ s, x ≤ s → s ≤ y → ∃ z, F.Feas x z ∧ br F x y ω σ z ≤ e F ω σ s := by
    intro s a b
    obtain ⟨z, hz⟩ := I_nonempty (ω := ω) (σ := σ) hfull (row s a b)
    refine ⟨z, hz.1.down hF rx a, ?_⟩
    have := Frame.le_g (ω := ω) (σ := σ) ((cut_feas hx hy).2 ⟨hz.1, a, b⟩)
    have := hz.2
    unfold br e; unfold f at this; omega
  have B : ∀ z, F.Feas x z → ∃ s, (x ≤ s ∧ s ≤ y) ∧ e F ω σ s ≤ br F x y ω σ z := by
    intro z hz
    obtain ⟨s, hs⟩ := Frame.exists_best (cut_has hxy hz) ω σ
    obtain ⟨h1, h2⟩ := (cut_feas hx hy).1 hs.1
    refine ⟨s, h2, ?_⟩
    have := hs.g_eq
    have := h_le (ω := ω) (σ := σ) hfull h1
    unfold br e; unfold f at this; omega
  obtain ⟨s, hs, hm⟩ := Finset.exists_min_image (Finset.Icc x y) (e F ω σ) ⟨x, Finset.mem_Icc.2 ⟨le_rfl, hxy⟩⟩
  have hs := Finset.mem_Icc.1 hs
  have low : ∀ z, F.Feas x z → e F ω σ s ≤ br F x y ω σ z := fun z hz => by
    obtain ⟨t, ht, l⟩ := B z hz
    exact (hm t (Finset.mem_Icc.2 ht)).trans l
  refine ⟨e F ω σ s, ⟨⟨s, hs.1, hs.2, rfl⟩, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro v ⟨t, a, b, rfl⟩; exact hm t (Finset.mem_Icc.2 ⟨a, b⟩)
  · obtain ⟨z, hz, l⟩ := A s hs.1 hs.2
    exact ⟨z, hz, le_antisymm (low z hz) l⟩
  · rintro v ⟨z, hz, rfl⟩; exact low z hz

/-- "Where `λ(z) ∈ Z`, the bracket is `0`." `λ(z) = F.lo ω σ z` is the least best row at `z` among all rows. -/
theorem br_zero (hx : F.r₀ ≤ x) (hy : y ≤ F.r₁) (h : ∃ s, F.Feas s z) (h1 : x ≤ F.lo ω σ z) (h2 : F.lo ω σ z ≤ y) : br F x y ω σ z = 0 := by
  have b := (Frame.lo_least (ω := ω) (σ := σ) h).1
  have c := (cut_feas hx hy).2 ⟨b.1, h1, h2⟩
  have : (cut F x y).Best ω σ (F.lo ω σ z) z := ⟨c, fun r hr => b.2 r ((cut_feas hx hy).1 hr).1⟩
  rw [br, b.g_eq, this.g_eq, sub_self]

/-- "We claim that it does not increase as long as `λ(z) < s₁`": the claim for `z < z'` with `λ(z') < s₁`. -/
theorem br_falls (hF : F.Mono) (hσ : F.Crossing σ) (hx : F.r₀ ≤ x) (hy : y ≤ F.r₁) (hxy : x ≤ y) (hz : F.Feas x z) (hzz : z ≤ z') (hz' : F.Col z')
    (h : F.lo ω σ z' < x) : br F x y ω σ z' ≤ br F x y ω σ z := by
  obtain ⟨s, hs⟩ := Frame.exists_best (cut_has hxy hz) ω σ
  obtain ⟨f1, l1, l2⟩ := (cut_feas hx hy).1 hs.1
  have b := (Frame.lo_least (ω := ω) (σ := σ) ⟨x, hz.later hzz hz'⟩).1
  have fr : F.Feas (F.lo ω σ z') z := f1.down hF b.1.1 (h.le.trans l1)
  have d := hσ.drop (h.le.trans l1) hzz fr f1 hz'
  have a1 := Frame.le_g (ω := ω) (σ := σ) fr
  have a2 := Frame.le_g (ω := ω) (σ := σ) ((cut_feas hx hy).2 ⟨f1.later hzz hz', l1, l2⟩)
  have a3 := hs.g_eq
  have a4 := b.g_eq
  unfold br; omega

/-- "… and that it does not decrease once `λ(z) > s₂`": the claim for `z < z'` with `λ(z) > s₂`. -/
theorem br_rises (hF : F.Mono) (hσ : F.Crossing σ) (hx : F.r₀ ≤ x) (hy : y ≤ F.r₁) (hxy : x ≤ y) (hz : F.Feas x z) (hzz : z ≤ z') (hz' : F.Col z')
    (h : y < F.lo ω σ z) : br F x y ω σ z ≤ br F x y ω σ z' := by
  obtain ⟨s, hs⟩ := Frame.exists_best (cut_has hxy (hz.later hzz hz')) ω σ
  obtain ⟨f1, l1, l2⟩ := (cut_feas hx hy).1 hs.1
  have b := (Frame.lo_least (ω := ω) (σ := σ) ⟨x, hz⟩).1
  have fs : F.Feas s z := b.1.down hF f1.1 (l2.trans h.le)
  have d := hσ.drop (l2.trans h.le) hzz fs b.1 hz'
  have a1 := Frame.le_g (ω := ω) (σ := σ) (b.1.later hzz hz')
  have a2 := Frame.le_g (ω := ω) (σ := σ) ((cut_feas hx hy).2 ⟨fs, l1, l2⟩)
  have a3 := hs.g_eq
  have a4 := b.g_eq
  unfold br; omega

/-- **"So one looks at two columns."** "Let `z*` be the first column `z ≥ a(s₁)` with `λ(z) ≥ s₁`. If there is none, the minimum is attained at the last column. Otherwise the least value before `z*` is
that at `z*-1`, if this column is at least `a(s₁)`. The least value from `z*` on is that at `z*`." Difference: none. -/
theorem _root_.RangeLIS.PaperText.lem_live_start (hF : F.Mono) (hfull : F.Full) (hσ : F.Crossing σ) (hx : F.r₀ ≤ x) (hy : y ≤ F.r₁) (hxy : x ≤ y) :
    ((∀ z, F.Feas x z → F.lo ω σ z < x) → ∀ z, F.Feas x z → br F x y ω σ F.c₁ ≤ br F x y ω σ z) ∧
    ∀ zs, IsLeast {z | F.Feas x z ∧ x ≤ F.lo ω σ z} zs → ∀ z, F.Feas x z →
      (z < zs → F.Feas x (zs - 1) ∧ br F x y ω σ (zs - 1) ≤ br F x y ω σ z) ∧ (zs ≤ z → br F x y ω σ zs ≤ br F x y ω σ z) := by
  constructor
  · intro none z hz
    have c : F.Col F.c₁ := ⟨hz.2.1.1.trans hz.2.1.2, le_rfl⟩
    exact br_falls hF hσ hx hy hxy hz hz.2.1.2 c (none _ (hz.later hz.2.1.2 c))
  · rintro zs ⟨⟨f1, l1⟩, least⟩ z hz
    refine ⟨fun l => ?_, fun l => ?_⟩
    · have c : F.Col (zs - 1) := ⟨by have := hz.2.1.1; omega, by have := f1.2.1.2; omega⟩
      have fz := hz.later (z' := zs - 1) (by omega) c
      refine ⟨fz, br_falls hF hσ hx hy hxy hz (by omega) c ?_⟩
      by_contra n
      have := least ⟨fz, not_lt.1 n⟩
      omega
    · rcases le_or_gt (F.lo ω σ zs) y with c | c
      · rw [br_zero hx hy ⟨x, f1⟩ l1 c]; exact br_nonneg hx hy hxy hz
      · exact br_rises hF hσ hx hy hxy f1 l hz.2.1 c

/-- "For `Z = {s}` the same search finds an element of `I(s)`": the bracket is `f_s(z) - ω(s)`, so a column where it is least is in the contact. "And a binary search finds the least one, which is the
initial witness. By `lem:contact` (c) the initial witnesses do not decrease." -/
theorem first_witness (hfull : F.Full) (hσ : F.Crossing σ) : (∀ s, F.Row s → ∀ z, F.Feas s z → br F s s ω σ z = f F ω σ s z - ω s) ∧
    (∀ s, F.Row s → i₀ F ω σ s ∈ I F ω σ s) ∧ ∀ s s', F.Row s → F.Row s' → s ≤ s' → i₀ F ω σ s ≤ i₀ F ω σ s' := by
  refine ⟨fun s hs z hz => ?_, fun s hs => (i₀_least hfull hs).1, fun s s' hs hs' l => (lem_contact_c hfull hσ hs hs' l).1⟩
  have c : (cut F s s).Best ω σ s z := ⟨(cut_feas hs.1 hs.2).2 ⟨hz, le_rfl, le_rfl⟩, fun r hr => by
    obtain ⟨_, a, b⟩ := (cut_feas hs.1 hs.2).1 hr
    rw [le_antisymm b a]⟩
  have := c.g_eq
  unfold br f; omega

end E
end RangeLIS.PaperText
