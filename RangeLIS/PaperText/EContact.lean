import RangeLIS.PaperText.EMaxima

/-!
# `E*.lean`, part 7: slack and contact, `eq:contact`, `lem:contact` (a section of an earlier version of the text, "Slack and contact")

Proved directly, as in the text. The library has the same facts for its own rows and columns: `Meet.wins_iff`, `Meet.valley`, `Meet.sits_convex`, `Meet.sits_swap`, `Meet.ends_up`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

/-- `f_s(z) = g(z) - σ(s,z)` -/
noncomputable def f (F : Frame) (ω : ℤ → ℤ) (σ : ℤ → ℤ → ℤ) (s z : ℤ) : ℤ := F.g ω σ z - σ s z

/-- `h(s) = min_{z ≥ a(s)} f_s(z)` (`h_least`) -/
noncomputable def h (F : Frame) (ω : ℤ → ℤ) (σ : ℤ → ℤ → ℤ) (s : ℤ) : ℤ := sInf {v | ∃ z, F.Feas s z ∧ v = f F ω σ s z}

/-- the contact `I(s) = {z ≥ a(s) : f_s(z) = h(s)}` -/
def I (F : Frame) (ω : ℤ → ℤ) (σ : ℤ → ℤ → ℤ) (s : ℤ) : Set ℤ := {z | F.Feas s z ∧ f F ω σ s z = h F ω σ s}

/-- the slack `e(s) = h(s) - ω(s)` -/
noncomputable def e (F : Frame) (ω : ℤ → ℤ) (σ : ℤ → ℤ → ℤ) (s : ℤ) : ℤ := h F ω σ s - ω s

/-- the ends `i₀(s)`, `i₁(s)` of the contact -/
noncomputable def i₀ (F : Frame) (ω : ℤ → ℤ) (σ : ℤ → ℤ → ℤ) (s : ℤ) : ℤ := sInf (I F ω σ s)
noncomputable def i₁ (F : Frame) (ω : ℤ → ℤ) (σ : ℤ → ℤ → ℤ) (s : ℤ) : ℤ := sSup (I F ω σ s)

variable {F : Frame} {ω : ℤ → ℤ} {σ : ℤ → ℤ → ℤ} {s s' z z' y y' : ℤ}

/-- `ω(s) ≤ f_s(z)` -/
theorem weight_le_f (hf : F.Feas s z) : ω s ≤ f F ω σ s z := by
  have := Frame.le_g (ω := ω) (σ := σ) hf
  unfold f; omega

/-- `h(s)` is the minimum. -/
theorem h_least (hfull : F.Full) (hs : F.Row s) : IsLeast {v | ∃ z, F.Feas s z ∧ v = f F ω σ s z} (h F ω σ s) := by
  have b : BddBelow {v | ∃ z, F.Feas s z ∧ v = f F ω σ s z} := ⟨ω s, by rintro v ⟨z, hz, rfl⟩; exact weight_le_f hz⟩
  obtain ⟨z, hz⟩ := hfull.1 s hs
  exact ⟨Int.csInf_mem ⟨_, z, hz, rfl⟩ b, fun v hv => csInf_le b hv⟩

theorem h_le (hfull : F.Full) (hf : F.Feas s z) : h F ω σ s ≤ f F ω σ s z := (h_least hfull hf.1).2 ⟨z, hf, rfl⟩

theorem weight_le_h (hfull : F.Full) (hs : F.Row s) : ω s ≤ h F ω σ s := by
  obtain ⟨z, hz, e⟩ := (h_least (ω := ω) (σ := σ) hfull hs).1
  rw [e]; exact weight_le_f hz

theorem mem_I_iff (hfull : F.Full) : z ∈ I F ω σ s ↔ F.Feas s z ∧ f F ω σ s z ≤ h F ω σ s :=
  ⟨fun m => ⟨m.1, m.2.le⟩, fun m => ⟨m.1, le_antisymm m.2 (h_le hfull m.1)⟩⟩

theorem I_nonempty (hfull : F.Full) (hs : F.Row s) : (I F ω σ s).Nonempty := by
  obtain ⟨z, hz, e⟩ := (h_least (ω := ω) (σ := σ) hfull hs).1
  exact ⟨z, hz, e.symm⟩

/-- "`h(s)` is the largest weight that row `s` could have without changing `g`": a weight `w` satisfies `w + σ(s,z) ≤ g(z)` at all its columns if and only if `w ≤ h(s)`. -/
theorem h_largest (hfull : F.Full) (hs : F.Row s) (w : ℤ) : (∀ z, F.Feas s z → w + σ s z ≤ F.g ω σ z) ↔ w ≤ h F ω σ s := by
  constructor
  · intro a
    obtain ⟨z, hz, e⟩ := (h_least (ω := ω) (σ := σ) hfull hs).1
    have := a z hz
    rw [e]; unfold f; omega
  · intro a z hz
    have := h_le (ω := ω) (σ := σ) hfull hz
    unfold f at this; omega

/-- **`eq:contact`**: "The row is best at `z` if and only if `e(s) = 0` and `z ∈ I(s)`", and `e(s) ≥ 0`. Difference: none. -/
theorem eq_contact (hfull : F.Full) (hs : F.Row s) (z : ℤ) : 0 ≤ e F ω σ s ∧ (F.Best ω σ s z ↔ e F ω σ s = 0 ∧ z ∈ I F ω σ s) := by
  have w := weight_le_h (ω := ω) (σ := σ) hfull hs
  refine ⟨by unfold e; omega, ⟨fun b => ?_, fun ⟨e0, m⟩ => ?_⟩⟩
  · have g := b.g_eq
    have l := h_le (ω := ω) (σ := σ) hfull b.1
    have : f F ω σ s z = ω s := by unfold f; omega
    exact ⟨by unfold e; omega, b.1, by omega⟩
  · refine Frame.best_iff.2 ⟨m.1, ?_⟩
    have := m.2
    unfold e at e0; unfold f at this; omega

/-! ### `lem:contact` -/

/-- **`lem:contact`** (a), first sentence: "For each number `τ` the columns `z ≥ a(s)` with `f_s(z) ≤ τ` form an interval." -/
theorem valley (hF : F.Mono) (hσ : F.Crossing σ) (s τ : ℤ) : {z | F.Feas s z ∧ f F ω σ s z ≤ τ}.OrdConnected := by
  refine ⟨?_⟩
  rintro z₁ ⟨f1, t1⟩ z₂ ⟨f2, t2⟩ z ⟨l1, l2⟩
  have hz : F.Col z := ⟨f1.2.1.1.trans l1, l2.trans f2.2.1.2⟩
  have hf : F.Feas s z := f1.later l1 hz
  refine ⟨hf, ?_⟩
  obtain ⟨r, hr⟩ := Frame.exists_best ⟨s, hf⟩ ω σ
  have g := hr.g_eq
  rcases le_total r s with c | c
  · have fr := f1.down hF hr.1.1 c
    have d := hσ.drop c l1 fr f1 hz
    have := Frame.le_g (ω := ω) (σ := σ) fr
    unfold f at t1 ⊢; omega
  · have fr := hr.1.later l2 f2.2.1
    have d := hσ.drop c l2 hf hr.1 f2.2.1
    have := Frame.le_g (ω := ω) (σ := σ) fr
    unfold f at t2 ⊢; omega

/-- "So `f_s` falls and then rises, not strictly": left of an element of the contact it does not increase, right of it it does not decrease. -/
theorem f_rises (hF : F.Mono) (hσ : F.Crossing σ) (hfull : F.Full) (hy : y ∈ I F ω σ s) (h1 : y ≤ z) (h2 : z ≤ z') (hz' : F.Col z') : f F ω σ s z ≤ f F ω σ s z' :=
  ((valley hF hσ s (f F ω σ s z')).out ⟨hy.1, hy.2.trans_le (h_le hfull (hy.1.later (h1.trans h2) hz'))⟩ ⟨hy.1.later (h1.trans h2) hz', le_rfl⟩ ⟨h1, h2⟩).2

theorem f_falls (hF : F.Mono) (hσ : F.Crossing σ) (hfull : F.Full) (hy : y ∈ I F ω σ s) (hz : F.Feas s z) (h1 : z ≤ z') (h2 : z' ≤ y) : f F ω σ s z' ≤ f F ω σ s z :=
  ((valley hF hσ s (f F ω σ s z)).out ⟨hz, le_rfl⟩ ⟨hy.1, hy.2.trans_le (h_le hfull hz)⟩ ⟨h1, h2⟩).2

theorem i₀_least (hfull : F.Full) (hs : F.Row s) : IsLeast (I F ω σ s) (i₀ F ω σ s) := by
  have b : BddBelow (I F ω σ s) := ⟨F.c₀, fun z hz => hz.1.2.1.1⟩
  exact ⟨Int.csInf_mem (I_nonempty hfull hs) b, fun z hz => csInf_le b hz⟩

theorem i₁_greatest (hfull : F.Full) (hs : F.Row s) : IsGreatest (I F ω σ s) (i₁ F ω σ s) := by
  have b : BddAbove (I F ω σ s) := ⟨F.c₁, fun z hz => hz.1.2.1.2⟩
  exact ⟨Int.csSup_mem (I_nonempty hfull hs) b, fun z hz => le_csSup b hz⟩

theorem mem_I (hF : F.Mono) (hσ : F.Crossing σ) (hfull : F.Full) (hs : F.Row s) : z ∈ I F ω σ s ↔ i₀ F ω σ s ≤ z ∧ z ≤ i₁ F ω σ s := by
  refine ⟨fun m => ⟨(i₀_least hfull hs).2 m, (i₁_greatest hfull hs).2 m⟩, fun m => ?_⟩
  have a := (mem_I_iff hfull).1 (i₀_least (ω := ω) (σ := σ) hfull hs).1
  have b := (mem_I_iff hfull).1 (i₁_greatest (ω := ω) (σ := σ) hfull hs).1
  exact (mem_I_iff hfull).2 ((valley hF hσ s _).out a b m)

/-- **`lem:contact`** (a): "For each number `τ` the columns `z ≥ a(s)` with `f_s(z) ≤ τ` form an interval. So `f_s` falls and then rises, not strictly, and `I(s)` is an interval
`[i₀(s), i₁(s)]`", not empty. Difference: none. -/
theorem _root_.RangeLIS.PaperText.lem_contact_a (hF : F.Mono) (hfull : F.Full) (hσ : F.Crossing σ) (hs : F.Row s) :
    (∀ τ, {z | F.Feas s z ∧ f F ω σ s z ≤ τ}.OrdConnected) ∧
    (∀ z z', F.Feas s z → F.Feas s z' → z ≤ z' → (z' ≤ i₁ F ω σ s → f F ω σ s z' ≤ f F ω σ s z) ∧ (i₀ F ω σ s ≤ z → f F ω σ s z ≤ f F ω σ s z')) ∧
    i₀ F ω σ s ≤ i₁ F ω σ s ∧ I F ω σ s = Set.Icc (i₀ F ω σ s) (i₁ F ω σ s) :=
  ⟨valley hF hσ s, fun _ _ hz hz' l => ⟨fun l' => f_falls hF hσ hfull (i₁_greatest hfull hs).1 hz l l', fun l' => f_rises hF hσ hfull (i₀_least hfull hs).1 l' l hz'.2.1⟩,
    (i₀_least hfull hs).2 (i₁_greatest hfull hs).1, Set.ext fun _ => mem_I hF hσ hfull hs⟩

/-- **`lem:contact`** (b): "Let `s < s'`, `y ∈ I(s)`, `y' ∈ I(s')` and `y' < y`. Then `y' ∈ I(s)`, `y ∈ I(s')` and `σ(s,y') + σ(s',y) = σ(s,y) + σ(s',y')`." Difference: none. -/
theorem _root_.RangeLIS.PaperText.lem_contact_b (hfull : F.Full) (hσ : F.Crossing σ) (hss : s < s') (hy : y ∈ I F ω σ s) (hy' : y' ∈ I F ω σ s') (hyy : y' < y) :
    y' ∈ I F ω σ s ∧ y ∈ I F ω σ s' ∧ σ s y' + σ s' y = σ s y + σ s' y' := by
  obtain ⟨f1, f2, c⟩ := hσ s s' y' y hss hyy hy.1 hy'.1
  have a := h_le (ω := ω) (σ := σ) hfull f1
  have b := h_le (ω := ω) (σ := σ) hfull f2
  have h1 := hy.2
  have h2 := hy'.2
  have e1 : f F ω σ s y' = h F ω σ s := by unfold f at *; omega
  have e2 : f F ω σ s' y = h F ω σ s' := by unfold f at *; omega
  exact ⟨⟨f1, e1⟩, ⟨f2, e2⟩, by unfold f at *; omega⟩

/-- **`lem:contact`** (c): "The ends `i₀(s)` and `i₁(s)` do not decrease with `s`." Difference: none. -/
theorem _root_.RangeLIS.PaperText.lem_contact_c (hfull : F.Full) (hσ : F.Crossing σ) (hs : F.Row s) (hs' : F.Row s') (hss : s ≤ s') :
    i₀ F ω σ s ≤ i₀ F ω σ s' ∧ i₁ F ω σ s ≤ i₁ F ω σ s' := by
  rcases hss.eq_or_lt with rfl | hss
  · exact ⟨le_rfl, le_rfl⟩
  have a := i₀_least (ω := ω) (σ := σ) hfull hs
  have a' := i₀_least (ω := ω) (σ := σ) hfull hs'
  have b := i₁_greatest (ω := ω) (σ := σ) hfull hs
  have b' := i₁_greatest (ω := ω) (σ := σ) hfull hs'
  constructor
  · by_contra c
    exact c (a.2 (lem_contact_b hfull hσ hss a.1 a'.1 (not_le.1 c)).1)
  · by_contra c
    exact c (b'.2 (lem_contact_b hfull hσ hss b.1 b'.1 (not_le.1 c)).2.1)

end E
end RangeLIS.PaperText
