import RangeLIS.PaperText.EClip
import RangeLIS.PaperText.EMaxima

/-!
# `E*.lean`, part 6: `lem:change` (a section of an earlier version of the text, "Patches")

The two kinds of change are the two constructors of `Raise`. Nothing of the library is used; the library has the same facts as `Meet.gain_low`, `Meet.gain_high`, `Meet.gain_ends`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

/-- **The two kinds of change.** `(ωd,σd)` is the lower state, `(ωu,σu)` the higher one. "Let the scores change by a patch `A`, or let the weights of the rows in an interval `[r₀,r₁]` change by one;
then let `r₀(z) = r₀` and `r₁(z) = r₁` for all `z`." `ρ₀`, `ρ₁` are the functions `r₀(z)`, `r₁(z)`; for a patch they are any functions with the properties of `lem:ends` (`ColEnds`), so those of
`eq:ends` (`colEnds_exact`) or clipped ones (`ColEnds.clip`). -/
inductive Raise (F : Frame) (ωd : ℤ → ℤ) (σd : ℤ → ℤ → ℤ) (ωu : ℤ → ℤ) (σu : ℤ → ℤ → ℤ) (ρ₀ ρ₁ : ℤ → ℤ) : Prop
  | scores : F.ByPatch σu σd → ωu = ωd → ColEnds F σu σd ρ₀ ρ₁ → Raise F ωd σd ωu σu ρ₀ ρ₁
  | weights (x y : ℤ) : F.Crossing σd → σu = σd → (∀ s, ωu s = ωd s + if x ≤ s ∧ s ≤ y then 1 else 0) → ρ₀ = (fun _ => x) → ρ₁ = (fun _ => y) → Raise F ωd σd ωu σu ρ₀ ρ₁

/-- "`J` the set of the columns with `g↑(z) ≠ g↓(z)`": of the columns that have a feasible row, so that there is a maximum. -/
def J (F : Frame) (ωd : ℤ → ℤ) (σd : ℤ → ℤ → ℤ) (ωu : ℤ → ℤ) (σu : ℤ → ℤ → ℤ) : Set ℤ := {z | (∃ s, F.Feas s z) ∧ F.g ωu σu z ≠ F.g ωd σd z}

theorem Frame.ByPatch.up_eq {F : Frame} {up dn : ℤ → ℤ → ℤ} (h : F.ByPatch up dn) {s z : ℤ} (hf : F.Feas s z) [Decidable (F.patch up dn s z)] :
    up s z = dn s z + if F.patch up dn s z then 1 else 0 := by
  have d := h.diff s z hf
  split_ifs with c
  · have := c.2
    omega
  · have : ¬ dn s z < up s z := fun l => c ⟨hf, l⟩
    omega

variable {F : Frame} {ωd ωu : ℤ → ℤ} {σd σu : ℤ → ℤ → ℤ} {ρ₀ ρ₁ : ℤ → ℤ}

/-- a row gains at `z` if and only if it is in `[r₀(z), r₁(z)]` -/
theorem Raise.val (h : Raise F ωd σd ωu σu ρ₀ ρ₁) {s z : ℤ} (hf : F.Feas s z) : ωu s + σu s z = ωd s + σd s z + if ρ₀ z ≤ s ∧ s ≤ ρ₁ z then 1 else 0 := by
  classical
  cases h with
  | scores hp e he =>
    have u := hp.up_eq hf
    simp only [he.mem z hf.2.1 s] at u
    rw [e, u]; ring
  | weights x y _ e hw e0 e1 => rw [e, hw s, e0, e1]; ring

theorem Raise.crossDn (h : Raise F ωd σd ωu σu ρ₀ ρ₁) : F.Crossing σd := by
  cases h with
  | scores hp _ _ => exact hp.crossDn
  | weights _ _ c _ _ _ _ => exact c

theorem Raise.crossUp (h : Raise F ωd σd ωu σu ρ₀ ρ₁) : F.Crossing σu := by
  cases h with
  | scores hp _ _ => exact hp.crossUp
  | weights _ _ c e _ _ _ => exact e ▸ c

theorem Raise.anti (h : Raise F ωd σd ωu σu ρ₀ ρ₁) {z z' : ℤ} (hc : F.Col z) (hc' : F.Col z') (hz : z ≤ z') : ρ₀ z' ≤ ρ₀ z ∧ ρ₁ z' ≤ ρ₁ z := by
  cases h with
  | scores _ _ he => exact he.anti z z' hc hc' hz
  | weights _ _ _ _ _ e0 e1 => rw [e0, e1]; exact ⟨le_rfl, le_rfl⟩

variable {z : ℤ}

/-- "Clearly `g↓ ≤ g↑ ≤ g↓ + 1`." -/
theorem Raise.unit (h : Raise F ωd σd ωu σu ρ₀ ρ₁) (hz : ∃ s, F.Feas s z) : F.g ωd σd z ≤ F.g ωu σu z ∧ F.g ωu σu z ≤ F.g ωd σd z + 1 := by
  obtain ⟨s, hs⟩ := Frame.exists_best hz ωd σd
  obtain ⟨t, ht⟩ := Frame.exists_best hz ωu σu
  have a := h.val hs.1
  have b := h.val ht.1
  have c := ht.2 s hs.1
  have d := hs.2 t ht.1
  rw [hs.g_eq, ht.g_eq]
  constructor <;> split_ifs at a b <;> omega

/-- (a) ⟸ (b): "A best row of the lower state that gains has the value `g↓(z) + 1` in the higher state." -/
theorem Raise.low (h : Raise F ωd σd ωu σu ρ₀ ρ₁) {s : ℤ} (hs : F.Best ωd σd s z) (hr : ρ₀ z ≤ s ∧ s ≤ ρ₁ z) : z ∈ J F ωd σd ωu σu := by
  have a := h.val hs.1
  rw [ite_eq_left hr] at a
  have b := Frame.le_g (ω := ωu) (σ := σu) hs.1
  have c := hs.g_eq
  exact ⟨⟨s, hs.1⟩, by omega⟩

/-- (a) ⟹ (c): "then a row that is best in the higher state cannot have the value `g↑(z)` in the lower state, so it has gained". -/
theorem Raise.high (h : Raise F ωd σd ωu σu ρ₀ ρ₁) (hz : z ∈ J F ωd σd ωu σu) {s : ℤ} (hs : F.Best ωu σu s z) : ρ₀ z ≤ s ∧ s ≤ ρ₁ z := by
  have a := h.val hs.1
  have b := Frame.le_g (ω := ωd) (σ := σd) hs.1
  have c := hs.g_eq
  have d := h.unit hz.1
  have e := hz.2
  by_contra n
  rw [ite_eq_right n] at a
  omega

/-- (c) ⟹ (b): "If all best rows of the higher state have gained … they are best in the lower state". -/
theorem Raise.back (h : Raise F ωd σd ωu σu ρ₀ ρ₁) (hz : ∃ s, F.Feas s z) (ha : ∀ s, F.Best ωu σu s z → ρ₀ z ≤ s ∧ s ≤ ρ₁ z) :
    ∃ s, F.Best ωd σd s z ∧ ρ₀ z ≤ s ∧ s ≤ ρ₁ z := by
  obtain ⟨s, hs⟩ := Frame.exists_best hz ωu σu
  refine ⟨s, ⟨hs.1, fun r hr => ?_⟩, ha s hs⟩
  have a := h.val hs.1
  rw [ite_eq_left (ha s hs)] at a
  have b := h.val hr
  have c := hs.2 r hr
  by_cases n : ρ₀ z ≤ r ∧ r ≤ ρ₁ z
  · rw [ite_eq_left n] at b; omega
  · rw [ite_eq_right n] at b
    have ne : ωu r + σu r z ≠ ωu s + σu s z := fun e => n (ha r ⟨hr, fun t ht => (hs.2 t ht).trans e.ge⟩)
    omega

/-- **`lem:change`**: "Let `g↑` and `g↓` be the maxima in the higher and in the lower state, and `J` the set of the columns with `g↑(z) ≠ g↓(z)`. Then `g↑ - g↓ ∈ {0,1}`, and the following are
equivalent: (a) `z ∈ J`; (b) *some* best row at `z` in the *lower* state is in `[r₀(z), r₁(z)]`; (c) *all* best rows at `z` in the *higher* state are in `[r₀(z), r₁(z)]`. The columns at which the
least best row in the higher state is at least `r₀(z)` form a suffix, those at which the greatest one is at most `r₁(z)` form a prefix, and `J` is the intersection. So `J` is an interval."
Difference: the columns are those with a feasible row; the text presupposes that the maximum exists. That `a` does not decrease is not needed. -/
theorem _root_.RangeLIS.PaperText.lem_change (h : Raise F ωd σd ωu σu ρ₀ ρ₁) :
    (∀ z, (∃ s, F.Feas s z) →
      (F.g ωu σu z - F.g ωd σd z = 0 ∨ F.g ωu σu z - F.g ωd σd z = 1) ∧
      (z ∈ J F ωd σd ωu σu ↔ ∃ s, F.Best ωd σd s z ∧ ρ₀ z ≤ s ∧ s ≤ ρ₁ z) ∧
      (z ∈ J F ωd σd ωu σu ↔ ∀ s, F.Best ωu σu s z → ρ₀ z ≤ s ∧ s ≤ ρ₁ z) ∧
      (z ∈ J F ωd σd ωu σu ↔ ρ₀ z ≤ F.lo ωu σu z ∧ F.hi ωu σu z ≤ ρ₁ z)) ∧
    (∀ z z', (∃ s, F.Feas s z) → F.Col z' → z ≤ z' → ρ₀ z ≤ F.lo ωu σu z → ρ₀ z' ≤ F.lo ωu σu z') ∧
    (∀ z z', (∃ s, F.Feas s z) → F.Col z' → z ≤ z' → F.hi ωu σu z' ≤ ρ₁ z' → F.hi ωu σu z ≤ ρ₁ z) ∧
    (J F ωd σd ωu σu).OrdConnected := by
  have has : ∀ z, (∃ s, F.Feas s z) → F.Col z := fun z ⟨_, h⟩ => h.2.1
  have ac : ∀ z, (∃ s, F.Feas s z) → (z ∈ J F ωd σd ωu σu ↔ ∀ s, F.Best ωu σu s z → ρ₀ z ≤ s ∧ s ≤ ρ₁ z) := fun z hz =>
    ⟨fun hJ s hs => h.high hJ hs, fun ha => by obtain ⟨s, hs, hr⟩ := h.back hz ha; exact h.low hs hr⟩
  have ad : ∀ z, (∃ s, F.Feas s z) → (z ∈ J F ωd σd ωu σu ↔ ρ₀ z ≤ F.lo ωu σu z ∧ F.hi ωu σu z ≤ ρ₁ z) := fun z hz => by
    rw [ac z hz, Frame.le_lo_iff hz, Frame.hi_le_iff hz]
    exact ⟨fun e => ⟨fun s hs => (e s hs).1, fun s hs => (e s hs).2⟩, fun e s hs => ⟨e.1 s hs, e.2 s hs⟩⟩
  have suf : ∀ z z', (∃ s, F.Feas s z) → F.Col z' → z ≤ z' → ρ₀ z ≤ F.lo ωu σu z → ρ₀ z' ≤ F.lo ωu σu z' := fun z z' hz hc l e =>
    ((h.anti (has z hz) hc l).1.trans e).trans (Frame.lo_mono h.crossUp hz l hc)
  have pre : ∀ z z', (∃ s, F.Feas s z) → F.Col z' → z ≤ z' → F.hi ωu σu z' ≤ ρ₁ z' → F.hi ωu σu z ≤ ρ₁ z := fun z z' hz hc l e =>
    ((Frame.hi_mono h.crossUp hz l hc).trans e).trans (h.anti (has z hz) hc l).2
  refine ⟨fun z hz => ⟨by have := h.unit hz; omega, ⟨fun hJ => h.back hz ((ac z hz).1 hJ), fun ⟨s, hs, hr⟩ => h.low hs hr⟩, ac z hz, ad z hz⟩, suf, pre, ⟨?_⟩⟩
  rintro z₁ h1 z₂ h2 z ⟨l1, l2⟩
  obtain ⟨s, hs⟩ := h1.1
  obtain ⟨t, ht⟩ := h2.1
  have hz : F.Col z := ⟨hs.2.1.1.trans l1, l2.trans ht.2.1.2⟩
  have e : ∃ s, F.Feas s z := ⟨s, hs.later l1 hz⟩
  exact (ad z e).2 ⟨suf z₁ z h1.1 hz l1 ((ad z₁ h1.1).1 h1).1, pre z z₂ e ht.2.1 l2 ((ad z₂ h2.1).1 h2).2⟩

/-- In a column where no row is feasible nothing changes either (both numbers are the default value), so `J` can be read as a set of columns of the frame. -/
theorem J_col {z : ℤ} (h : z ∈ J F ωd σd ωu σu) : F.Col z := by obtain ⟨s, hs⟩ := h.1; exact hs.2.1

/-- "In an increase … the condition is that *some* best row gains. It need not be the least or the greatest one": three rows, one column, equal values in the lower state; only the
middle row gains. -/
example : let F : Frame := ⟨1, 3, 0, 0, fun _ => 0⟩
    Raise F (fun _ => 0) (fun _ _ => 0) (fun s => if 2 ≤ s ∧ s ≤ 2 then 1 else 0) (fun _ _ => 0) (fun _ => 2) (fun _ => 2) ∧
      F.Best (fun _ => 0) (fun _ _ => 0) 1 0 ∧ F.Best (fun _ => 0) (fun _ _ => 0) 3 0 := by
  intro F
  refine ⟨.weights 2 2 (fun i i' j j' h1 h2 h3 h4 => ⟨⟨h3.1, h4.2.1, h4.2.1.1⟩, ⟨h4.1, h3.2.1, h3.2.1.1⟩, le_rfl⟩) rfl (fun s => by simp) rfl rfl, ?_, ?_⟩ <;>
    exact ⟨⟨⟨by decide, by decide⟩, ⟨le_rfl, le_rfl⟩, le_rfl⟩, fun _ _ => le_rfl⟩

end E
end RangeLIS.PaperText
