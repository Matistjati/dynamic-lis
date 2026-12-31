import RangeLIS.Curve.OFamily

/-!
# The text word for word, §16.1: the family of the artificial inputs; **`lem_family_a`**, **`lem_family_b`** (lem:family)

**Paper:** `lem:family`.

A low rectangle with the starts `x₁ ≤ x < μ` and the ends `μ ≤ z ≤ z₂` in the slab `(s₀, s₁]` of the point set `P`; the first `f` groups are the slab `(s₀, y]`, where `y` is the cut behind them (any `y` with `s₀ ≤ y ≤ s₁`).

| the text | here |
|---|---|
| `T_τ`, and the transfer `T'` of the first `f` groups together | `tr P s₀ s₁`, `tr P s₀ y` |
| (eq:artificial): `δ_τ(x) = T_τ(min(x, μ), μ)`, `ω^τ_i(x) = min(0, δ_τ(i) - δ_τ(x))` | `divider P s₀ s₁ μ`, `art (divider P s₀ s₁ μ)`; the text is repeated in `artificial` |
| `ω^{τ,f}_i(z) = max_{x₁ ≤ x ≤ z} (ω^τ_i(x) + T'(x, z))` | `fam P s₀ s₁ y x₁ μ i z`; `family_eq` |
| ordered | `Rising` on the inputs `x₁ … μ` and the sites `x₁ … z₂` |
| "through ordered families" | `Path`: every matrix on the way has increasing differences |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.High (mx)
open RangeLIS.Curve.Low (fam divider fam_rising fam_bounds fam_steps fam_names fam_drops fam_event fam_empty)
open RangeLIS.PaperText.Below

variable {P : Finset Pt} {s₀ s₁ y x₁ μ z₂ : ℤ}

/-- (eq:artificial). -/
theorem artificial (P : Finset Pt) (s₀ s₁ μ i x : ℤ) : art (divider P s₀ s₁ μ) i x = min 0 ((tr P s₀ s₁ (min i μ) μ : ℤ) - tr P s₀ s₁ (min x μ) μ) := rfl

/-- The profile of the input `i` behind the first groups, and for `f = 0`, where there are none. -/
theorem family_eq (P : Finset Pt) (s₀ s₁ y x₁ μ i : ℤ) {z : ℤ} (hz : x₁ ≤ z) :
    fam P s₀ s₁ y x₁ μ i z = mx x₁ z (fun x => art (divider P s₀ s₁ μ) i x + (tr P s₀ y x z : ℤ)) ∧ fam P s₀ s₁ s₀ x₁ μ i z = art (divider P s₀ s₁ μ) i z :=
  ⟨rfl, fam_empty P s₀ s₁ μ hz⟩

/-- **lem:family (The family), (a).**  "Each family `ω^{τ,f}` is ordered, with values between `-V'` and `V'`, and each profile grows by `0` or `1` from a site to the next.  If `δ_τ(i) = δ_τ(i-1)`, then the profiles of `i` and `i-1` are equal.  Otherwise that of `i` is less by `1` on a non-empty prefix of the sites and equal elsewhere.  There are at most `V'` such `i`, called drops."

The prefix is `x₁ … w`; `V'` bounds `T_τ(x₁, z₂)`. -/
theorem lem_family_a (hP : OneEach P) (hy : s₀ ≤ y ∧ y ≤ s₁) (hμ : x₁ ≤ μ ∧ μ ≤ z₂) {V' : ℕ} (hV : tr P s₀ s₁ x₁ z₂ ≤ V') :
    Rising (full x₁ μ x₁ z₂) (fam P s₀ s₁ y x₁ μ) ∧
    (∀ i x, x₁ ≤ x → x ≤ z₂ → -(V' : ℤ) ≤ fam P s₀ s₁ y x₁ μ i x ∧ fam P s₀ s₁ y x₁ μ i x ≤ V') ∧
    (∀ i x, x₁ ≤ x → fam P s₀ s₁ y x₁ μ i (x + 1) = fam P s₀ s₁ y x₁ μ i x ∨ fam P s₀ s₁ y x₁ μ i (x + 1) = fam P s₀ s₁ y x₁ μ i x + 1) ∧
    (∀ i, x₁ < i → i ≤ μ →
      (divider P s₀ s₁ μ i = divider P s₀ s₁ μ (i - 1) → ∀ x, fam P s₀ s₁ y x₁ μ i x = fam P s₀ s₁ y x₁ μ (i - 1) x) ∧
      (divider P s₀ s₁ μ i ≠ divider P s₀ s₁ μ (i - 1) → ∃ w, (x₁ ≤ w ∧ w ≤ z₂) ∧
        (∀ x, x₁ ≤ x → x ≤ w → fam P s₀ s₁ y x₁ μ i x = fam P s₀ s₁ y x₁ μ (i - 1) x - 1) ∧ ∀ x, w < x → x ≤ z₂ → fam P s₀ s₁ y x₁ μ i x = fam P s₀ s₁ y x₁ μ (i - 1) x)) ∧
    ((Finset.Ioc x₁ μ).filter fun i => divider P s₀ s₁ μ i ≠ divider P s₀ s₁ μ (i - 1)).card ≤ V' := by
  refine ⟨fam_rising hP hy.1 _ _ _ _, fun i x h1 h2 => fam_bounds hy.2 hμ.2 hV i ⟨h1, h2⟩, fun i x h => ?_, fun i h1 h2 => ?_, fam_drops hμ.1 hμ.2 hV⟩
  · have := fam_steps P s₀ s₁ y μ i h; omega
  · obtain ⟨a1, a2⟩ := fam_names (x₁ := s₁) hP hy.1 (hμ.1.trans hμ.2) (i := i) ⟨h1, h2⟩
    refine ⟨a1, fun e => ?_⟩
    obtain ⟨-, w, hw, h⟩ := a2 e
    refine ⟨w, hw, fun x h3 h4 => ?_, fun x h3 h4 => ?_⟩
    · rw [h x h3 (h4.trans hw.2), ite_eq_left h4]
    · rw [h x (hw.1.trans h3.le) h4, ite_eq_right (not_le.2 h3), sub_zero]

/-- **lem:family (The family), (b).**  "An event changes each family `ω^{τ,f}` by at most three signed patches, through ordered families."

`ev` is a valid event of the point set `P`, `ev.app P` are the points after it; the input `ω` and the transfer `T'` may both change. -/
theorem lem_family_b (hP : OneEach P) (hy : s₀ ≤ y) {ev : Ev} (he : ev.Ok P) : Path (full x₁ μ x₁ z₂) 3 (fam P s₀ s₁ y x₁ μ) (fam (ev.app P) s₀ s₁ y x₁ μ) :=
  fam_event hP hy _ _ _ _ he

end RangeLIS.Curve.Text
