import RangeLIS.Curve.USFeed
import RangeLIS.Curve.KSizeFindCell

/-!
# The size of the stored numbers, searches 7: weights, legs, and the layers of a high cell

**Paper:** `sec:formal`, "The size of the numbers".

| here | says |
|---|---|
| `wts_in` | the weights of a term: at most `2 n + Λ n` |
| `TaleIn`, `legs_in` | the axes and marks of a high cell are at most `H`; then its extended legs are at most `n + 2 ext H` |
| `layerBirth_in` | the restricted oracles of one layer |
| `refitLayer_in`, `feedLayer_in` | one layer after an adoption, for a new family |

The sum of tags is measured by the key: at the key `b` it is at most `G b`, and every version has a later key.  `G` is at least `50 Z (4 e + 1)` for the events `e` between two adoptions and `50 Z (3 U + 1)` for the units `U` of one new family.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Sel (MatReads)
open RangeLIS.Curve.Ind (Fam Lent TermKit Desk₀ unitsOf)
open RangeLIS.Curve.Quest

variable {x : Desk₀} {φ : Fam} {W : Ind.Truth} {I : Ind.Place} {n S κ₀ K κ N D E π a b t : ℕ} {Λ : ℤ} {C : Term} {J : Tale} {ev : ℕ → ℕ} {Φ : ℕ → Mat} {T H Z G : ℤ}

/-- **The weights of a term.** -/
theorem wts_in (h : φ.Ok I n S π) (hΛ : 0 ≤ Λ) {r₁ r₂ : ℤ} (hw : r₂ - r₁ ≤ n) (he : r₂ ≤ I.e) (hZ : 2 * (n : ℤ) + Λ * n ≤ Z) : MatIn (full φ.n₀ φ.n₁ r₁ r₂) Z (wts φ Λ r₁ π) := fun i y f => by
  obtain ⟨f1, f2, f3⟩ := feas_full.1 f
  have c := (h.clip i i f1.1 le_rfl f1.2).2.2
  have s : ∀ z, φ.lo i ≤ z → z ≤ I.e → |φ.f π i z| ≤ n := fun z a b => h.small i z (fam_feas.2 ⟨f1, a, b⟩)
  have g : ∀ z : ℤ, 0 ≤ z → z ≤ n → 0 ≤ Λ * z ∧ Λ * z ≤ Λ * n := fun z a b => ⟨mul_nonneg hΛ a, mul_le_mul_of_nonneg_left b hΛ⟩
  simp only [wts, rooted, cont, High.low]
  split_ifs with c1 c2 c2
  · have := g (y - r₁) (by omega) (by omega)
    rw [show φ.f π i (φ.lo i) - Λ * (φ.lo i - y) - (φ.f π i (φ.lo i) - Λ * (φ.lo i - r₁)) = Λ * (y - r₁) by ring, abs_le]; omega
  · omega
  · have := g (φ.lo i - r₁) (by omega) (by omega)
    have a1 := s y (by omega) (by omega)
    have a2 := s (φ.lo i) le_rfl (by omega)
    simp only [abs_le] at *; omega
  · have a1 := s y (by omega) (by omega)
    have a2 := s r₁ (by omega) (by omega)
    have := g 0 le_rfl (by omega)
    simp only [abs_le] at *; omega

/-- **The axes and the marks of a high cell** are at most `H`. -/
structure TaleIn (H : ℤ) (J : Tale) (φ : Fam) : Prop where
  names : |φ.n₀| ≤ H ∧ |φ.n₁| ≤ H
  rows : |J.z.r₁| ≤ H ∧ |J.z.r₂| ≤ H
  ends : |J.z.c₁| ≤ H ∧ |J.z.c₂| ≤ H
  piv : ∀ γ < J.m, |J.p₀ γ| ≤ H ∧ |J.p₁ γ| ≤ H ∧ |J.p₁ γ + 1| ≤ H
  place : ∀ γ < J.m, ∀ p, J.p₀ γ ≤ p → p ≤ J.p₁ γ → |(J.pl γ p).2| ≤ H

/-- **The extended legs.** -/
theorem legs_in (hJ : J.Ok I.d I.e ev n E) (h : TaleIn H J φ) (hx : 0 ≤ J.ext) (hZ : (n : ℤ) + 2 * J.ext * H ≤ Z) {γ v : ℕ} (hγ : γ < J.m) (h1 : J.u ≤ v) (h2 : v ≤ E) : MatIn (J.first γ) Z (J.A γ v) ∧ MatIn (J.second γ) Z (J.C γ v) := by
  obtain ⟨e1, e2⟩ := hJ.legs γ hγ v h1 h2
  obtain ⟨p1, -, p3⟩ := hJ.points v h1 h2
  have H0 : 0 ≤ H := (abs_nonneg _).trans h.rows.1
  have X0 : 0 ≤ 2 * J.ext * H := mul_nonneg (by omega) H0
  have sc : ∀ u w, |score (J.Z v) u w| ≤ Z := fun u w => by
    have a1 := score_length p1 u w
    have a2 : 0 ≤ score (J.Z v) u w := Int.natCast_nonneg _
    rw [abs_of_nonneg a2]; omega
  have far : ∀ d : ℤ, 0 ≤ d → d ≤ 2 * H → |-J.ext * d| ≤ Z := fun d d0 d1 => by
    have a1 := mul_le_mul_of_nonneg_left d1 hx
    have a2 := mul_nonneg hx d0
    rw [show J.ext * (2 * H) = 2 * J.ext * H by ring] at a1
    rw [neg_mul, abs_neg, abs_of_nonneg a2]; omega
  have r := h.rows; have c := h.ends
  constructor
  · intro y p f
    rw [e1 y p f]
    obtain ⟨f1, f2⟩ := feas_full.1 f
    have q := h.place γ hγ p f2.1 f2.2
    unfold legFirst; split_ifs with k
    · exact sc _ _
    · exact far _ (by omega) (by simp only [abs_le] at *; omega)
  · intro p j f
    rw [e2 p j f]
    obtain ⟨f1, f2⟩ := feas_full.1 f
    have q := h.place γ hγ p f1.1 f1.2
    unfold legSecond; split_ifs with k
    · exact sc _ _
    · exact far _ (by omega) (by simp only [abs_le] at *; omega)

theorem slab_in (h : TaleIn H J φ) {γ : ℕ} (hγ : γ < J.m) (d : ℕ) : SlabIn H H (J.slab φ γ d) := ⟨h.names, (h.piv γ hγ).1, (h.piv γ hγ).2.2⟩

/-- **The restricted oracles of one layer**, for real and artificial names. -/
theorem layerBirth_in (hJ : J.Ok I.d I.e ev n E) (h : TaleIn H J φ) (hx : 0 ≤ J.ext) (hZ : (n : ℤ) + 2 * J.ext * H ≤ Z) (hW : 2 * (n : ℤ) + Λ * n ≤ Z) (hφ : φ.Ok I n S π) (hΛ : 0 ≤ Λ) (hu : J.u = D ∧ D ≤ E) {γ : ℕ} (hγ : γ < J.m) {l : StandLayer} {O : Origin} {d : ℕ}
    (o1 : O.f = wts φ Λ J.z.r₁ π) (o2 : ∀ y p, (J.first γ).Feas y p → J.A γ D y p = O.A y p) (o3 : ∀ p j, (J.second γ).Feas p j → J.C γ D p j = O.C p j) (o4 : (layerBirthT x π D C (J.Z D) γ l).val.Good O n κ)
    (k1 : (layerBirthT x π D C (J.Z D) γ l).val.X = J.slab φ γ d) (k2 : (layerBirthT x π D C (J.Z D) γ l).val.z₀ = J.z.c₁) (k3 : (layerBirthT x π D C (J.Z D) γ l).val.z₁ = J.z.c₂) : BirthIn H H (6 * Z + H) (layerBirthT x π D C (J.Z D) γ l).val := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans h.rows.1
  have Z0 : 0 ≤ Z := le_trans (by have := mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ 2 by omega) hx) H0; omega) hZ
  have pl : Plain (layerBirthT x π D C (J.Z D) γ l).val := by
    simp only [layerBirthT, clipBirthT, val_bind, val_pure]
    exact fun _ _ _ => ⟨rfl, rfl, rfl⟩
  obtain ⟨⟨-, -⟩, ⟨b3, b4⟩, -, -⟩ := hJ.box
  have he : J.z.r₂ ≤ I.e := by have := hJ.box; omega
  obtain ⟨l1, l2⟩ := legs_in hJ h hx hZ hγ hu.1.le hu.2
  generalize (layerBirthT x π D C (J.Z D) γ l).val = B at *
  have er : B.right = J.second γ := by unfold Birth.right; rw [k1, k2, k3]; rfl
  have mf : MatIn B.X.left Z O.f := by rw [k1, o1]; exact wts_in hφ hΛ b4 he hW
  have mA : MatIn B.X.right Z O.A := by rw [k1]; exact fun y p f => by rw [← o2 y p f]; exact l1 y p f
  have mC : MatIn B.right Z O.C := by rw [er]; exact fun p j f => by rw [← o3 p j f]; exact l2 p j f
  have q := h.ends; have q' := h.piv γ hγ
  refine ⟨k1 ▸ slab_in h hγ d, by rw [k1]; exact ⟨q'.1, q'.2.1⟩, ⟨⟨by rw [k2]; omega, by rw [k3]; omega⟩, by rw [k2]; exact q.1, by rw [k3]; exact q.2⟩, fun i i1 i2 => ?_⟩
  have := low_of o4 pl Z0 mf mA mC i1 i2
  exact ⟨fun l h a b c => (this.b l h a b c).trans (by omega), fun l h a b c => (this.G l h a b c).trans (by omega), fun l h a b c => (this.u l h a b c).trans (by omega), fun l h a b c => (this.z l h a b c).trans (by omega)⟩

/-- **A layer at the key `b`.** -/
abbrev LayerAt (T H Z G : ℤ) (t b : ℕ) (c : Quest.Cell) : Prop := CellIn T H H (6 * Z + H) (G * b) t b c

theorem LayerAt.wait {c : Quest.Cell} (h : LayerAt T H Z G t b c) (hG : 0 ≤ G) {b' : ℕ} (hb : b ≤ b') : LayerAt T H Z G t b' c := CellIn.mono h (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) hG) le_rfl hb

/-- The next key pays for one version. -/
theorem key_grow {g : ℤ} (hG : 0 ≤ G) (h : g ≤ G) {b' : ℕ} (hb : b < b') : G * b + g ≤ G * b' := by
  have := mul_le_mul_of_nonneg_left (show (b : ℤ) + 1 ≤ b' by exact_mod_cast hb) hG
  rw [mul_add, mul_one] at this; omega

end RangeLIS.Curve.Size
