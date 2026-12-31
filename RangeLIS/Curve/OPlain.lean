import RangeLIS.Curve.OOne
import RangeLIS.Curve.HMax

/-!
# O3, step 1: ordinary terms (proof of `PlainGood`), and the first maxima of a layer

**Paper:** `lem:opening`.

* `plainGood`: the best score of the tree is a physical offer, since a site behind the terminal loses against the first site (`far`).
* `ask_first`: the tree of one name at the column `p` returns `mx (w + A(·, p))` with its extreme winners.
* `rise_iff`: "Locate it by the higher-state extreme test": after `+1` on the sites `x … x₁` the maximum of the column rises exactly if the new least winner is at least `x`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf (Dual.sign)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top)
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.Curve.High (mx le_mx mx_mem mx_le)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {X : Slab} {A : Mat} {a : Entry} {n κ : ℕ} {s : Vec × Sw} {w w' : ℤ → ℤ}

/-- A version sees its weights on the sites only. -/
theorem OneIs.congr (h : OneIs a X A s w) (hs : X.x₀ ≤ X.x₁) (e : ∀ x, X.x₀ ≤ x → x ≤ X.x₁ → w x = w' x) : OneIs a X A s w' :=
  ⟨h.shifts.congr e, Sw.Is.congr _ _ _ h.tree hs fun u v a b c d => ⟨fun _ _ _ => by simp only [e u a b, e v c d], fun _ _ _ => rfl⟩⟩

theorem winners_best {l h x : ℤ} {g : ℤ → ℤ} : x ∈ Winners l h g ↔ High.Best l h g x := Iff.rfl

/-- **The whole column `p`.** -/
theorem ask_first (hX : X.Good n) (hD : Drops a X A κ) (h : OneIs a X A s w) {p : ℤ} (hp : X.p₀ ≤ p ∧ p ≤ X.p₁) : let r := (oneSolver a X).ask s p
    r.val.1 = mx X.x₀ X.x₁ (fun x => w x + A x p) ∧ IsLeast {x | High.Best X.x₀ X.x₁ (fun x => w x + A x p) x} r.val.2.1 ∧ IsGreatest {x | High.Best X.x₀ X.x₁ (fun x => w x + A x p) x} r.val.2.2 ∧ r.cost ≤ oneReads.1.unit n κ := by
  obtain ⟨i0, i1⟩ := hD.one
  obtain ⟨a1, a2, a3, a4⟩ := ((oneReads.2 n κ a X A hX hD).2.2 s w h).1 p X.x₀ X.x₁ ⟨⟨i0.le, i1.ge⟩, hp, le_rfl, hX.sites.1, le_rfl⟩
  exact ⟨a3.trans (High.Best.eq (f := fun x => w x + A x p) a1.1), a1, a2, a4⟩

/-- **One more on the sites `x … x₁`**, as a version. -/
theorem suffix_shift (hX : X.Good n) (hD : Drops a X A κ) (h : OneIs a X A s w) (x : ℤ) : let r := (oneSolver a X).shift s true x X.x₁
    OneIs a X A r.val (fun y => w y + if x ≤ y then 1 else 0) ∧ r.cost ≤ oneReads.1.unit n κ := by
  obtain ⟨a1, a2⟩ := ((oneReads.2 n κ a X A hX hD).2.2 s w h).2 true x X.x₁
  refine ⟨a1.congr hX.sites.1 fun y _ h2 => ?_, a2⟩
  have e : Dual.sign true = 1 := rfl
  rw [e]
  by_cases hy : x ≤ y
  · rw [ite_eq_left ⟨hy, h2⟩, ite_eq_left hy]
  · rw [ite_eq_right fun k => hy k.1, ite_eq_right hy, add_zero]

/-- **The higher-state extreme test.** -/
theorem rise_iff {l h x ℓ : ℤ} {g : ℤ → ℤ} (hl : l ≤ h) (hm : IsLeast {y | High.Best l h (fun y => g y + if x ≤ y then 1 else 0) y} ℓ) :
    mx l h (fun y => g y + if x ≤ y then 1 else 0) = mx l h g + if x ≤ ℓ then 1 else 0 := by
  obtain ⟨hb, hmin⟩ := hm
  have e := High.Best.eq hb
  obtain ⟨z, z1, z2, z3⟩ := mx_mem (f := g) hl
  have a1 : g ℓ ≤ mx l h g := le_mx hb.1.1 hb.1.2
  have a2 := hb.2 z z1 z2
  beta_reduce at a2 e
  rw [← e]
  by_cases h1 : x ≤ ℓ
  · rw [ite_eq_left h1] at a2 ⊢
    by_cases h2 : x ≤ z
    · rw [ite_eq_left h2] at a2; omega
    · rw [ite_eq_right h2] at a2
      by_contra hc
      have : High.Best l h (fun y => g y + if x ≤ y then 1 else 0) z := ⟨⟨z1, z2⟩, fun y y1 y2 => (hb.2 y y1 y2).trans (by beta_reduce; rw [ite_eq_left h1, ite_eq_right h2]; omega)⟩
      have := hmin this
      omega
  · rw [ite_eq_right h1] at a2 ⊢
    split_ifs at a2 <;> omega

/-- **An ordinary term.** -/
noncomputable def plainGood : {P // PlainGood P} := by
  apply Classical.indefiniteDescription
  obtain ⟨P, hP⟩ : Cheap fun n κ => oneReads.1.unit n κ := by cheap
  refine ⟨P, fun n κ T A W h => ?_⟩
  have hn := hP n κ
  beta_reduce at hn
  have hX := h.slab
  have hD := h.drops
  have hs : T.x₀ ≤ T.x₁ := hX.sites.1
  have hz : T.z₀ ≤ T.z₁ := hX.pivots.1
  refine ⟨⟨hs, h.first, hz⟩, fun s w w' k e => OneIs.congr k hs e, ?_, fun s w x k _ _ => ?_, fun s w j k hw h1 h2 => ?_⟩
  · have := oneReads.2 n κ T.a T.slab A hX hD
    refine ⟨this.1, ?_⟩
    have := this.2.1
    show (lineStart T.x₀ T.x₁).cost + 0 ≤ _
    simp only [Plain.slab, oneSlab] at this
    omega
  · obtain ⟨a1, a2⟩ := suffix_shift hX hD k x
    exact ⟨a1, (show ((oneSolver T.a T.slab).shift s.one true x T.x₁).cost + 0 ≤ _ from by simp only [Plain.slab, oneSlab] at a2 ⊢; omega)⟩
  · obtain ⟨a1, a2, -, a4⟩ := ask_first hX hD k (p := j) ⟨h1, h2⟩
    have b := a2.1
    have be := High.Best.eq b
    have fe : ∀ {x}, T.x₀ ≤ x → x ≤ T.x₁ → T.slab.right.Feas x j := fun h3 h4 => feas_full.2 ⟨⟨h3, h4⟩, h1, h2⟩
    refine ⟨(show ((oneSolver T.a T.slab).ask s.one j).cost + 0 ≤ _ by omega), fun v hv => ?_, fun x c h3 h4 hc => ⟨_, rfl, ?_⟩⟩
    · set ℓ := ((oneSolver T.a T.slab).ask s.one j).val.2.1
      have hv' : ((oneSolver T.a T.slab).ask s.one j).val.1 = v := Option.some.inj hv
      have b1 : T.x₀ ≤ ℓ ∧ ℓ ≤ T.x₁ := b.1
      refine ⟨ℓ, A ℓ j, b1, ⟨b1, ⟨h1, h2⟩, ?_, rfl⟩, by rw [← hv', a1, ← be]⟩
      by_contra hc
      have c1 := h.far ℓ j (fe b1.1 b1.2) (not_le.1 hc)
      have c2 := hw ℓ T.x₀ b1.1 b1.2 le_rfl hs
      have c3 := b.2 T.x₀ le_rfl hs
      beta_reduce at c3
      omega
    · rw [hc.2.2.2, a1]
      exact le_mx (f := fun x => w x + A x j) h3 h4

end RangeLIS.Curve.Low
