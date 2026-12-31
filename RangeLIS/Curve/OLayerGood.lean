import RangeLIS.Curve.OLayer

/-!
# O3, step 1: `LayerGood` and `TwoReads`

**Paper:** `lem:opening`.

`layerGood`: start `≲ 1 + r`, one shift and one offer `≲ 1`.  `twoReads`: the second product is the old optimizer that H asks for, with private unit shifts of the pivots.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf (Dual.sign)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Vec vecGood)
open RangeLIS.Curve.High (mx le_mx mx_mem mx_le mx_congr)
open RangeLIS.PaperText (lem_switch_build)
open RangeLIS.PaperText.Switch (SwT)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open DynLIS.CubeBlock (K3.first)

variable {T : Layered} {A C : Mat} {h : ℤ → ℤ} {n κ : ℕ} {W : ℤ}

theorem Layered.first_congr (T : Layered) (A : Mat) {w w' : ℤ → ℤ} (e : ∀ x, T.x₀ ≤ x → x ≤ T.x₁ → w x = w' x) : T.first A w = T.first A w' :=
  funext fun p => mx_congr fun x h1 h2 => by rw [e x h1 h2]

/-- **The winner at a terminal is a physical offer**: its pivot is eligible (`far'`) and its site is in front of the pivot (`far`). -/
theorem eligible (f : T.Fits A C h n κ W) {w : ℤ → ℤ} (hw : ∀ x y, T.x₀ ≤ x → x ≤ T.x₁ → T.x₀ ≤ y → y ≤ T.x₁ → w x - w y ≤ W) {j p : ℤ} (h1 : T.z₀ ≤ j) (h2 : j ≤ T.z₁) (h0 : h T.p₀ ≤ j)
    (hb : High.Best T.p₀ T.p₁ (fun p => T.first A w p + C p j) p) : ∃ x, (T.x₀ ≤ x ∧ x ≤ T.x₁) ∧ (x ≤ h p ∧ h p ≤ j) ∧ T.first A w p = w x + A x p := by
  have hs : T.x₀ ≤ T.x₁ := f.slab.sites.1
  have hp : T.p₀ ≤ T.p₁ := f.slab.pivots.1
  have fe : ∀ {x q}, T.x₀ ≤ x → x ≤ T.x₁ → T.p₀ ≤ q → q ≤ T.p₁ → T.slab.right.Feas x q := fun a b c d => feas_full.2 ⟨⟨a, b⟩, c, d⟩
  have fr : ∀ {q}, T.p₀ ≤ q → q ≤ T.p₁ → T.right.Feas q j := fun c d => feas_full.2 ⟨⟨c, d⟩, h1, h2⟩
  obtain ⟨p1, p2⟩ := hb.1
  obtain ⟨x, x1, x2, x3⟩ := mx_mem (f := fun x => w x + A x p) hs
  refine ⟨x, ⟨x1, x2⟩, ⟨?_, ?_⟩, x3⟩
  · by_contra hc
    have a := f.far x p (fe x1 x2 p1 p2) (not_le.1 hc)
    have b := hw x T.x₀ x1 x2 le_rfl hs
    have c := le_mx (f := fun x => w x + A x p) (le_refl T.x₀) hs
    beta_reduce at c x3
    omega
  · by_contra hc
    have a := f.far' T.p₀ p j (fr le_rfl hp) (fr p1 p2) h0 (not_le.1 hc)
    have b := hw x T.x₀ x1 x2 le_rfl hs
    have c := le_mx (f := fun x => w x + A x T.p₀) (le_refl T.x₀) hs
    have d := f.drops.anti T.x₀ x p (fe le_rfl hs p1 p2) (fe x1 x2 p1 p2) x1
    have e := hb.2 T.p₀ le_rfl hp
    have e1 : T.first A w p = w x + A x p := x3
    have e2 : w T.x₀ + A T.x₀ T.p₀ ≤ T.first A w T.p₀ := c
    beta_reduce at e
    omega

/-- **A layer** with `r` pivots. -/
noncomputable def layerGood : {P // LayerGood P} := by
  apply Classical.indefiniteDescription
  obtain ⟨P, hP⟩ : Cheap fun n κ => oneReads.1.unit n κ + 41 * ((2 * lg n + 3) * (2 * lg n + 3 + (oneReads.1.unit n κ + 0 + κ))) + (lg n * (oneReads.1.unit n κ + 1) + 1) +
      44 * ((2 * lg n + 3) * (2 * lg n + 3) * (2 * lg n + 3 + (oneReads.1.unit n κ + 0 + κ))) + 1 + κ + 3 * (2 * lg n + 3 + (oneReads.1.unit n κ + 0 + κ)) := by cheap
  refine ⟨P, fun n κ T A C h W f => ?_⟩
  have hn := hP n κ
  beta_reduce at hn
  have hs : T.x₀ ≤ T.x₁ := f.slab.sites.1
  have hp : T.p₀ ≤ T.p₁ := f.slab.pivots.1
  have hx := f.slab.sites
  have z : ∀ w : ℤ → ℤ, ∀ p, T.p₀ ≤ p → p ≤ T.p₁ → T.first A w p = T.first A w p + (fun _ => 0 : ℤ → ℤ) p := fun w p _ _ => (add_zero _).symm
  set U := oneReads.1.unit n κ
  set Λ := 2 * lg n + 3
  refine ⟨⟨hs, f.ends.1, f.ends.2.1⟩, fun s w w' k e => ⟨k.one.congr hs e, T.first_congr A e ▸ k.two⟩, ?_, fun s w x k x1 x2 => ?_, fun s w j k hw h1 h2 => ?_⟩
  · -- the start
    have o := oneReads.2 n κ T.a T.slab A f.slab f.drops
    have D := data f o.1 plain_reads (z _)
    obtain ⟨m1, m2, m3⟩ := T.marks_le
    obtain ⟨a1, a2⟩ := lem_switch_build D (by unfold Layered.marks; omega) m3 m1 m2
    refine ⟨⟨o.1, _, rfl, a1⟩, ?_⟩
    have c : T.ops.start.cost = (lineStart T.x₀ T.x₁).cost + ((T.secondT (lineStart T.x₀ T.x₁).val).cost + 0) := rfl
    have o2 : (lineStart T.x₀ T.x₁).cost ≤ U := o.2.1
    have a3 : (T.secondT (lineStart T.x₀ T.x₁).val).cost ≤ 41 * (T.marks * (Λ * (Λ + (U + 0 + κ)))) := a2.trans (by gcongr <;> exact f.lam_le)
    calc _ ≤ U + 41 * (T.marks * (Λ * (Λ + (U + 0 + κ)))) := by rw [c]; omega
      _ ≤ (U + 41 * (Λ * (Λ + (U + 0 + κ)))) * (T.marks + 1) := by nlinarith [Nat.zero_le (U * T.marks), Nat.zero_le (Λ * (Λ + (U + 0 + κ)))]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · -- one more on a suffix
    obtain ⟨s1, two⟩ := s
    obtain ⟨k1, t, rfl, ht⟩ := k
    obtain ⟨a1, a2⟩ := suffix_shift f.slab f.drops k1 x
    obtain ⟨b1, b2, b3⟩ := first_rise f (w := w) a1
    set s₁ := (oneSolver T.a T.slab).shift s1 true x T.x₁ with e₁
    set v := K3.first T.p₀ T.p₁ fun p => (do let r ← (oneSolver T.a T.slab).ask s₁.val p; return decide (x ≤ r.2.1) : Steps Bool) with ev
    change OneIs T.a T.slab A s₁.val _ at a1
    change s₁.cost ≤ U at a2
    change T.p₀ ≤ v.val ∧ v.val ≤ T.p₁ + 1 at b1
    change ∀ p, T.p₀ ≤ p → p ≤ T.p₁ → _ = T.first A w p + if v.val ≤ p then 1 else 0 at b2
    change v.cost ≤ lg n * (U + 1) + 1 at b3
    have rep := fun S hS => second_repair f k1 a1 plain_reads plain_reads (z w) (z _) ht S hS
    have seam : ∀ p, T.p₀ ≤ p → p < T.p₁ → T.first A (fun y => w y + if x ≤ y then 1 else 0) (p + 1) - T.first A (fun y => w y + if x ≤ y then 1 else 0) p ≠ T.first A w (p + 1) - T.first A w p → v.val = p + 1 := fun p p1 p2 hc => by
      rw [b2 p p1 p2.le, b2 (p + 1) (by omega) (by omega)] at hc
      split_ifs at hc <;> omega
    by_cases hv : v.val = T.p₀ ∨ v.val = T.p₁ + 1
    · have e : (T.bumpT ⟨s1, some t⟩ x).val = ⟨s₁.val, some t⟩ ∧ (T.bumpT ⟨s1, some t⟩ x).cost = s₁.cost + (v.cost + 0) := by
        constructor
        · show (if v.val = T.p₀ ∨ v.val = T.p₁ + 1 then (pure ⟨s₁.val, some t⟩ : Steps Ver) else _).val = _
          rw [ite_eq_left hv]; rfl
        · show s₁.cost + (v.cost + (if v.val = T.p₀ ∨ v.val = T.p₁ + 1 then (pure ⟨s₁.val, some t⟩ : Steps Ver) else _).cost) = _
          rw [ite_eq_left hv]; rfl
      refine ⟨?_, by show (T.bumpT ⟨s1, some t⟩ x).cost ≤ _; rw [e.2]; omega⟩
      show T.Is A C (T.bumpT ⟨s1, some t⟩ x).val _
      rw [e.1]
      refine ⟨a1, t, rfl, ?_⟩
      have := (rep [] fun p p1 p2 hc => absurd (seam p p1 p2 hc) (by omega)).1
      rwa [repair_nil] at this
    · set R := RangeLIS.PaperText.Switch.repair (fun _ => 0) T.ends (T.entryT s₁.val Layered.plain) t 0 (T.marks - 1) [(v.val - 1 - T.p₀).toNat] with eR
      have e : (T.bumpT ⟨s1, some t⟩ x).val = ⟨s₁.val, some R.val⟩ ∧ (T.bumpT ⟨s1, some t⟩ x).cost = s₁.cost + (v.cost + (R.cost + 0)) := by
        constructor
        · show (if v.val = T.p₀ ∨ v.val = T.p₁ + 1 then (pure ⟨s₁.val, some t⟩ : Steps Ver) else (do let t' ← R; return ⟨s₁.val, some t'⟩)).val = _
          rw [ite_eq_right hv]; rfl
        · show s₁.cost + (v.cost + (if v.val = T.p₀ ∨ v.val = T.p₁ + 1 then (pure ⟨s₁.val, some t⟩ : Steps Ver) else (do let t' ← R; return ⟨s₁.val, some t'⟩)).cost) = _
          rw [ite_eq_right hv]; rfl
      obtain ⟨r1, r2⟩ := rep [(v.val - 1 - T.p₀).toNat] fun p p1 p2 hc => List.mem_singleton.2 (by have := seam p p1 p2 hc; omega)
      refine ⟨?_, ?_⟩
      · show T.Is A C (T.bumpT ⟨s1, some t⟩ x).val _
        rw [e.1]
        exact ⟨a1, _, rfl, r1⟩
      · show (T.bumpT ⟨s1, some t⟩ x).cost ≤ _
        rw [e.2]
        have r3 : R.cost ≤ 44 * (Λ * Λ * (Λ + (U + 0 + κ))) + 1 := by simpa only [List.length_singleton, one_mul, pow_two] using r2
        omega
  · -- an offer
    obtain ⟨s1, two⟩ := s
    obtain ⟨k1, t, rfl, ht⟩ := k
    obtain ⟨g1, g2⟩ := f.heights T.p₀ le_rfl hp
    obtain ⟨q1, -, q3⟩ := second_ask f k1 plain_reads (z w) ht h1 h2
    set R := RangeLIS.PaperText.Switch.ask (T.entryT s1 Layered.plain) true t 0 (T.marks - 1) (j - T.z₀).toNat with eR
    have q2 := (q3 true).1
    have q4 := (q3 true).2
    change R.val.1 = _ at q2
    change R.cost ≤ _ at q4
    have v1 : (T.offerT ⟨s1, some t⟩ j).val = if j < h T.p₀ then none else some R.val.1 := by
      show (if j < (T.h T.p₀).val then (pure none : Steps (Option ℤ)) else (do let r ← R; return some r.1)).val = _
      rw [g1]; split_ifs <;> rfl
    have c1 : (T.offerT ⟨s1, some t⟩ j).cost ≤ κ + R.cost := by
      show (T.h T.p₀).cost + (if j < (T.h T.p₀).val then (pure none : Steps (Option ℤ)) else (do let r ← R; return some r.1)).cost ≤ _
      split_ifs
      · show _ + 0 ≤ _; omega
      · show _ + (R.cost + 0) ≤ _; omega
    refine ⟨c1.trans (by omega), fun v hv => ?_, fun x a x1 x2 hc => ?_⟩
    · have hv : (T.offerT ⟨s1, some t⟩ j).val = some v := hv
      rw [v1] at hv
      split_ifs at hv with hj
      obtain ⟨y, y1, y2, y3⟩ := eligible f hw h1 h2 (not_lt.1 hj) q1.1
      have e := High.Best.eq q1.1
      beta_reduce at e
      refine ⟨y, _, y1, ⟨y1, ⟨h1, h2⟩, _, q1.1.1, y2, rfl⟩, ?_⟩
      rw [← Option.some.inj hv, q2, ← e, y3]; ring
    · obtain ⟨-, -, p, p1, p2, rfl⟩ := hc
      have hj : ¬ j < h T.p₀ := not_lt.2 ((f.order T.p₀ p le_rfl p1.1 p1.2).trans p2.2)
      refine ⟨R.val.1, by show (T.offerT ⟨s1, some t⟩ j).val = _; rw [v1, ite_eq_right hj], ?_⟩
      rw [q2]
      have a := le_mx (f := fun p => T.first A w p + C p j) p1.1 p1.2
      have b : w x + A x p ≤ T.first A w p := le_mx (f := fun x => w x + A x p) x1 x2
      beta_reduce at a
      omega

end RangeLIS.Curve.Low
