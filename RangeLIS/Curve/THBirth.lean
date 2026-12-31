import RangeLIS.Curve.THTrees

/-!
# One layer of a large high cell: the birth of the trees, and their price

**Paper:** `lem:adoptions`, `lem:edges`, `lem:endpoints`.

* `trees_birth`: `layerT` stores version `0`: the four trees of T2 for the direct profiles at the birth.
* `treesT_cost`: the four trees cost `≲ 1 + r`, at the birth and at each adoption.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Curve.Little (Log Lay)
open DynLIS.CubeOuter (Price lg)

variable {A : Maker} {fx : Fix} {z : Box} {tms : ℕ → ℕ}

theorem _root_.RangeLIS.Curve.Little.Log.start_is {α : Type} {n : ℕ} {date : ℕ → ℕ} (hm : StrictMono date) (x : α) : (Log.start n (date 0) x).val.Is n date (fun _ => x) ∧ (Log.start n (date 0) x).val.size = 0 ∧ (Log.start n (date 0) x).cost ≤ Log.price.1.unit n 0 :=
  (Log.price.2 α n).1 (date 0) x date (fun _ => x) hm rfl rfl

/-- The log of a leg at its birth. -/
theorem flankT_log (fx : Fix) (p : ℕ) (J : Place) (n₀ n₁ c₀ c₁ : ℤ) (V : List Point) (S : DynLIS.CubeBlock.K4.Snap) (Z : List Point) :
    ∃ v, (flankT (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).val.log = (Log.start fx.sd.n J.D₀ v).val := by
  simp only [flankT, val_bind, val_pure]
  exact ⟨_, rfl⟩

/-- **The birth**: the trees of T2 for the direct profiles. -/
theorem trees_birth (hm : StrictMono tms) (p : ℕ) (Z P : List Point) : let L := (layerT (A := A) fx z p (tms 0) Z P).val
    L.TreesGood fx z tms ∧ L.trees.size = 0 ∧ L.lay = (layT fx.I.a fx.I.b z Z P).val := by
  have form : ∃ (one two : Flank A) (v₁ v₂ : Ver) (d : Log Trees), one.log = (Log.start fx.sd.n (tms 0) v₁).val ∧ two.log = (Log.start fx.sd.n (tms 0) v₂).val ∧
      let L : Layer A := ⟨(layT fx.I.a fx.I.b z Z P).val, one, two, d⟩
      (layerT (A := A) fx z p (tms 0) Z P).val = { L with trees := (Log.start fx.sd.n (tms 0) (treesT z L.lay (L.readA fx (tms 0)) (L.readC fx (tms 0))).val).val } := by
    simp only [layerT, val_bind, val_pure]
    obtain ⟨v₂, e₂⟩ := flankT_log (A := A) fx p (placeTwo fx z (tms 0)) 0 (layT fx.I.a fx.I.b z Z P).val.last z.c₁ z.c₂ P (legsReadT fx.I.a fx.I.b z.r₁ z.c₂ Z P).val.C Z
    obtain ⟨v₁, e₁⟩ := flankT_log (A := A) fx p (placeOne fx z (tms 0)) (-(layT fx.I.a fx.I.b z Z P).val.last) 0 (fx.sd.n - z.r₂) (fx.sd.n - z.r₁) _ (legsReadT fx.I.a fx.I.b z.r₁ z.c₂ Z P).val.A _
    exact ⟨_, _, v₁, v₂, _, e₁, e₂, rfl⟩
  obtain ⟨one, two, v₁, v₂, d, e₁, e₂, e⟩ := form
  intro L
  have e' : L = _ := e
  obtain ⟨a1, a2, -⟩ := Log.start_is (n := fx.sd.n) hm v₁
  obtain ⟨b1, b2, -⟩ := Log.start_is (n := fx.sd.n) hm v₂
  obtain ⟨c1, c2, -⟩ := Log.start_is (n := fx.sd.n) hm (treesT z (layT fx.I.a fx.I.b z Z P).val ((⟨(layT fx.I.a fx.I.b z Z P).val, one, two, d⟩ : Layer A).readA fx (tms 0)) ((⟨(layT fx.I.a fx.I.b z Z P).val, one, two, d⟩ : Layer A).readC fx (tms 0))).val
  rw [e']
  have a1' : one.log.Is fx.sd.n tms fun _ => v₁ := by rw [e₁]; exact a1
  have b1' : two.log.Is fx.sd.n tms fun _ => v₂ := by rw [e₂]; exact b1
  refine ⟨⟨⟨?_, ?_⟩, ⟨_, a1'⟩, ⟨_, b1'⟩, ⟨_, c1, fun i hi a s => ?_⟩⟩, c2, rfl⟩
  · show one.log.size = _; rw [e₁]; exact a2.trans c2.symm
  · show two.log.size = _; rw [e₂]; exact b2.trans c2.symm
  · have : i = 0 := Nat.le_zero.1 (hi.trans c2.le)
    subst this
    exact treesT_at _ _ _ _ _ _

/-- **The price of the four trees**, `≲ 1 + r`, for legs that are read at the price `κ`. -/
theorem treesT_cost {PE : Price} (hE : EdgeTreeGood PE) {n κ : ℕ} {l : Lay} {MA MC : Mat} {ra rc : Entry} (hA : ra.Reads (full z.r₁ z.r₂ 0 l.last) MA κ) (hC : rc.Reads (full 0 l.last z.c₁ z.c₂) MC κ)
    (rA : Rising (full z.r₁ z.r₂ 0 l.last) MA) (rC : Rising (full 0 l.last z.c₁ z.c₂) MC) (hz : z.r₁ ≤ z.r₂ ∧ z.c₁ ≤ z.c₂) (hn : z.r₂ - z.r₁ ≤ n ∧ z.c₂ - z.c₁ ≤ n ∧ l.last ≤ n) (hb : ∀ s, 0 ≤ l.end_ false s ∧ l.end_ true s ≤ l.last) :
    (treesT z l ra rc).cost ≤ 4 * ((PE.unit n κ + 9) * (l.ps.size + 1)) := by
  have one : ∀ a s, (edgeOf z l ra rc a s).cost ≤ (PE.unit n κ + 9) * (l.ps.size + 1) := fun a s => by
    have big : 9 ≤ (PE.unit n κ + 9) * (l.ps.size + 1) := by nlinarith [Nat.zero_le (PE.unit n κ), Nat.zero_le l.ps.size]
    have le : ∀ r : ℤ, r ≤ l.last → PE.unit n κ * (r.toNat + 1) ≤ (PE.unit n κ + 9) * (l.ps.size + 1) := fun r hr => Nat.mul_le_mul (by omega) (by unfold Lay.last at hr; omega)
    obtain ⟨b1, b2⟩ := hb s
    cases a with
    | false =>
      change (edgeTreeT (l.end_ false s) l.last z.c₁ z.c₂ (fun p => ra (ends z false s) p) rc).cost ≤ _
      by_cases h : l.end_ false s ≤ l.last
      · have e : z.r₁ ≤ ends z false s ∧ ends z false s ≤ z.r₂ := by cases s <;> simp [ends, hz.1]
        exact ((hE n κ _ _ z.c₁ z.c₂ _ _ (fun p => MA (ends z false s) p) MC h (by omega) hz.2 hn.2.1 (rising_full.2 fun u v a b h1 h2 h3 h4 h5 h6 => rising_full.1 rC u v a b (by omega) h2 h3 h4 h5 h6)
          (fun p h1 h2 => hA _ _ (feas_full.2 ⟨e, by omega, h2⟩)) fun p j f => hC p j (by have := feas_full.1 f; exact feas_full.2 ⟨⟨by omega, this.1.2⟩, this.2⟩)).2).trans (le _ (by omega))
      · exact (Little.edge_empty (not_le.1 h) _ _ _ _).trans big
    | true =>
      change (edgeTreeT (-l.end_ true s) (-0) (-z.r₂) (-z.r₁) (fun p => rc (-p) (ends z true s)) fun p x => ra (-x) (-p)).cost ≤ _
      by_cases h : -l.end_ true s ≤ -0
      · have e : z.c₁ ≤ ends z true s ∧ ends z true s ≤ z.c₂ := by cases s <;> simp [ends, hz.2]
        have rB := rising_full.1 (back_rising rA)
        exact ((hE n κ _ _ (-z.r₂) (-z.r₁) _ _ (fun p => MC (-p) (ends z true s)) (back MA) h (by omega) (by omega) (by omega)
          (rising_full.2 fun u v a b h1 h2 h3 h4 h5 h6 => rB u v a b (by omega) h2 h3 h4 h5 h6)
          (fun p h1 h2 => hC _ _ (feas_full.2 ⟨by omega, e⟩)) fun p x f => hA _ _ (by have := feas_full.1 f; exact feas_full.2 ⟨by omega, by omega, by omega⟩)).2).trans (le _ (by omega))
      · exact (Little.edge_empty (not_le.1 h) _ _ _ _).trans big
  have := one false false; have := one false true; have := one true false; have := one true true
  simp only [treesT, cost_bind, cost_pure]
  omega

end RangeLIS.Curve.Ind.Tall
