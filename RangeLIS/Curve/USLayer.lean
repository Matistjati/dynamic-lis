import RangeLIS.Curve.USSide
import RangeLIS.Curve.RLayerStatements

/-!
# One layer with its own version: `LayerS.Good` from R5

**Paper:** `lem:layer-solvers`.

R5: "for each nonempty input a live maximum of `W_i + C⁰`".  The version `LayerSolver.Is` belongs to the normalized weights; the live maximum of the name `i` has the weights `W_i(p) - f_i(x₀)`, and the scalar is added at the reading.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf (Dual.Roots Dual.Is Dual.LiveGood Dual.sign)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Table TableGood)
open RangeLIS.Curve.High (mx)
open DynLIS.CubeOuter (Price lg)

variable {n κ : ℕ}

/-- The version `q` belongs to the weights `w`: up to the scalar, on the pivots. -/
def LiveIs (K : Birth) (O : Origin) (C : Mat) (q : LiveVer) (w : ℤ → ℤ) : Prop := (K.X.i₀ ≤ q.1 ∧ q.1 ≤ K.X.i₁) ∧
  ∃ W G, Dual.Is (K.base q.1) K.right (O.b q.1) (O.G q.1) (O.g q.1) (O.u q.1) q.2.2 C W G ∧ ∀ p, K.X.p₀ ≤ p → p ≤ K.X.p₁ → w p = W p + q.2.1

/-- **The live maxima of all names are one old optimizer.** -/
theorem ownLive_good {P : Price} (h : Dual.LiveGood P) {K : Birth} {O : Origin} (hK : K.Good O n κ) {C : Mat} {rc : Entry} (hc : rc.Reads K.right C κ) : (ownLive K rc).Good K.right C (P.unit n κ) (LiveIs K O C) := by
  have L : ∀ i, K.X.i₀ ≤ i → i ≤ K.X.i₁ → (live (K.base i) rc).Good K.right C (P.unit n κ) fun R w => ∃ G, Dual.Is (K.base i) K.right (O.b i) (O.G i) (O.g i) (O.u i) R C w G := fun i i1 i2 => by
    obtain ⟨a1, a2, a3, a4⟩ := hK.axes i
    exact live_solver h (hK.base i i1 i2) (by rw [a1, a2]; exact hK.slab.pivots.2) (by rw [a3, a4]; exact hK.ends.2) hc
  constructor
  · rintro ⟨i, u, R⟩ w G ⟨⟨i1, i2⟩, W, G₁, hR, hw⟩ hG j hj
    have t : Top K.right W C (fun j => G j - u) := ⟨fun p j f => by have := hG.le p j f; have := hw p (feas_full.1 f).1.1 (feas_full.1 f).1.2; simp only at this ⊢; omega,
      fun j hj => by obtain ⟨p, f, e⟩ := hG.hit j hj; have := hw p (feas_full.1 f).1.1 (feas_full.1 f).1.2; exact ⟨p, f, by simp only at this ⊢; omega⟩⟩
    obtain ⟨r1, r2, r3, r4⟩ := (L i i1 i2).ask R W _ ⟨G₁, hR⟩ t j hj
    have e : {p | Wins K.right W C (fun j => G j - u) p j} = {p | Wins K.right w C G p j} := by
      ext p
      constructor <;> rintro ⟨f, k⟩ <;> refine ⟨f, ?_⟩ <;> have := hw p (feas_full.1 f).1.1 (feas_full.1 f).1.2 <;> simp only at this k ⊢ <;> omega
    rw [e] at r2 r3
    simp only [ownLive, val_bind, cost_bind, val_pure, cost_pure]
    exact ⟨by rw [r1]; ring, r2, r3, by omega⟩
  · rintro ⟨i, u, R⟩ w ⟨⟨i1, i2⟩, W, G₁, hR, hw⟩ up v v'
    obtain ⟨⟨G₂, r1⟩, r2⟩ := (L i i1 i2).shift R W ⟨G₁, hR⟩ up v v'
    simp only [ownLive, val_bind, cost_bind, val_pure, cost_pure]
    refine ⟨⟨⟨i1, i2⟩, _, G₂, r1, fun p p1 p2 => ?_⟩, by omega⟩
    have := hw p p1 p2
    simp only at this ⊢
    split_ifs <;> omega

/-- **R5 gives one layer of a high cell.**  `g`: the family; `A`, `C`: the legs at the reference; `A'`, `C'`: at the date in question. -/
def OwnLayerGood (P : Price) : Prop := ∀ (n κ κ' w m num : ℕ) (K : Birth) (O : Origin) (s : LayerSolver) (g A C A' C' : Mat) (rf ra rc : Entry) (R₀ : Dual.Roots) (Qa Qc : Screen) (z : Box) (Name : ℤ → Prop), K.Good O n κ →
  s.Is K O (rooted K.X.x₀ g) A C → rf.Reads K.X.left g κ → ra.Reads K.X.right A κ → rc.Reads K.right C κ → z = ⟨K.X.x₀, K.X.x₁, K.z₀, K.z₁⟩ → (∀ i, Name i → K.X.i₀ ≤ i ∧ i ≤ K.X.i₁) → P.unit n κ ≤ κ' →
  Qa.Good K.X.right (fun x p => A' x p - A x p) κ' w w → Qc.Good K.right (fun p j => C' p j - C p j) κ' w w → (∃ c ≤ w, c ≤ m ∧ Path K.X.right c A A') → (∃ c ≤ w, c ≤ m ∧ Path K.right c C C') →
  (ownLayer num K s rf ra rc R₀ Qa Qc).Good z Name g ⟨A', C', A, C⟩ κ' w m

theorem ownLayer_of {P₁ P₂ P₃ : Price} (h₁ : OwnSideGood P₁) (h₂ : Dual.LiveGood P₂) (h₃ : TableGood Table.Is P₃) {P : Price} (hP : ∀ n κ, P₁.unit n κ + P₂.unit n κ + P₃.unit n 0 + κ ≤ P.unit n κ) : OwnLayerGood P := by
  intro n κ κ' w m num K O s g A C A' C' rf ra rc R₀ Qa Qc z Name hK hs hf ha hc hz hN hk hQa hQc pa pc
  subst hz
  have k := (hP n κ).trans hk
  have own : OwnIs K.pick K.X s.J O.f O.A g A n κ := ⟨hK.slab, hK.pick, hK.names, hK.legs, hs.joint, (rooted_same _ _ _).rising hs.names, hs.legs⟩
  refine ⟨h₁ n κ κ' w m _ _ _ _ _ g A A A' rf ra Qa _ Name own hf ha (fun _ _ k => ⟨k, rfl⟩) hN (by omega) hQa pa, ⟨LiveIs K O C, (ownLive_good h₂ hK hc).mono (by omega), fun i hi => ?_⟩, hQc, pc⟩
  obtain ⟨i1, i2⟩ := hN i hi
  obtain ⟨F, t1, t2⟩ := hs.live
  obtain ⟨R, W, G, e, t3, t4⟩ := t2 i i1 i2
  have r := (h₃ _ n _ _ hK.slab.names.1 hK.slab.names.2).2 _ _ t1 i i1 i2
  have u := hf i K.X.x₀ (feas_full.2 ⟨⟨i1, i2⟩, le_rfl, hK.slab.sites.1⟩)
  have v : (ownVerT K s rf R₀ i).val = (i, g i K.X.x₀, R) := by simp only [ownVerT, val_bind, val_pure, u.1, r.1.1, e, Option.getD_some]
  refine ⟨?_, by have := u.2; have := r.1.2; simp only [ownLayer, ownVerT, cost_bind, cost_pure]; omega⟩
  show LiveIs K O C (ownVerT K s rf R₀ i).val _
  rw [v]
  refine ⟨⟨i1, i2⟩, W, G, t4, fun p p1 p2 => ?_⟩
  obtain ⟨x, fx, ex⟩ := t3.hit p (col_full.2 ⟨p1, p2⟩)
  have x' := (feas_full.1 fx).1
  have win : x ∈ Winners K.X.x₀ K.X.x₁ (fun x => g i x + A x p) := ⟨x', fun y y1 y2 => by
    have := t3.le y p (feas_full.2 ⟨⟨y1, y2⟩, p1, p2⟩)
    unfold rooted at this ex
    show g i y + A y p ≤ g i x + A x p
    omega⟩
  show mx K.X.x₀ K.X.x₁ (fun x => g i x + A x p) = _
  rw [mx_of_winner win]
  unfold rooted at ex
  simp only at ex ⊢
  omega

end RangeLIS.Curve
