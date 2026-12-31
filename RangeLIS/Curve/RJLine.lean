import RangeLIS.Curve.RJRepair
import RangeLIS.Curve.RStripe

/-!
# R2 for R3: one name with private changes is a `Solver`

**Paper:** `lem:joint`, `lem:new-maxima`.

"Use R3 with the implicit switch tree from R2 on the old restricted oracle" (R5; H3, step 1).  The joint solver at the present date is the cold oracle of a second tree with one name; "the increasing-differences condition is vacuous in that case".
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf (Dual.sign)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Cold Vec VecGood vecGood)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

theorem Entry.Reads.mono {r : Entry} {S : Shape} {M : Mat} {κ κ' : ℕ} (h : r.Reads S M κ) (hk : κ ≤ κ') : r.Reads S M κ' := fun z x f => ⟨(h z x f).1, (h z x f).2.trans hk⟩

theorem Pick.Good.mono {C : Pick} {X : Slab} {f A : Mat} {κ κ' : ℕ} (h : C.Good X f A κ) (hk : κ ≤ κ') : C.Good X f A κ' := fun i p s t a => ⟨(h i p s t a).1, (h i p s t a).2.1, (h i p s t a).2.2.trans hk⟩

/-- The winners of a column, in the words of `Wins`. -/
theorem winners_wins {s t q q' p : ℤ} {w G : ℤ → ℤ} {A : Mat} (hG : Top (full s t q q') w A G) (hp : q ≤ p ∧ p ≤ q') : Winners s t (fun x => w x + A x p) = {x | Wins (full s t q q') w A G x p} := by
  obtain ⟨z, z1, z2⟩ := hG.hit p (by simp only [Shape.Col, full]; omega)
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    have f := feas_full.2 (show (s ≤ x ∧ x ≤ t) ∧ q ≤ p ∧ p ≤ q' from ⟨h1, hp⟩)
    have := h2 z (feas_full.1 z1).1.1 (feas_full.1 z1).1.2
    exact ⟨f, le_antisymm (hG.le x p f) (by rw [← z2]; exact this)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(feas_full.1 h1).1, fun y y1 y2 => by beta_reduce; rw [h2]; exact hG.le y p (feas_full.2 ⟨⟨y1, y2⟩, hp⟩)⟩

/-- **One name with private changes is a solver for R3.** -/
def lineGood : {P // LineGood P} := by
  obtain ⟨P₁, h₁⟩ := vecGood
  obtain ⟨P₂, h₂⟩ := jointGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => P₂.unit n (P₂.unit n κ + κ + P₁.unit n 0) * 2 + P₁.unit n 0 := by cheap
  refine ⟨P, fun n κ X C f₀ A₀ f A rf ra J hX hC hf₀ hA₀ hJ hf hA h1 h2 i s t q q' ha hq hqq hq' => ?_⟩
  obtain ⟨hi, -, hs, hst, ht⟩ := ha
  have hn := hP n κ
  beta_reduce at hn
  set κ₃ := P₂.unit n κ + κ + P₁.unit n 0 with e₃
  have j := (h₂ n κ X C f₀ A₀ hX hC hf₀ hA₀).2 J f A rf ra hJ hf hA h1 h2
  set Y := X.line i s t q q' with hY
  set D := jointPick C X rf ra J with hD
  have gY : Y.Good n := ⟨⟨le_rfl, by simp only [hY, Slab.line]; omega⟩, ⟨hst, by have := hX.sites; simp only [hY, Slab.line]; omega, by
      have := hX.sites; simp only [hY, Slab.line]; omega⟩, ⟨hqq, by have := hX.pivots; simp only [hY, Slab.line]; omega⟩, hX.depth⟩
  have gA : Rising Y.right A := rising_full.2 fun u v a b h1 h2 h3 h4 h5 h6 => rising_full.1 hA u v a b (hs.trans h1) h2 (h3.trans ht) (hq.trans h4) h5 (h6.trans hq')
  have flat : ∀ w : ℤ → ℤ, Rising Y.left fun _ => w := fun w => rising_full.2 fun u v a b _ _ _ _ _ _ => by omega
  have gD : D.Good Y (fun _ => f i) A κ₃ := by
    intro i' p s' t' ⟨a1, a2, a3, a4, a5⟩
    simp only [hY, Slab.line] at a1 a2 a3 a5
    obtain rfl : i' = i := by omega
    have a := j.1 i' p s' t' ⟨hi, ⟨hq.trans a2.1, a2.2.trans hq'⟩, hs.trans a3, a4, a5.trans ht⟩
    refine ⟨a.1, a.2.1, ?_⟩
    simp only [hD, jointPick, cost_bind, cost_pure]
    have := a.2.2.2; omega
  have K := h₂ n κ₃ Y D (fun _ => f i) A gY gD (flat _) gA
  have rA : ra.Reads Y.right A κ₃ := fun x p k => by
    have k' := feas_full.1 k
    simp only [hY, Slab.line] at k'
    have := h2 x p (feas_full.2 ⟨⟨hs.trans k'.1.1, k'.1.2.trans ht⟩, hq.trans k'.2.1, k'.2.2.trans hq'⟩)
    exact ⟨this.1, this.2.trans (by omega)⟩
  have hst' : t - s ≤ n := by have := gY.sites; simp only [hY, Slab.line] at this; omega
  have V := h₁ n 0 s t zeroCold _ hst hst' zero_reads
  have rW : ∀ (v : Vec) (F w : ℤ → ℤ), Vec.Is False (fun _ => 0) s t v F → (∀ x, s ≤ x → x ≤ t → w x = f i x + F x) →
      Entry.Reads (fun _ x => do let u ← rf i x; let v ← v.get zeroCold x; return u + v) Y.left (fun _ => w) κ₃ := fun v F w hv hw _ x k => by
    have k' := (feas_full.1 k).2
    simp only [hY, Slab.line] at k'
    have a := h1 i x (feas_full.2 ⟨hi, hs.trans k'.1, k'.2.trans ht⟩)
    have b := (V.2 False v F (fun h => h.elim) hv).1 x k'.1 k'.2
    refine ⟨by simp only [val_bind, val_pure, a.1, b.1, hw x k'.1 k'.2], ?_⟩
    have := a.2; have := b.2
    simp only [cost_bind, cost_pure]; omega
  refine ⟨fun W w => (∃ F, Vec.Is False (fun _ => 0) s t W.1 F ∧ ∀ x, s ≤ x → x ≤ t → w x = f i x + F x) ∧ W.2.Is D Y (fun _ => f i) A (fun _ => w) A s t, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro W w G ⟨⟨F, w1, w2⟩, w3⟩ hG p hp
    have hp' : q ≤ p ∧ p ≤ q' := by simp only [Shape.Col, full] at hp; omega
    have a := (K.2 W.2 (fun _ => w) A _ ra w3 (flat w) gA (rW W.1 F w w1 w2) rA).1 i p s t ⟨⟨le_rfl, le_rfl⟩, hp', le_rfl, hst, le_rfl⟩
    have e := winners_wins hG hp'
    obtain ⟨a1, a2, a3, a4⟩ := a
    beta_reduce at a1 a2
    rw [e] at a1 a2
    exact ⟨a3.trans a1.1.2, a1, a2, a4.trans (by omega)⟩
  · rintro W w ⟨⟨F, w1, w2⟩, w3⟩ up v v'
    have b := (V.2 False W.1 F (fun h => h.elim) w1).2.1 v v' (if up then 1 else -1)
    have w2' : ∀ x, s ≤ x → x ≤ t → (if v ≤ x ∧ x ≤ v' then w x + Dual.sign up else w x) = f i x + (if v ≤ x ∧ x ≤ v' then F x + (if up then 1 else -1) else F x) := fun x x1 x2 => by
      have := w2 x x1 x2
      have e : Dual.sign up = if up then 1 else -1 := rfl
      rw [e]; split_ifs <;> omega
    have a := (K.2 W.2 (fun _ => w) A _ ra w3 (flat w) gA (rW W.1 F w w1 w2) rA).2 (fun _ x => if v ≤ x ∧ x ≤ v' then w x + Dual.sign up else w x) A _ ra [(i, v, v', if up then 1 else -1)] []
      (fun u hu => by obtain rfl := List.mem_singleton.1 hu; exact ⟨le_rfl, le_rfl⟩) (fun u hu => absurd hu List.not_mem_nil) (flat _) gA (rW _ _ _ b.1 w2') rA (fun i' x k => by
        have k' := (feas_full.1 k).1
        simp only [hY, Slab.line] at k'
        obtain rfl : i' = i := by omega
        have e : Dual.sign up = if up then 1 else -1 := rfl
        simp only [nameLine, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, true_and, e]; split_ifs <;> omega) (fun x p _ => by simp only [nameLine, List.map_nil, List.sum_nil, add_zero])
    refine ⟨⟨⟨_, b.1, w2'⟩, a.1⟩, ?_⟩
    have a2 := a.2; have b2 := b.2
    simp only [List.length_cons, List.length_nil] at a2
    show ((lineSolver C X rf ra J i s t q q').shift W up v v').cost ≤ _
    have e : ((lineSolver C X rf ra J i s t q q').shift W up v v').cost = (W.1.add zeroCold v v' (if up then 1 else -1)).cost + ((jointSetT D Y (fun _ x => do
      let u ← rf i x; let y ← (W.1.add zeroCold v v' (if up then 1 else -1)).val.get zeroCold x; return u + y) ra W.2 [(i, v, v', if up then 1 else -1)] []).cost + 0) := rfl
    omega
  · exact ⟨⟨_, V.1.1 False, fun x _ _ => by simp⟩, fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  · have := V.1.2
    simp only [lineStart, cost_bind, cost_pure]; omega

end RangeLIS.Curve
