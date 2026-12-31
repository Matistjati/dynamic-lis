import RangeLIS.Curve.USSide
import RangeLIS.Curve.OTermStatements

/-!
# Terms with the versions of an opening

**Paper:** `lem:joint`, `lem:layer-solvers`.

O3: "Keep persistent tree versions only for effective changes in a term. Index them by name"; O4: "At an artificial opening use the direct old family and the retained versions".  Every name has a version of its own, with the weights `f_i(x) - f_i(x₀)`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf (Dual.sign)
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.Curve.High (mx mx_add)
open RangeLIS.Curve.Low (OneIs Drops OneReads TwoReads)
open DynLIS.CubeOuter (Price lg)

variable {n κ : ℕ}

/-- **O3 gives the first product of a term**, on every part `S` of the slab. -/
def LentSideGood (P : Price) : Prop := ∀ (n κ κ' w m : ℕ) (X : Slab) (V : ℤ → Steps (Vec × Sw)) (f A B B' : Mat) (rf ra : Entry) (Q : Screen) (S : Shape) (Name : ℤ → Prop), X.Good n → Drops ra X A κ →
  (∀ i, Name i → OneIs ra X A (V i).val (rooted X.x₀ f i) ∧ (V i).cost ≤ κ) → (∀ i x, Name i → X.x₀ ≤ x → x ≤ X.x₁ → (rf i x).val = f i x ∧ (rf i x).cost ≤ κ) →
  (∀ x q, S.Feas x q → X.right.Feas x q ∧ A x q = B x q) → P.unit n κ ≤ κ' →
  Q.Good S (fun x q => B' x q - B x q) κ' w w → (∃ c ≤ w, c ≤ m ∧ Path S c B B') → (lentSide X V rf ra Q).Good S Name f B B' κ' w m

/-- One name has increasing differences. -/
theorem single_rising {X : Slab} (h : X.i₀ = 0 ∧ X.i₁ = 0) (g : ℤ → ℤ) : Rising X.left fun _ => g := by
  have _ := h
  rw [Slab.left, rising_full]
  intros; exact (add_comm _ _).le

theorem lentSide_of {P₁ P₂ : Price} (h₁ : OneReads P₁) (h₂ : LineGood P₂) {P : Price} (hP : ∀ n κ, P₁.unit n κ + 2 * κ + P₂.unit n (P₁.unit n κ + 2 * κ) ≤ P.unit n κ) : LentSideGood P := by
  intro n κ κ' w m X V f A B B' rf ra Q S Name hX hd hV hf hS hk hQ hp
  have k := (hP n κ).trans hk
  have ask : ∀ i, Name i → ∀ q s t, X.Asks 0 q s t → let r := Low.oneAskT ra X (V i).val q s t
      IsLeast (Winners s t fun x => f i x + A x q) r.val.2.1 ∧ IsGreatest (Winners s t fun x => f i x + A x q) r.val.2.2 ∧ r.val.1 + f i X.x₀ = f i r.val.2.1 + A r.val.2.1 q ∧ r.cost ≤ P₁.unit n κ := fun i hi q s t a => by
    obtain ⟨r1, r2, r3, r4⟩ := ((h₁ n κ ra X A hX hd).2.2 _ _ (hV i hi).1).1 q s t a
    have e : ∀ x, s ≤ x → x ≤ t → (fun x => f i x + A x q) x = (fun x => rooted X.x₀ f i x + A x q) x + f i X.x₀ := fun x _ _ => by simp only [rooted]; ring
    rw [winners_congr e]
    refine ⟨r1, r2, ?_, r4⟩
    simp only [r3, rooted]; ring
  have fits : ∀ {i s t q q' : ℤ}, (⟨s, t, q, q'⟩ : Box).In S → X.Asks 0 q s t ∧ q' ≤ X.p₁ := fun {i s t q q'} hb => asks_of (B := B) hS (by have := hd.one; omega) hb
  refine ⟨fun i q s t hi hb => ?_, fun i s t q q' hi hb => ?_, hQ, hp⟩
  · obtain ⟨a, -⟩ := fits (i := i) hb
    obtain ⟨r1, -, r3, r4⟩ := ask i hi q s t a
    have u := hf i X.x₀ hi le_rfl hX.sites.1
    have e : ∀ x, s ≤ x → x ≤ t → (fun x => f i x + A x q) x = (fun x => f i x + B x q) x + 0 := fun x x1 x2 => by
      have := (hS x q (hb.2 x q ⟨⟨x1, x2⟩, le_rfl, le_rfl⟩)).2
      simp only [this, add_zero]
    rw [winners_congr e] at r1
    have e' := e _ r1.1.1.1 r1.1.1.2
    simp only [add_zero] at e'
    simp only [lentSide, val_bind, val_pure, cost_bind, cost_pure, u.1]
    refine ⟨?_, first_of_least r1, by have := (hV i hi).2; have := u.2; omega⟩
    rw [mx_of_winner r1.1]
    exact r3.trans e'
  · obtain ⟨a, q1⟩ := fits (i := i) hb
    set C : Pick := fun _ q s t => do
      let W ← V i
      let r ← Low.oneAskT ra X W q s t
      return r.2 with eC
    have cold : C.Good X (fun _ => f i) A (P₁.unit n κ + 2 * κ) := fun i' q s t a => by
      have i0 : i' = 0 := by have := hd.one; have := a.1; omega
      subst i0
      obtain ⟨r1, r2, -, r4⟩ := ask i hi q s t a
      exact ⟨r1, r2, by have := (hV i hi).2; simp only [eC, cost_bind, cost_pure]; omega⟩
    have rf' : Entry.Reads (fun _ x => rf i x) X.left (fun _ => f i) (P₁.unit n κ + 2 * κ) := fun _ x h => by
      have := hf i x hi (feas_full.1 h).2.1 (feas_full.1 h).2.2; exact ⟨this.1, this.2.trans (by omega)⟩
    obtain ⟨I, g1, g2, g3⟩ := h₂ n _ X C (fun _ => f i) A (fun _ => f i) A (fun _ x => rf i x) ra .nil hX cold (single_rising hd.one _) hd.rising (fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
      (single_rising hd.one _) hd.rising rf' (fun z x h => ⟨(hd.reads z x h).1, by have := (hd.reads z x h).2; omega⟩) 0 s t q q' a a.2.1.1 hb.1.2 q1
    exact ⟨I, (g1.mono (by omega)).congr fun x p k => ((hS x p (hb.2 x p (feas_full.1 k))).2).symm, g2, g3.trans (by omega)⟩

/-! ### Layers -/

/-- **O3 gives one layer of a high cell.** -/
def LentLayerGood (P : Price) : Prop := ∀ (n κ κ' w m num : ℕ) (T : Low.Layered) (V : ℤ → Steps Low.Ver) (f A C A' C' : Mat) (h : ℤ → ℤ) (W : ℤ) (rf : Entry) (Qa Qc : Screen) (z : Box) (Name : ℤ → Prop), T.Fits A C h n κ W →
  (∀ i, Name i → T.Is A C (V i).val (rooted T.x₀ f i) ∧ (V i).cost ≤ κ) → (∀ i x, Name i → T.x₀ ≤ x → x ≤ T.x₁ → (rf i x).val = f i x ∧ (rf i x).cost ≤ κ) → z = ⟨T.x₀, T.x₁, T.z₀, T.z₁⟩ → P.unit n κ ≤ κ' →
  Qa.Good T.slab.right (fun x p => A' x p - A x p) κ' w w → Qc.Good T.right (fun p j => C' p j - C p j) κ' w w → (∃ c ≤ w, c ≤ m ∧ Path T.slab.right c A A') → (∃ c ≤ w, c ≤ m ∧ Path T.right c C C') →
  (lentLayer num T V rf Qa Qc).Good z Name f ⟨A', C', A, C⟩ κ' w m

theorem lentLayer_of {P₁ P₂ : Price} (h₁ : LentSideGood P₁) (h₂ : TwoReads P₂) {P : Price} (hP : ∀ n κ, P₁.unit n κ + P₂.unit n κ + 2 * κ ≤ P.unit n κ) : LentLayerGood P := by
  intro n κ κ' w m num T V f A C A' C' h W rf Qa Qc z Name hT hV hf hz hk hQa hQc pa pc
  subst hz
  have k := (hP n κ).trans hk
  obtain ⟨I, g1, g2⟩ := h₂ n κ T A C h W hT
  have x01 : T.x₀ ≤ T.x₁ := hT.slab.sites.1
  refine ⟨h₁ n κ κ' w m T.slab _ f A A A' rf T.a Qa _ Name hT.slab hT.drops (fun i hi => ⟨(hV i hi).1.one, (hV i hi).2⟩) hf (fun _ _ k => ⟨k, rfl⟩) (by omega) hQa pa,
    ⟨fun q w => ∃ w', I q.2 w' ∧ ∀ p, w p = w' p + q.1, ⟨?_, ?_⟩, fun i hi => ?_⟩, hQc, pc⟩
  · rintro ⟨u, q⟩ w G ⟨w', hq, hw⟩ hG' j hj
    have hG : Top T.right w C G := hG'
    have t : Top T.right w' C (fun j => G j - u) := ⟨fun p j f => by have := hG.le p j f; have := hw p; simp only at this ⊢; omega,
      fun j hj => by obtain ⟨p, f, e⟩ := hG.hit j hj; have := hw p; exact ⟨p, f, by simp only at this ⊢; omega⟩⟩
    obtain ⟨r1, r2, r3, r4⟩ := g1.ask q w' _ hq t j hj
    have e : {p | Wins T.right w' C (fun j => G j - u) p j} = {p | Wins T.right w C G p j} := by
      ext p
      constructor <;> rintro ⟨f, k⟩ <;> refine ⟨f, ?_⟩ <;> have := hw p <;> simp only at this k ⊢ <;> omega
    rw [e] at r2 r3
    simp only [lentLayer, lentLive, val_bind, cost_bind, val_pure, cost_pure]
    exact ⟨by rw [r1]; ring, r2, r3, by omega⟩
  · rintro ⟨u, q⟩ w ⟨w', hq, hw⟩ up v v'
    obtain ⟨r1, r2⟩ := g1.shift q w' hq up v v'
    simp only [lentLayer, lentLive, val_bind, cost_bind, val_pure, cost_pure]
    refine ⟨⟨_, r1, fun p => ?_⟩, by omega⟩
    have := hw p
    simp only at this ⊢
    split_ifs <;> omega
  · obtain ⟨v1, v2⟩ := hV i hi
    obtain ⟨t1, t2⟩ := g2 _ _ v1
    have u := hf i T.x₀ hi le_rfl x01
    simp only [lentLayer, lentVerT, val_bind, cost_bind, val_pure, cost_pure, u.1]
    refine ⟨⟨_, t1, fun p => ?_⟩, by have := u.2; omega⟩
    have := mx_add (f := fun x => rooted T.x₀ f i x + A x p) (g := fun x => f i x + A x p) (c := f i T.x₀) x01 fun x _ _ => by simp only [rooted]; ring
    exact this

end RangeLIS.Curve
