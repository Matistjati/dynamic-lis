import RangeLIS.Curve.USSideDefs
import RangeLIS.Curve.RJointStatements
import RangeLIS.Curve.RSwapParts

/-!
# The first product of a term: own versions are right

**Paper:** `lem:joint`, `lem:layer-solvers`.

`Sw.Is.same`: the switches of R2 see only the differences of the weights of one name, so a version for the normalized weights serves the family itself.  `ownSide_good`: `Side.Good` from R2 (`JointGood`, `LineGood`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.Curve.High (mx Best First)
open DynLIS.CubeOuter (Price lg)

variable {n κ : ℕ}

/-! ### Maxima -/

theorem mx_of_winner {s t x : ℤ} {g : ℤ → ℤ} (h : x ∈ Winners s t g) : mx s t g = g x := by
  obtain ⟨y, y1, y2, e⟩ := High.mx_mem (f := g) (h.1.1.trans h.1.2)
  have := h.2 y y1 y2
  have := High.le_mx (f := g) h.1.1 h.1.2
  omega

theorem first_of_least {s t x : ℤ} {g : ℤ → ℤ} (h : IsLeast (Winners s t g) x) : First s t g x := ⟨h.1, fun _ hy => h.2 hy⟩

theorem winners_congr {s t : ℤ} {g g' : ℤ → ℤ} {c : ℤ} (h : ∀ x, s ≤ x → x ≤ t → g' x = g x + c) : Winners s t g' = Winners s t g := by
  ext x
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun y y1 y2 => ?_⟩ <;> have := h2 y y1 y2 <;> rw [h x h1.1 h1.2, h y y1 y2] at * <;> omega

theorem Solver.Good.congr {σ : Type} {O : Solver σ} {S : Shape} {M M' : Mat} {I : σ → (ℤ → ℤ) → Prop} (h : O.Good S M κ I) (e : ∀ p j, S.Feas p j → M' p j = M p j) : O.Good S M' κ I where
  ask s w G hs hG j hj := by
    have t : Top S w M G := ⟨fun z x f => by rw [← e z x f]; exact hG.le z x f, fun x hx => by obtain ⟨z, f, k⟩ := hG.hit x hx; exact ⟨z, f, by rw [← e z x f]; exact k⟩⟩
    have k : {p | Wins S w M' G p j} = {p | Wins S w M G p j} := by
      ext p
      exact ⟨fun ⟨a, b⟩ => ⟨a, by rw [← e p j a]; exact b⟩, fun ⟨a, b⟩ => ⟨a, by rw [e p j a]; exact b⟩⟩
    rw [k]
    exact h.ask s w G hs t j hj
  shift := h.shift

/-! ### Normalized weights -/

/-- The weights `g` of the names have the differences of `f` on the sites. -/
def SameDiff (X : Slab) (f g : Mat) : Prop := ∀ i u v, X.i₀ ≤ i → i ≤ X.i₁ → X.x₀ ≤ u → u ≤ X.x₁ → X.x₀ ≤ v → v ≤ X.x₁ → g i u - g i v = f i u - f i v

theorem rooted_same (X : Slab) (f : Mat) (x : ℤ) : SameDiff X (rooted x f) f := fun i u v _ _ _ _ _ _ => by unfold rooted; ring

theorem SameDiff.symm {X : Slab} {f g : Mat} (h : SameDiff X f g) : SameDiff X g f := fun i u v a b c d e k => (h i u v a b c d e k).symm

theorem SameDiff.rising {X : Slab} {f g : Mat} (h : SameDiff X f g) (hf : Rising X.left f) : Rising X.left g := by
  rw [Slab.left, rising_full] at *
  intro s t j k h1 h2 h3 h4 h5 h6
  have a := hf s t j k h1 h2 h3 h4 h5 h6
  have b := h s k j h1 (h2.trans h3) (h4.trans h5) h6 h4 (h5.trans h6)
  have c := h t k j (h1.trans h2) h3 (h4.trans h5) h6 h4 (h5.trans h6)
  omega

theorem rootedT_reads {X : Slab} {f : Mat} {rf : Entry} (hX : X.x₀ ≤ X.x₁) (h : rf.Reads X.left f κ) : (rootedT X.x₀ rf).Reads X.left (rooted X.x₀ f) (2 * κ) := fun i x k => by
  obtain ⟨a, b⟩ := feas_full.1 k
  have h1 := h i x k
  have h2 := h i X.x₀ (feas_full.2 ⟨a, le_rfl, hX⟩)
  simp only [rootedT, rooted, val_bind, val_pure, cost_bind, cost_pure, h1.1, h2.1]
  exact ⟨trivial, by have := h1.2; have := h2.2; omega⟩

/-- **The switches see only differences.** -/
theorem Sw.Is.same {C : Pick} {X : Slab} {f₀ A₀ f g A : Mat} (h : SameDiff X f g) : ∀ {J : Sw} {x y : ℤ}, X.x₀ ≤ x → y ≤ X.x₁ → J.Is C X f₀ A₀ f A x y → J.Is C X f₀ A₀ g A x y
  | .nil, x, y, hx, hy, k => fun u v u1 u2 v1 v2 => ⟨fun i i1 i2 => (h i u v i1 i2 (hx.trans u1) (u2.trans hy) (hx.trans v1) (v2.trans hy)).trans ((k u v u1 u2 v1 v2).1 i i1 i2), (k u v u1 u2 v1 v2).2⟩
  | .node lo hi l r, x, y, hx, hy, ⟨k1, k2, k3, ⟨F, k4, k5⟩, G, k6, k7⟩ => by
    have m1 : x ≤ (x + y) / 2 := by omega
    have m2 : (x + y) / 2 < y := by omega
    have th : ∀ tie i v, X.i₀ ≤ i → i ≤ X.i₁ → IsTh X f A tie x y i v → IsTh X g A tie x y i v := fun tie i v i1 i2 ⟨t1, t2⟩ => ⟨t1, fun p p1 p2 => (t2 p p1 p2).trans (by
      refine exists_congr fun w => and_congr_right fun hw => forall_congr' fun u => forall_congr' fun u1 => forall_congr' fun u2 => ?_
      have := h i u w i1 i2 (hx.trans u1) (by omega) (by omega) (by omega)
      exact or_congr ⟨fun _ => by omega, fun _ => by omega⟩ (and_congr_right fun _ => ⟨fun _ => by omega, fun _ => by omega⟩))⟩
    exact ⟨k1, Sw.Is.same h hx (by omega) k2, Sw.Is.same h (by omega) hy k3, ⟨F, k4, fun i i1 i2 => th _ i _ i1 i2 (k5 i i1 i2)⟩, G, k6, fun i i1 i2 => th _ i _ i1 i2 (k7 i i1 i2)⟩

/-! ### The first product -/

/-- What R2 keeps of one term: the oracle of the birth for `f₀`, `A₀`, the switches for the normalized weights and the matrix `A` at the reference. -/
structure OwnIs (C : Pick) (X : Slab) (J : Sw) (f₀ A₀ f A : Mat) (n κ : ℕ) : Prop where
  slab : X.Good n
  cold : C.Good X f₀ A₀ κ
  names₀ : Rising X.left f₀
  legs₀ : Rising X.right A₀
  joint : J.Is C X f₀ A₀ (rooted X.x₀ f) A X.x₀ X.x₁
  names : Rising X.left f
  legs : Rising X.right A

/-- **R2 gives the first product of a term**, on every part `S` of the slab: there `B` is the matrix at the reference and `B'` the one at the date in question. -/
def OwnSideGood (P : Price) : Prop := ∀ (n κ κ' w m : ℕ) (C : Pick) (X : Slab) (J : Sw) (f₀ A₀ f A B B' : Mat) (rf ra : Entry) (Q : Screen) (S : Shape) (Name : ℤ → Prop), OwnIs C X J f₀ A₀ f A n κ →
  rf.Reads X.left f κ → ra.Reads X.right A κ → (∀ x q, S.Feas x q → X.right.Feas x q ∧ A x q = B x q) → (∀ i, Name i → X.i₀ ≤ i ∧ i ≤ X.i₁) → P.unit n κ ≤ κ' →
  Q.Good S (fun x q => B' x q - B x q) κ' w w → (∃ c ≤ w, c ≤ m ∧ Path S c B B') → (ownSide C X rf ra J Q).Good S Name f B B' κ' w m

theorem asks_of {X : Slab} {S : Shape} {A B : Mat} (hS : ∀ x q, S.Feas x q → X.right.Feas x q ∧ A x q = B x q) {i s t q q' : ℤ} (hi : X.i₀ ≤ i ∧ i ≤ X.i₁) (hb : (⟨s, t, q, q'⟩ : Box).In S) :
    X.Asks i q s t ∧ q' ≤ X.p₁ := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hb
  simp only at h1 h2
  have a := feas_full.1 (hS s q (h3 s q ⟨⟨le_rfl, h1⟩, le_rfl, h2⟩)).1
  have b := feas_full.1 (hS t q' (h3 t q' ⟨⟨h1, le_rfl⟩, h2, le_rfl⟩)).1
  exact ⟨⟨hi, ⟨a.2.1, h2.trans b.2.2⟩, a.1.1, h1, b.1.2⟩, b.2.2⟩

theorem ownSide_of {P₁ P₂ : Price} (h₁ : JointGood P₁) (h₂ : LineGood P₂) {P : Price} (hP : ∀ n κ, P₁.unit n κ + P₂.unit n κ ≤ P.unit n κ) : OwnSideGood P := by
  intro n κ κ' w m C X J f₀ A₀ f A B B' rf ra Q S Name H hf ha hS hN hk hQ hp
  have k := (hP n κ).trans hk
  have J' := H.joint.same (rooted_same X f X.x₀) le_rfl le_rfl
  have asks := ((h₁ n κ X C f₀ A₀ H.slab H.cold H.names₀ H.legs₀).2 J f A rf ra J' H.names H.legs hf ha).1
  refine ⟨fun i q s t hi hb => ?_, fun i s t q q' hi hb => ?_, hQ, hp⟩
  · obtain ⟨a, -⟩ := asks_of hS (hN i hi) hb
    obtain ⟨r1, -, r3, r4⟩ := asks i q s t a
    have e : ∀ x, s ≤ x → x ≤ t → (fun x => f i x + A x q) x = (fun x => f i x + B x q) x + 0 := fun x x1 x2 => by
      have := (hS x q (hb.2 x q ⟨⟨x1, x2⟩, le_rfl, le_rfl⟩)).2
      simp only [this, add_zero]
    rw [winners_congr e] at r1
    refine ⟨?_, first_of_least r1, r4.trans (by omega)⟩
    rw [mx_of_winner r1.1]
    have := e _ r1.1.1.1 r1.1.1.2
    simp only [add_zero] at this
    exact r3.trans this
  · obtain ⟨a, q1⟩ := asks_of hS (hN i hi) hb
    obtain ⟨I, g1, g2, g3⟩ := h₂ n κ X C f₀ A₀ f A rf ra J H.slab H.cold H.names₀ H.legs₀ J' H.names H.legs hf ha i s t q q' a a.2.1.1 hb.1.2 q1
    exact ⟨I, (g1.mono (by omega)).congr fun x p k => ((hS x p (hb.2 x p (feas_full.1 k))).2).symm, g2, g3.trans (by omega)⟩

end RangeLIS.Curve
