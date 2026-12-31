import RangeLIS.Curve.USCell
import RangeLIS.Curve.USViewDefs

/-!
# One layer in an own version

**Paper:** `lem:joint`, `lem:layer-solvers`.

`ownLayerT_of`: a layer version (R5), or a layer as at its birth (O4, "There is no loop over names"), offers what a term of P1 needs.  `viaS_good`: nothing changes if versions of two kinds are put together.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.BelowHalf (Dual.LiveGood Dual.start)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top)
open RangeLIS.BelowHalf.Store (Vec Table TableGood)
open RangeLIS.Curve.High (mx)
open DynLIS.CubeOuter (Price)

variable {n κ : ℕ}

/-- **The version is right**: the solver of R5, or nothing has changed since the birth. -/
def LayVer.Is (x : LayVer) (O : Origin) (f A C : Mat) : Prop := match x.s with
  | some s => s.Is x.K O f A C
  | none => (∀ i y, x.K.X.left.Feas i y → O.f i y = f i y) ∧ (∀ y p, x.K.X.right.Feas y p → O.A y p = A y p) ∧ ∀ p j, x.K.right.Feas p j → O.C p j = C p j

/-- The first product of a name, up to its scalar. -/
theorem live_name {K : Birth} {O : Origin} {g A C : Mat} {i : ℤ} {R : BelowHalf.Dual.Roots} (hi : K.X.i₀ ≤ i ∧ i ≤ K.X.i₁) (h : NameIs K O (rooted K.X.x₀ g) A C i R) :
    LiveIs K O C (i, g i K.X.x₀, R) fun p => mx K.X.x₀ K.X.x₁ fun x => g i x + A x p := by
  obtain ⟨W, G, t3, t4⟩ := h
  refine ⟨hi, W, G, t4, fun p p1 p2 => ?_⟩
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

/-- **R5 or O4, one layer.** -/
def OwnLayerTGood (P : Price) : Prop := ∀ (n κ κ' w m num : ℕ) (x : LayVer) (O : Origin) (g A C A' C' : Mat) (rf ra rc : Entry) (Qa Qc : Screen) (z : Box) (Name : ℤ → Prop), x.K.Good O n κ →
  x.Is O (rooted x.K.X.x₀ g) A C → rf.Reads x.K.X.left g κ → ra.Reads x.K.X.right A κ → rc.Reads x.K.right C κ → z = ⟨x.K.X.x₀, x.K.X.x₁, x.K.z₀, x.K.z₁⟩ → (∀ i, Name i → x.K.X.i₀ ≤ i ∧ i ≤ x.K.X.i₁) → P.unit n κ ≤ κ' →
  Qa.Good x.K.X.right (fun x p => A' x p - A x p) κ' w w → Qc.Good x.K.right (fun p j => C' p j - C p j) κ' w w → (∃ c ≤ w, c ≤ m ∧ Path x.K.X.right c A A') → (∃ c ≤ w, c ≤ m ∧ Path x.K.right c C C') →
  (ownLayerT num x rf ra rc Qa Qc).Good z Name g ⟨A', C', A, C⟩ κ' w m

theorem ownLayerT_of {P₁ P₂ P₃ : Price} (h₁ : OwnSideGood P₁) (h₂ : Dual.LiveGood P₂) (h₃ : OwnLayerGood P₃) {P : Price} (hP : ∀ n κ, P₁.unit n κ + P₂.unit n κ + P₂.unit n 0 + P₃.unit n κ + κ ≤ P.unit n κ) : OwnLayerTGood P := by
  intro n κ κ' w m num x O g A C A' C' rf ra rc Qa Qc z Name hK hs hf ha hc hz hN hk hQa hQc pa pc
  have k := (hP n κ).trans hk
  obtain ⟨K, v, s⟩ := x
  cases s with
  | some s => exact h₃ n κ κ' w m num K O s g A C A' C' rf ra rc noRoots Qa Qc z Name hK hs hf ha hc hz hN (by omega) hQa hQc pa pc
  | none =>
    subst hz
    obtain ⟨e1, e2, e3⟩ : (∀ i y, K.X.left.Feas i y → O.f i y = rooted K.X.x₀ g i y) ∧ (∀ y p, K.X.right.Feas y p → O.A y p = A y p) ∧ ∀ p j, K.right.Feas p j → O.C p j = C p j := hs
    have r1 : Rising K.X.left (rooted K.X.x₀ g) := rising_congr hK.names fun i y f => (e1 i y f).symm
    have r2 : Rising K.X.right A := rising_congr hK.legs fun i y f => (e2 i y f).symm
    have own : OwnIs K.pick K.X .nil O.f O.A g A n κ := ⟨hK.slab, hK.pick, hK.names, hK.legs,
      fun u v u1 u2 v1 v2 => ⟨fun i i1 i2 => by rw [e1 i u (feas_full.2 ⟨⟨i1, i2⟩, u1, u2⟩), e1 i v (feas_full.2 ⟨⟨i1, i2⟩, v1, v2⟩)], fun p p1 p2 => by rw [e2 u p (feas_full.2 ⟨⟨u1, u2⟩, p1, p2⟩), e2 v p (feas_full.2 ⟨⟨v1, v2⟩, p1, p2⟩)]⟩,
      (rooted_same _ _ _).rising r1, r2⟩
    refine ⟨h₁ n κ κ' w m _ _ _ _ _ g A A A' rf ra Qa _ Name own hf ha (fun _ _ k => ⟨k, rfl⟩) hN (by omega) hQa pa, ⟨LiveIs K O C, (ownLive_good h₂ hK hc).mono (by omega), fun i hi => ?_⟩, hQc, pc⟩
    obtain ⟨i1, i2⟩ := hN i hi
    obtain ⟨b1, b2, b3, b4⟩ := hK.axes i
    obtain ⟨st, st'⟩ := (h₂ n κ (K.base i) K.right O.C (O.b i) (O.G i) (O.g i) (O.u i) (hK.base i i1 i2) (by rw [b1, b2]; exact hK.slab.pivots.2) (by rw [b3, b4]; exact hK.ends.2)).1
    have u := hf i K.X.x₀ (feas_full.2 ⟨⟨i1, i2⟩, le_rfl, hK.slab.sites.1⟩)
    set prog : Steps LiveVer := do
      let u ← rf i K.X.x₀
      let R ← Dual.start (K.base i)
      return (i, u, R) with ep
    have v' : prog.val = (i, g i K.X.x₀, (Dual.start (K.base i)).val) := by simp only [ep, val_bind, val_pure, u.1]
    refine ⟨?_, by show prog.cost ≤ κ'; have := u.2; simp only [ep, cost_bind, cost_pure]; omega⟩
    show LiveIs K O C prog.val _
    rw [v']
    exact live_name ⟨i1, i2⟩ ⟨O.b i, O.G i, top_congr' (hK.first i i1 i2) fun x p f => by rw [e1 i x (feas_full.2 ⟨⟨i1, i2⟩, (feas_full.1 f).1⟩), e2 x p f], live_congr st fun p j f => (e3 p j f).symm⟩

/-! ### Versions of two kinds -/

theorem via_good {α β : Type} {O : Solver α} {S : Shape} {M : Mat} {I : α → (ℤ → ℤ) → Prop} (h : O.Good S M κ I) {p : β → Option α} {e : α → β} (he : ∀ a, p (e a) = some a) : (Solver.via O p e).Good S M κ fun b w => ∃ a, b = e a ∧ I a w := by
  constructor
  · rintro _ w G ⟨a, rfl, ha⟩ hG j hj
    simp only [Solver.via, he]
    exact h.ask a w G ha hG j hj
  · rintro _ w ⟨a, rfl, ha⟩ up v v'
    simp only [Solver.via, he]
    obtain ⟨r1, r2⟩ := h.shift a w ha up v v'
    exact ⟨⟨_, rfl, r1⟩, by simp only [cost_bind, cost_pure]; omega⟩

theorem viaS_good {α β τ : Type} {Y : One.LayerS α τ} {z : Box} {Name : ℤ → Prop} {f : Mat} {L : High.Legs} {w m : ℕ} (h : Y.Good z Name f L κ w m) {p : β → Option α} {e : α → β} (he : ∀ a, p (e a) = some a) : (viaS p e Y).Good z Name f L κ w m := by
  obtain ⟨I, h1, h2⟩ := h.old
  refine ⟨h.first, ⟨_, via_good h1 he, fun i hi => ?_⟩, h.last, h.path⟩
  obtain ⟨a, b⟩ := h2 i hi
  refine ⟨⟨_, by simp only [viaS, val_bind, val_pure], a⟩, by simp only [viaS, cost_bind, cost_pure]; omega⟩

end RangeLIS.Curve.Quest
