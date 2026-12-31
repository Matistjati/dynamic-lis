import RangeLIS.Curve.USKeys
import RangeLIS.Curve.USUnits
import RangeLIS.Curve.USLayer
import RangeLIS.Curve.RLReweigh

/-!
# One layer of a high cell through its life

**Paper:** `lem:joint`, `lem:layer-solvers`.

R5: birth, leg adoptions, new input families; P1: "for real names it is a leg adoption".  A layer keeps what is fixed at its birth and a log of versions: the date of the reference and the solver (`LayerSolver`).

* `cellBirthT`: the birth; `Cell.refitT`: an adoption (R5 on the old inputs); `Cell.feedT`: a new family, only if a change cuts the term.
* `Cell.Is`: on the keys `a … b` the lookup gives a version for the weights `Φ k` (zero at the first site) and the legs at the date `R k`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.Curve.Little (Log)
open RangeLIS.BelowHalf (Dual.Is)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Sits)
open RangeLIS.BelowHalf.Store (Table TableGood)
open RangeLIS.Curve.Ind (unitsOf)
open DynLIS.CubeOuter (Price)

/-! ### Programs -/

structure Cell where
  K : Birth
  L : Log (ℕ × LayerSolver)

/-- **The birth** at the key `k` with the reference date `v`; at most `N` later versions. -/
def cellBirthT (N k v : ℕ) (B : Steps Birth) : Steps Cell := do
  let K ← B
  let s ← birthT K
  let L ← Log.start N k (v, s)
  return ⟨K, L⟩

/-- **An adoption** at the key `k`: the new reference `v`; the R1 indices of the changes of both legs are returned. -/
def Cell.refitT (c : Cell) (k v : ℕ) (f a a' d : Entry) (VA VC : List Shift) : Steps (Cell × Option (RectIndex × RectIndex)) := do
  let x ← c.L.top
  match x with
  | none => return (c, none)
  | some x => do
    let r ← RangeLIS.Curve.refitT c.K x.2 f a a' d VA VC
    let L ← c.L.push k (v, r.1)
    return (⟨c.K, L⟩, some r.2)

/-- **A new family** at the key `k`: `V` has the changes of the weights of this term. -/
def Cell.feedT (c : Cell) (k : ℕ) (f f' a d : Entry) (V : List Shift) : Steps Cell := do
  let x ← c.L.top
  match x with
  | none => return c
  | some x => do
    let U ← unitsByT c.K.X.i₀ c.K.X.i₁ V
    let s ← reweighT c.K x.2 f f' a d U
    let L ← c.L.push k (x.1, s)
    return ⟨c.K, L⟩

/-! ### Equal matrices on the domain -/

theorem rising_congr {r₀ r₁ c₀ c₁ : ℤ} {M M' : Mat} (h : Rising (full r₀ r₁ c₀ c₁) M) (e : ∀ p j, (full r₀ r₁ c₀ c₁).Feas p j → M' p j = M p j) : Rising (full r₀ r₁ c₀ c₁) M' := by
  rw [rising_full] at h ⊢
  intro s t j k h1 h2 h3 h4 h5 h6
  have := h s t j k h1 h2 h3 h4 h5 h6
  rw [e s k (feas_full.2 ⟨⟨h1, h2.trans h3⟩, h4.trans h5, h6⟩), e t j (feas_full.2 ⟨⟨h1.trans h2, h3⟩, h4, h5.trans h6⟩), e s j (feas_full.2 ⟨⟨h1, h2.trans h3⟩, h4, h5.trans h6⟩), e t k (feas_full.2 ⟨⟨h1.trans h2, h3⟩, h4.trans h5, h6⟩)]
  exact this

theorem top_congr' {S : Shape} {b b' : ℤ → ℤ} {M M' : Mat} {G : ℤ → ℤ} (h : Top S b M G) (e : ∀ p j, S.Feas p j → b' p + M' p j = b p + M p j) : Top S b' M' G :=
  ⟨fun p j f => (e p j f).le.trans (h.le p j f), fun j hj => by obtain ⟨p, f, k⟩ := h.hit j hj; exact ⟨p, f, (e p j f).trans k⟩⟩

theorem live_congr {B : RangeLIS.BelowHalf.Dual.Base} {r₀ r₁ c₀ c₁ : ℤ} {b₀ G₀ g₀ u₀ b G : ℤ → ℤ} {R : RangeLIS.BelowHalf.Dual.Roots} {M M' : Mat} (h : Dual.Is B (full r₀ r₁ c₀ c₁) b₀ G₀ g₀ u₀ R M b G)
    (e : ∀ p j, (full r₀ r₁ c₀ c₁).Feas p j → M' p j = M p j) : Dual.Is B (full r₀ r₁ c₀ c₁) b₀ G₀ g₀ u₀ R M' b G := by
  have si : ∀ z x, Sits (full r₀ r₁ c₀ c₁) M' G z x ↔ Sits (full r₀ r₁ c₀ c₁) M G z x := fun z x => by
    refine and_congr_right fun f => forall_congr' fun y => forall_congr' fun fy => ?_
    rw [e z x f, e z y fy]
  refine ⟨rising_congr h.rising e, top_congr' h.top fun p j f => by rw [e p j f], h.rootB, h.rootG, ?_, ?_⟩
  · obtain ⟨u, u1, u2, u3⟩ := h.rootU; exact ⟨u, u1, fun z hz => (si z _).2 (u2 z hz), u3⟩
  · obtain ⟨g, g1, g2⟩ := h.rootZ; exact ⟨g, g1, fun z x k => by rw [g2 z x ((si z x).1 k), e z x k.1]⟩

/-- **A version sees its matrices only on the domain.** -/
theorem solver_congr {K : Birth} {O : Origin} {s : LayerSolver} {f A C f' A' C' : Mat} (hx : K.X.x₀ ≤ K.X.x₁) (h : s.Is K O f A C) (ef : ∀ i x, K.X.left.Feas i x → f' i x = f i x) (eA : ∀ x p, K.X.right.Feas x p → A' x p = A x p)
    (eC : ∀ p j, K.right.Feas p j → C' p j = C p j) : s.Is K O f' A' C' where
  names := rising_congr h.names ef
  legs := rising_congr h.legs eA
  joint := Sw.Is.congr _ _ _ h.joint hx fun u v u1 u2 v1 v2 =>
    ⟨fun i i1 i2 => by rw [ef i u (feas_full.2 ⟨⟨i1, i2⟩, u1, u2⟩), ef i v (feas_full.2 ⟨⟨i1, i2⟩, v1, v2⟩)], fun p p1 p2 => by rw [eA u p (feas_full.2 ⟨⟨u1, u2⟩, p1, p2⟩), eA v p (feas_full.2 ⟨⟨v1, v2⟩, p1, p2⟩)]⟩
  live := by
    obtain ⟨F, t1, t2⟩ := h.live
    refine ⟨F, t1, fun i i1 i2 => ?_⟩
    obtain ⟨R, W, G, a, b, c⟩ := t2 i i1 i2
    exact ⟨R, W, G, a, top_congr' b fun x p k => by rw [ef i x (feas_full.2 ⟨⟨i1, i2⟩, (feas_full.1 k).1⟩), eA x p k], live_congr c eC⟩

/-! ### The invariant -/

/-- The version `x` at the key `k`: the reference date `R k` and the solver for the weights `Φ k` and the legs of that date. -/
def CellHolds (K : Birth) (O : Origin) (Φ A C : ℕ → Mat) (R : ℕ → ℕ) (k : ℕ) (x : ℕ × LayerSolver) : Prop := x.1 = R k ∧ x.2.Is K O (Φ k) (A (R k)) (C (R k))

/-- **A layer is right on the keys `a … b`.** -/
structure Cell.Is (c : Cell) (X : Slab) (z₀ z₁ : ℤ) (Φ A C : ℕ → Mat) (R : ℕ → ℕ) (a b N n κ : ℕ) : Prop where
  axes : c.K.X = X ∧ c.K.z₀ = z₀ ∧ c.K.z₁ = z₁
  good : ∃ O, c.K.Good O n κ ∧ KeyLine N c.L a b (CellHolds c.K O Φ A C R)

variable {P : Price} {n κ N a b : ℕ} {c : Cell} {X : Slab} {z₀ z₁ : ℤ} {Φ A C : ℕ → Mat} {R : ℕ → ℕ}

/-- **Lookup.** -/
theorem Cell.Is.look (h : c.Is X z₀ z₁ Φ A C R a b N n κ) {k : ℕ} (h1 : a ≤ k) (h2 : k ≤ b) : ∃ O s, c.K.Good O n κ ∧ (c.L.at_ k).val = some (R k, s) ∧ s.Is c.K O (Φ k) (A (R k)) (C (R k)) ∧ (c.L.at_ k).cost ≤ 2 * Log.price.1.unit N 0 := by
  obtain ⟨O, g, l⟩ := h.good
  obtain ⟨⟨v, s⟩, x1, ⟨x2, x3⟩, x4⟩ := l.at_ h1 h2
  exact ⟨O, s, g, by rw [x1]; simp only at x2; rw [x2], x3, x4⟩

/-- **Nothing changes for the term** until the key `b'`: "Updates uniform on the usable part require no action". -/
theorem Cell.Is.wait (h : c.Is X z₀ z₁ Φ A C R a b N n κ) {b' : ℕ} (hb : b ≤ b') (hR : ∀ k, b < k → k ≤ b' → R k = R b) (hΦ : ∀ k, b < k → k ≤ b' → ∀ i x, X.left.Feas i x → Φ k i x = Φ b i x) : c.Is X z₀ z₁ Φ A C R a b' N n κ := by
  obtain ⟨O, g, l⟩ := h.good
  refine ⟨h.axes, O, g, l.wait hb fun x hx k k1 k2 => ⟨hx.1.trans (hR k k1 k2).symm, ?_⟩⟩
  have := hx.2
  rw [← hR k k1 k2] at this
  exact solver_congr g.slab.sites.1 this (by rw [h.axes.1]; exact hΦ k k1 k2) (fun _ _ _ => rfl) fun _ _ _ => rfl

/-- **The birth** with the reference date `R a`. -/
theorem cellBirth_is (hP : BirthGood P) {B : Steps Birth} (hB : B.val.X = X ∧ B.val.z₀ = z₀ ∧ B.val.z₁ = z₁) {O : Origin} (hO : B.val.Good O n κ) (hf : ∀ i x, X.left.Feas i x → Φ a i x = O.f i x) (hA : ∀ x p, X.right.Feas x p → A (R a) x p = O.A x p)
    (hC : ∀ p j, (full X.p₀ X.p₁ z₀ z₁).Feas p j → C (R a) p j = O.C p j) : let r := cellBirthT N a (R a) B
    r.val.Is X z₀ z₁ Φ A C R a a N n κ ∧ r.val.L.size = 0 ∧ r.cost ≤ B.cost + P.unit n 0 * (B.val.names + 1) + Log.price.1.unit N 0 := by
  obtain ⟨b1, b2⟩ := hP n κ B.val O hO
  have e : B.val.right = full X.p₀ X.p₁ z₀ z₁ := by unfold Birth.right; rw [hB.1, hB.2.1, hB.2.2]
  have s := solver_congr (f' := Φ a) (A' := A (R a)) (C' := C (R a)) hO.slab.sites.1 b1 (by rw [hB.1]; exact hf) (by rw [hB.1]; exact hA) (by rw [e]; exact hC)
  obtain ⟨l1, l2, l3⟩ := KeyLine.start (H := CellHolds B.val O Φ A C R) N a (x := (R a, (birthT B.val).val)) ⟨rfl, s⟩
  exact ⟨⟨hB, O, hO, l1⟩, l2, by simp only [cellBirthT, cost_bind, cost_pure]; omega⟩

/-- **An adoption** at the key `s`, after the last change: "It costs `≲ (1 + N + r) c`". -/
theorem Cell.Is.refit (hP : RefitGood P) (h : c.Is X z₀ z₁ Φ A C R a b N n κ) {s e w : ℕ} (hs : b < s) (room : c.L.size < N) (hR : ∀ k, b < k → k < s → R k = R b) (hΦ : ∀ k, b < k → k ≤ s → ∀ i x, X.left.Feas i x → Φ k i x = Φ b i x)
    {rf ra ra' rc : Entry} {VA VC : List Shift} (h1 : rf.Reads X.left (Φ b) κ) (h2 : ra.Reads X.right (A (R b)) κ) (h3 : ra'.Reads X.right (A (R s)) κ) (h4 : rc.Reads (full X.p₀ X.p₁ z₀ z₁) (C (R b)) κ)
    (h5 : ∀ v ∈ VA ++ VC, v.2.1 ≤ v.2.2.1) (h5' : ∀ v ∈ VA, X.p₀ ≤ v.1 ∧ v.1 ≤ X.p₁) (h6 : ∀ x p, X.right.Feas x p → A (R s) x p = A (R b) x p + nameLine VA p x) (h7 : ∀ p j, (full X.p₀ X.p₁ z₀ z₁).Feas p j → C (R s) p j = C (R b) p j + nameLine VC p j)
    (h8 : Path X.right e (A (R b)) (A (R s))) (h9 : Path (full X.p₀ X.p₁ z₀ z₁) e (C (R b)) (C (R s))) (h10 : 1 ≤ e) (h11 : VA.length + VC.length ≤ w * (c.K.marks * e)) : let r := c.refitT s (R s) rf ra ra' rc VA VC
    let u := P.unit (n + w * (c.K.marks * e)) κ
    r.val.1.Is X z₀ z₁ Φ A C R a s N n κ ∧ r.val.1.L.size = c.L.size + 1 ∧
      (∃ I, r.val.2 = some I ∧ Exact I.1.testT X.right (fun x p => A (R s) x p - A (R b) x p) u ∧ Exact I.2.testT (full X.p₀ X.p₁ z₀ z₁) (fun p j => C (R s) p j - C (R b) p j) u) ∧
      r.cost ≤ u * (w + 1) * ((1 + c.K.names + c.K.marks) * e) + 2 * Log.price.1.unit N 0 := by
  obtain ⟨O, g, l⟩ := h.good
  obtain ⟨e1, e2, e3⟩ := h.axes
  have er : c.K.right = full X.p₀ X.p₁ z₀ z₁ := by unfold Birth.right; rw [e1, e2, e3]
  obtain ⟨⟨v, y⟩, t1, ⟨t2, t3⟩, t4⟩ := l.top
  obtain ⟨r1, r2, r3, r4⟩ := hP n κ e w c.K O y (Φ b) _ _ (A (R s)) (C (R s)) rf ra ra' rc VA VC g t3 (by rw [e1]; exact h1) (by rw [e1]; exact h2) (by rw [e1]; exact h3) (by rw [er]; exact h4) h5 (by rw [e1]; exact h5') (by rw [e1]; exact h6) (by rw [er]; exact h7)
    (by rw [e1]; exact h8) (by rw [er]; exact h9) h10 h11
  set r := RangeLIS.Curve.refitT c.K y rf ra ra' rc VA VC with hr
  have k := solver_congr (f' := Φ s) g.slab.sites.1 r1 (by rw [e1]; exact hΦ s hs le_rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl
  obtain ⟨p1, p2, p3⟩ := l.push (x := (R s, r.val.1)) hs ⟨rfl, k⟩ (fun x hx k k1 k2 => ⟨hx.1.trans (hR k k1 k2).symm, by
    have := hx.2; rw [← hR k k1 k2] at this
    exact solver_congr g.slab.sites.1 this (by rw [e1]; exact hΦ k k1 k2.le) (fun _ _ _ => rfl) fun _ _ _ => rfl⟩) room
  have ev : (c.refitT s (R s) rf ra ra' rc VA VC).val = (⟨c.K, (c.L.push s (R s, r.val.1)).val⟩, some r.val.2) := by simp only [Cell.refitT, val_bind, t1, val_pure, ← hr]
  have ec : (c.refitT s (R s) rf ra ra' rc VA VC).cost = c.L.top.cost + (r.cost + (c.L.push s (R s, r.val.1)).cost) := by simp only [Cell.refitT, cost_bind, val_bind, t1, cost_pure, ← hr, add_zero]
  intro r' u
  have r4' : r.cost ≤ u * (w + 1) * ((1 + c.K.names + c.K.marks) * e) := r4
  rw [ev, ec]
  exact ⟨⟨h.axes, O, g, p1⟩, p2, ⟨_, rfl, by rw [e1] at r2; exact r2, by rw [er] at r3; exact r3⟩, by omega⟩

/-- **A new family** at the key `s`: "costs `≲ 1 + u₀`" for the unit intervals that cut the term. -/
theorem Cell.Is.feed {P₂ : Price} (hP : ReweighGood P) (hT : TableGood Table.Is P₂) (h : c.Is X z₀ z₁ Φ A C R a b N n κ) {s : ℕ} (hs : b < s) (room : c.L.size < N) (hR : ∀ k, b < k → k ≤ s → R k = R b)
    (hΦ : ∀ k, b < k → k < s → ∀ i x, X.left.Feas i x → Φ k i x = Φ b i x) {rf rf' ra rc : Entry} {V : List Shift} (h1 : rf.Reads X.left (Φ b) κ) (h1' : rf'.Reads X.left (Φ s) κ) (h2 : ra.Reads X.right (A (R b)) κ) (h4 : rc.Reads (full X.p₀ X.p₁ z₀ z₁) (C (R b)) κ)
    (hr : Rising X.left (Φ s)) (hV : ∀ v ∈ V, X.i₀ ≤ v.1 ∧ v.1 ≤ X.i₁) (hf : ∀ i x, X.left.Feas i x → Φ s i x = Φ b i x + nameLine V i x) : let r := c.feedT s rf rf' ra rc V
    r.val.Is X z₀ z₁ Φ A C R a s N n κ ∧ r.val.L.size = c.L.size + 1 ∧ r.cost ≤ (P.unit n κ + 3 * P₂.unit n 0 + 2) * (unitsOf V + 1) + 2 * Log.price.1.unit N 0 := by
  obtain ⟨O, g, l⟩ := h.good
  obtain ⟨e1, e2, e3⟩ := h.axes
  have er : c.K.right = full X.p₀ X.p₁ z₀ z₁ := by unfold Birth.right; rw [e1, e2, e3]
  have hX : X.Good n := e1 ▸ g.slab
  obtain ⟨⟨v, y⟩, t1, ⟨t2, t3⟩, t4⟩ := l.top
  obtain ⟨u1, u2, u3, u4, u5⟩ := unitsByT_spec hT hX.names.1 hX.names.2 V hV
  set U := unitsByT X.i₀ X.i₁ V with hU
  -- the new weights, everywhere
  set F : Mat := fun i x => Φ b i x + nameLine V i x with eF
  have hF : ∀ i x, X.left.Feas i x → Φ s i x = F i x := hf
  obtain ⟨r1, r2⟩ := hP n κ c.K O y (Φ b) F _ _ rf rf' ra rc U.val g t3 (by rw [e1]; exact rising_congr hr fun i x k => (hF i x k).symm) (by rw [e1]; exact h1) (by rw [e1]; exact fun i x k => by rw [← hF i x k]; exact h1' i x k)
    (by rw [e1]; exact h2) (by rw [er]; exact h4) u1 (fun u hu => ⟨by rw [e1]; exact (u2 u hu).1, fun x => by rw [(u2 u hu).2 x]⟩) fun i hi => by funext x; simp only [eF, u3 i hi x, add_zero]
  set r := reweighT c.K y rf rf' ra rc U.val with hr'
  have k := solver_congr (f' := Φ s) (A' := A (R s)) (C' := C (R s)) g.slab.sites.1 r1 (by rw [e1]; exact hF) (by rw [hR s hs le_rfl]; exact fun _ _ _ => rfl) (by rw [hR s hs le_rfl]; exact fun _ _ _ => rfl)
  obtain ⟨p1, p2, p3⟩ := l.push (x := (v, r.val)) hs ⟨t2.trans (hR s hs le_rfl).symm, k⟩ (fun x hx k k1 k2 => ⟨hx.1.trans (hR k k1 k2.le).symm, by
    have := hx.2; rw [← hR k k1 k2.le] at this
    exact solver_congr g.slab.sites.1 this (by rw [e1]; exact hΦ k k1 k2) (fun _ _ _ => rfl) fun _ _ _ => rfl⟩) room
  have ev : (c.feedT s rf rf' ra rc V).val = ⟨c.K, (c.L.push s (v, r.val)).val⟩ := by simp only [Cell.feedT, val_bind, t1, val_pure, e1, ← hU, ← hr']
  have ec : (c.feedT s rf rf' ra rc V).cost = c.L.top.cost + (U.cost + (r.cost + (c.L.push s (v, r.val)).cost)) := by simp only [Cell.feedT, cost_bind, val_bind, t1, cost_pure, e1, ← hU, ← hr', add_zero]
  intro r'
  rw [ev, ec]
  refine ⟨⟨h.axes, O, g, p1⟩, p2, ?_⟩
  have := r2.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ u4))
  have : (P.unit n κ + 3 * P₂.unit n 0 + 2) * (unitsOf V + 1) = P.unit n κ * (unitsOf V + 1) + (3 * P₂.unit n 0 + 2) * (unitsOf V + 1) := by ring
  simp only [Nat.succ_eq_add_one] at *
  omega

end RangeLIS.Curve.Quest
