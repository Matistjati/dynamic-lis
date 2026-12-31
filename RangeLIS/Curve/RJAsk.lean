import RangeLIS.Curve.RJBest
import RangeLIS.BelowHalf.StoreArr

/-!
# R2, a question to the tree

**Paper:** `lem:joint`.

* `Sw.Is.congr`: the invariant sees only the differences of two sites inside the node.
* `winT_spec`: the winner of a whole node: one threshold for each level.
* `rPickT_spec`: an interval of sites, "canonical nodes as before".  The price is counted with the number of ends of `s … t` strictly inside the node (`endCount`): a node without such an end is empty or whole, and the two halves share the ends.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Store (Cold Vec VecGood)
open DynLIS.CubeOuter (Price lg)

variable {tie : Bool} {s t x y : ℤ} {X : Slab} {f A f' A' f₀ A₀ : Mat} {C : Pick} {n κ : ℕ} {P : Price}

/-- The same differences on `x … y`, for all names and all pivots. -/
def Same (X : Slab) (f A f' A' : Mat) (x y : ℤ) : Prop := ∀ u v, x ≤ u → u ≤ y → x ≤ v → v ≤ y →
  (∀ i, X.i₀ ≤ i → i ≤ X.i₁ → f i u - f i v = f' i u - f' i v) ∧ ∀ p, X.p₀ ≤ p → p ≤ X.p₁ → A u p - A v p = A' u p - A' v p

theorem Same.sub {x' y' : ℤ} (h : Same X f A f' A' x y) (h1 : x ≤ x') (h2 : y' ≤ y) : Same X f A f' A' x' y' := fun u v a b c d => h u v (h1.trans a) (b.trans h2) (h1.trans c) (d.trans h2)

theorem Same.symm (h : Same X f A f' A' x y) : Same X f' A' f A x y := fun u v a b c d => ⟨fun i i1 i2 => ((h u v a b c d).1 i i1 i2).symm, fun p p1 p2 => ((h u v a b c d).2 p p1 p2).symm⟩

theorem Same.sc (h : Same X f A f' A' x y) {i p : ℤ} (hi : X.i₀ ≤ i ∧ i ≤ X.i₁) (hp : X.p₀ ≤ p ∧ p ≤ X.p₁) (u v : ℤ) (a : x ≤ u) (b : u ≤ y) (c : x ≤ v) (d : v ≤ y) :
    sc f A i p u - sc f A i p v = sc f' A' i p u - sc f' A' i p v := by
  have := (h u v a b c d).1 i hi.1 hi.2
  have := (h u v a b c d).2 p hp.1 hp.2
  simp only [Curve.sc]; omega

theorem Sw.Is.congr : ∀ (T : Sw) (x y : ℤ), T.Is C X f₀ A₀ f A x y → x ≤ y → Same X f A f' A' x y → T.Is C X f₀ A₀ f' A' x y
  | .nil, x, y, h, _, e => fun u v a b c d => ⟨fun i i1 i2 => ((e u v a b c d).1 i i1 i2).symm.trans ((h u v a b c d).1 i i1 i2), fun p p1 p2 => ((e u v a b c d).2 p p1 p2).symm.trans ((h u v a b c d).2 p p1 p2)⟩
  | .node lo hi l r, x, y, h, hxy, e => by
    obtain ⟨h0, h1, h2, ⟨F, h3, h4⟩, ⟨G, h5, h6⟩⟩ := h
    have th : ∀ {tie i v}, X.i₀ ≤ i → i ≤ X.i₁ → IsTh X f A tie x y i v → IsTh X f' A' tie x y i v := fun i1 i2 k => k.congr (fun p u w p1 p2 a b c d => e.sc ⟨i1, i2⟩ ⟨p1, p2⟩ u w a b c d) hxy
    exact ⟨h0, Sw.Is.congr l _ _ h1 (by omega) (e.sub le_rfl (by omega)), Sw.Is.congr r _ _ h2 (by omega) (e.sub (by omega) le_rfl), ⟨F, h3, fun i i1 i2 => th i1 i2 (h4 i i1 i2)⟩, ⟨G, h5, fun i i1 i2 => th i1 i2 (h6 i i1 i2)⟩⟩

/-- The price of one threshold. -/
def thC (P : Price) (n κ : ℕ) : ℕ := P.unit n (lg n * (κ + 1) + 1)

/-- The initial thresholds as an initial function of a store. -/
theorem coldTh_reads (hX : X.Good n) (hC : C.Good X f₀ A₀ κ) (hA : Rising X.right A₀) (tie : Bool) (hx : X.x₀ ≤ x) (hy : y ≤ X.x₁) (hxy : x < y) :
    (coldTh C X tie x y).Reads (lg n * (κ + 1) + 1) X.i₀ X.i₁ fun i => ((coldTh C X tie x y).1 i).val :=
  ⟨fun _ _ _ => rfl, fun _ h1 h2 => (coldTh_spec hX hC hA tie hx hy hxy ⟨h1, h2⟩).2, fun _ _ _ _ _ => by simp only [coldTh, cost_pure]; omega⟩

/-- **The winner of a node.** -/
theorem winT_spec (hP : VecGood Vec.Is P) (hX : X.Good n) (hC : C.Good X f₀ A₀ κ) (hA : Rising X.right A₀) (tie : Bool) {i p : ℤ} (hi : X.i₀ ≤ i ∧ i ≤ X.i₁) (hp : X.p₀ ≤ p ∧ p ≤ X.p₁) :
    ∀ (T : Sw) (d : ℕ) (x y : ℤ), T.Is C X f₀ A₀ f A x y → X.x₀ ≤ x → x ≤ y → y ≤ X.x₁ → y - x < 2 ^ d →
      Best tie x y (sc f A i p) (winT C X tie i p T x y).val ∧ (winT C X tie i p T x y).cost ≤ (thC P n κ + 1) * d + κ + 1
  | .nil, d, x, y, h, h1, h2, h3, _ => by
    have a : X.Asks i p x y := ⟨hi, hp, h1, h2, h3⟩
    constructor
    · simp only [winT, val_bind, val_pure]
      exact (hC.best a tie).congr fun u v u1 u2 v1 v2 => (Same.symm h).sc hi hp u v u1 u2 v1 v2
    · simp only [winT, cost_bind, cost_tick, cost_pure]
      have := (hC i p x y a).2.2
      omega
  | .node lo hi' l r, 0, x, y, h, _, _, _, h4 => by have := h.1; simp at h4; omega
  | .node lo hi' l r, d + 1, x, y, h, h1, h2, h3, h4 => by
    obtain ⟨h0, k1, k2, ⟨F, k3, k4⟩, ⟨G, k5, k6⟩⟩ := h
    have pw : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
    have a := winT_spec hP hX hC hA tie hi hp l d x ((x + y) / 2) k1 h1 (by omega) (by omega) (by omega)
    have b := winT_spec hP hX hC hA tie hi hp r d ((x + y) / 2 + 1) y k2 (by omega) (by omega) h3 (by omega)
    obtain ⟨V, g1, g2⟩ : ∃ V, (((if tie then hi' else lo).get (coldTh C X tie x y) i).val = V ∧ ((if tie then hi' else lo).get (coldTh C X tie x y) i).cost ≤ thC P n κ) ∧ IsTh X f A tie x y i V := by
      cases tie
      · exact ⟨F i, ((hP n _ _ _ _ _ hX.names.1 hX.names.2 (coldTh_reads hX hC hA false h1 h3 h0)).2 False lo F (fun h => h.elim) k3).1 i hi.1 hi.2, k4 i hi.1 hi.2⟩
      · exact ⟨G i, ((hP n _ _ _ _ _ hX.names.1 hX.names.2 (coldTh_reads hX hC hA true h1 h3 h0)).2 False hi' G (fun h => h.elim) k5).1 i hi.1 hi.2, k6 i hi.1 hi.2⟩
    have j := best_join a.1 b.1
    have dc := ((isTh_iff.1 g2).2 p hp.1 hp.2).trans (dec_iff a.1 b.1)
    have mul : (thC P n κ + 1) * (d + 1) = (thC P n κ + 1) * d + (thC P n κ + 1) := by ring
    simp only [winT, val_bind, cost_bind, cost_tick, g1.1]
    by_cases c : V ≤ p
    · rw [if_pos c]; exact ⟨j.1 (dc.1 c), by have := b.2; have := g1.2; omega⟩
    · rw [if_neg c]; exact ⟨j.2 fun k => c (dc.2 k), by have := a.2; have := g1.2; omega⟩

/-! ### An interval of sites -/

/-- The number of ends of `s … t` strictly inside the node `x … y`. -/
def endCount (s t x y : ℤ) : ℕ := (if x < s ∧ s ≤ y then 1 else 0) + if x ≤ t ∧ t < y then 1 else 0

theorem endCount_halves (s t : ℤ) {x m y : ℤ} (h1 : x ≤ m) (h2 : m < y) : endCount s t x m + endCount s t (m + 1) y ≤ endCount s t x y := by
  unfold endCount; split_ifs <;> omega

/-- The answer of a node: nothing, or the best site of the node and the interval, with its score. -/
def Offer (tie : Bool) (s t x y : ℤ) (g : ℤ → ℤ) (o : Option (ℤ × ℤ)) : Prop :=
  ((y < s ∨ t < x) ∧ o = none) ∨ (¬ (y < s ∨ t < x) ∧ ∃ w, o = some (g w, w) ∧ Best tie (max x s) (min y t) g w)

theorem scoreT_spec {rf ra : Entry} {κ : ℕ} (hf : rf.Reads X.left f κ) (ha : ra.Reads X.right A κ) {i p u : ℤ} (hi : X.i₀ ≤ i ∧ i ≤ X.i₁) (hp : X.p₀ ≤ p ∧ p ≤ X.p₁) (hu : X.x₀ ≤ u ∧ u ≤ X.x₁) :
    (scoreT rf ra i p u).val = sc f A i p u ∧ (scoreT rf ra i p u).cost ≤ 2 * κ := by
  have a := hf i u (feas_full.2 ⟨hi, hu⟩)
  have b := ha u p (feas_full.2 ⟨hu, hp⟩)
  refine ⟨by simp only [scoreT, val_bind, val_pure, a.1, b.1, sc], ?_⟩
  have := a.2; have := b.2
  simp only [scoreT, cost_bind, cost_pure]; omega

/-- The price of a whole node. -/
def nodeC (P : Price) (X : Slab) (n κ : ℕ) : ℕ := (thC P n κ + 1) * X.d + 3 * κ + 2

theorem offer_join {g : ℤ → ℤ} {o o' : Option (ℤ × ℤ)} {m : ℤ} (h1 : x ≤ m) (h2 : m < y) (hst : s ≤ t) (a : Offer tie s t x m g o) (b : Offer tie s t (m + 1) y g o') : Offer tie s t x y g (better tie o o') := by
  rcases a with ⟨a1, rfl⟩ | ⟨a1, l, rfl, a2⟩ <;> rcases b with ⟨b1, rfl⟩ | ⟨b1, r, rfl, b2⟩
  · exact .inl ⟨by omega, rfl⟩
  · refine .inr ⟨by omega, r, rfl, ?_⟩
    rwa [show max x s = max (m + 1) s by omega]
  · refine .inr ⟨by omega, l, rfl, ?_⟩
    rwa [show min y t = min m t by omega]
  · have e1 : min m t = m := by omega
    have e2 : max (m + 1) s = m + 1 := by omega
    rw [e1] at a2; rw [e2] at b2
    have j := best_join a2 b2
    refine .inr ⟨by omega, ?_⟩
    by_cases c : beats tie (g l) (g r)
    · exact ⟨r, if_pos c, j.1 c⟩
    · exact ⟨l, if_neg c, j.2 c⟩

/-- **The winner on an interval of sites.** -/
theorem rPickT_spec (hP : VecGood Vec.Is P) (hX : X.Good n) (hC : C.Good X f₀ A₀ κ) (hA : Rising X.right A₀) {rf ra : Entry} (hf : rf.Reads X.left f κ) (ha : ra.Reads X.right A κ)
    (tie : Bool) {i p : ℤ} (hi : X.i₀ ≤ i ∧ i ≤ X.i₁) (hp : X.p₀ ≤ p ∧ p ≤ X.p₁) (hst : s ≤ t) :
    ∀ (T : Sw) (d : ℕ) (x y : ℤ), T.Is C X f₀ A₀ f A x y → X.x₀ ≤ x → x ≤ y → y ≤ X.x₁ → y - x < 2 ^ d → d ≤ X.d →
      Offer tie s t x y (sc f A i p) (rPickT C X rf ra tie i p s t T x y).val ∧ (rPickT C X rf ra tie i p s t T x y).cost ≤ nodeC P X n κ * (1 + 2 * d * endCount s t x y) := by
  intro T
  induction T with
  | nil =>
    intro d x y h h1 h2 h3 h4 h5
    rw [rPickT]
    by_cases c : y < s ∨ t < x
    · simp only [if_pos c, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      exact ⟨.inl ⟨c, rfl⟩, Nat.le_trans (by unfold nodeC; omega) (Nat.le_mul_of_pos_right _ (by omega))⟩
    · by_cases c' : s ≤ x ∧ y ≤ t
      · have a := winT_spec (f := f) (A := A) hP hX hC hA tie hi hp .nil d x y h h1 h2 h3 h4
        have b := scoreT_spec hf ha hi hp (u := (winT C X tie i p .nil x y).val) ⟨h1.trans a.1.1.1, a.1.1.2.trans h3⟩
        have e1 : max x s = x := by omega
        have e2 : min y t = y := by omega
        have m : (thC P n κ + 1) * d ≤ (thC P n κ + 1) * X.d := Nat.mul_le_mul_left _ h5
        simp only [if_neg c, if_pos c', val_bind, val_pure, cost_bind, cost_tick, cost_pure, b.1]
        exact ⟨.inr ⟨c, _, rfl, by rw [e1, e2]; exact a.1⟩, Nat.le_trans (by have := a.2; have := b.2; unfold nodeC; omega) (Nat.le_mul_of_pos_right _ (by omega))⟩
      · have a : X.Asks i p (max x s) (min y t) := ⟨hi, hp, by omega, by omega, by omega⟩
        have g := (hC.best a tie).congr (g' := sc f A i p) fun u v u1 u2 v1 v2 => (Same.symm h).sc hi hp u v (by omega) (by omega) (by omega) (by omega)
        have q := (hC _ _ _ _ a).2.2
        have b := scoreT_spec hf ha hi hp (u := if tie then (C i p (max x s) (min y t)).val.2 else (C i p (max x s) (min y t)).val.1) ⟨by have := g.1.1; omega, by have := g.1.2; omega⟩
        simp only [if_neg c, if_neg c', val_bind, val_pure, cost_bind, cost_tick, cost_pure, b.1]
        exact ⟨.inr ⟨c, _, rfl, g⟩, Nat.le_trans (by have := b.2; unfold nodeC; omega) (Nat.le_mul_of_pos_right _ (by omega))⟩
  | node lo hi' l r ihl ihr =>
    intro d x y h h1 h2 h3 h4 h5
    rw [rPickT]
    by_cases c : y < s ∨ t < x
    · simp only [if_pos c, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      exact ⟨.inl ⟨c, rfl⟩, Nat.le_trans (by unfold nodeC; omega) (Nat.le_mul_of_pos_right _ (by omega))⟩
    · by_cases c' : s ≤ x ∧ y ≤ t
      · have a := winT_spec (f := f) (A := A) hP hX hC hA tie hi hp (.node lo hi' l r) d x y h h1 h2 h3 h4
        have b := scoreT_spec hf ha hi hp (u := (winT C X tie i p (.node lo hi' l r) x y).val) ⟨h1.trans a.1.1.1, a.1.1.2.trans h3⟩
        have e1 : max x s = x := by omega
        have e2 : min y t = y := by omega
        have m : (thC P n κ + 1) * d ≤ (thC P n κ + 1) * X.d := Nat.mul_le_mul_left _ h5
        simp only [if_neg c, if_pos c', val_bind, val_pure, cost_bind, cost_tick, cost_pure, b.1]
        exact ⟨.inr ⟨c, _, rfl, by rw [e1, e2]; exact a.1⟩, Nat.le_trans (by have := a.2; have := b.2; unfold nodeC; omega) (Nat.le_mul_of_pos_right _ (by omega))⟩
      · obtain ⟨h0, k1, k2, -, -⟩ := h
        obtain _ | d := d
        · simp at h4; omega
        have pw : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
        have a := ihl d x ((x + y) / 2) k1 h1 (by omega) (by omega) (by omega) (by omega)
        have b := ihr d ((x + y) / 2 + 1) y k2 (by omega) (by omega) h3 (by omega) (by omega)
        have en := endCount_halves s t (x := x) (m := (x + y) / 2) (y := y) (by omega) (by omega)
        have pos : 1 ≤ endCount s t x y := by unfold endCount; split_ifs <;> omega
        simp only [if_neg c, if_neg c', val_bind, val_pure, cost_bind, cost_tick, cost_pure]
        refine ⟨offer_join (by omega) (by omega) hst a.1 b.1, ?_⟩
        have w1 : 1 ≤ nodeC P X n κ := by unfold nodeC; omega
        generalize nodeC P X n κ = W at *
        have e1 : W * (1 + 2 * d * endCount s t x ((x + y) / 2)) + W * (1 + 2 * d * endCount s t ((x + y) / 2 + 1) y) = 2 * W + W * (2 * d * (endCount s t x ((x + y) / 2) + endCount s t ((x + y) / 2 + 1) y)) := by ring
        have e2 : W * (2 * d * (endCount s t x ((x + y) / 2) + endCount s t ((x + y) / 2 + 1) y)) ≤ W * (2 * d * endCount s t x y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ en)
        have e3 : W * (1 + 2 * (d + 1) * endCount s t x y) = W + W * (2 * d * endCount s t x y) + 2 * (W * endCount s t x y) := by ring
        have e4 : W ≤ W * endCount s t x y := Nat.le_mul_of_pos_right _ pos
        have := a.2; have := b.2
        omega

/-- The price of a question. -/
def askC (P : Price) (X : Slab) (n κ : ℕ) : ℕ := 2 * (nodeC P X n κ * (1 + 4 * X.d))

/-- **A question.** -/
theorem jointAskT_spec (hP : VecGood Vec.Is P) (hX : X.Good n) (hC : C.Good X f₀ A₀ κ) (hA : Rising X.right A₀) {rf ra : Entry} (hf : rf.Reads X.left f κ) (ha : ra.Reads X.right A κ)
    {J : Sw} (hJ : J.Is C X f₀ A₀ f A X.x₀ X.x₁) {i p : ℤ} (h : X.Asks i p s t) : let r := jointAskT C X rf ra J i p s t
    IsLeast (Winners s t fun x => f i x + A x p) r.val.2.1 ∧ IsGreatest (Winners s t fun x => f i x + A x p) r.val.2.2 ∧ r.val.1 = f i r.val.2.1 + A r.val.2.1 p ∧ r.cost ≤ askC P X n κ := by
  obtain ⟨hi, hp, h1, h2, h3⟩ := h
  have a := fun tie => rPickT_spec hP hX hC hA hf ha tie hi hp h2 J X.d X.x₀ X.x₁ hJ le_rfl hX.sites.1 le_rfl hX.sites.2.2 le_rfl
  have en : endCount s t X.x₀ X.x₁ ≤ 2 := by unfold endCount; split_ifs <;> omega
  have e1 : max X.x₀ s = s := by omega
  have e2 : min X.x₁ t = t := by omega
  have k : ∀ tie, ∃ w, (rPickT C X rf ra tie i p s t J X.x₀ X.x₁).val = some (sc f A i p w, w) ∧ Best tie s t (sc f A i p) w := fun tie => by
    rcases (a tie).1 with ⟨c, -⟩ | ⟨-, w, w1, w2⟩
    · omega
    · rw [e1, e2] at w2; exact ⟨w, w1, w2⟩
  obtain ⟨u, u1, u2⟩ := k false
  obtain ⟨v, v1, v2⟩ := k true
  have c : ∀ tie, (rPickT C X rf ra tie i p s t J X.x₀ X.x₁).cost ≤ nodeC P X n κ * (1 + 4 * X.d) := fun tie => (a tie).2.trans (Nat.mul_le_mul_left _ (by nlinarith))
  simp only [jointAskT, val_bind, val_pure, cost_bind, cost_pure, u1, v1, Option.getD_some]
  exact ⟨best_least.1 u2, best_greatest.1 v2, rfl, by have := c false; have := c true; unfold askC; omega⟩

end RangeLIS.Curve
