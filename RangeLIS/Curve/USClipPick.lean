import RangeLIS.Curve.USClip

/-!
# The birth of a layer for inputs with clips: the two restricted oracles

**Paper:** `lem:joint`, `lem:layer-solvers`.

`sites_pick`: what `sitesT` makes of an answer of the first selector.  `clip_prod`: the products of the physical entries.  `pivots_pick`: what `pivotsT` makes of an answer of the second selector.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps WaveLIS
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top)
open RangeLIS.BelowHalf.Ord (PMat IsProd offer)
open RangeLIS.BelowHalf.Sel (Marks legA legB IsAnswer within)
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock.K3 (first first_iff first_range first_cost_le Up)

variable {n κ : ℕ} {X : Slab} {z₀ z₁ a b Λ L : ℤ} {Z : List Point} {mk : ℤ → Point} {f : Mat} {lo : ℤ → ℤ}

/-- What is known of the points, the marks and the weights. -/
structure ClipFit (X : Slab) (a b Λ L : ℤ) (Z : List Point) (mk : ℤ → Point) (f : Mat) (lo : ℤ → ℤ) : Prop where
  sorted : Sorted Z
  marks : Marks a b X.p₀ X.p₁ mk
  strict : ∀ p q, X.p₀ ≤ p → p < q → q ≤ X.p₁ → (mk p).2 < (mk q).2
  bent : ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → Bent X.x₀ X.x₁ (lo i) Λ L Z.length (f i)

/-- The weights from their clips on, as a matrix with holes. -/
def clipMat (X : Slab) (f : Mat) (lo : ℤ → ℤ) : PMat := ⟨fun i x => X.left.Feas i x ∧ lo i ≤ x, f⟩

theorem score_small (hZ : Sorted Z) (u v : Point) : 0 ≤ score Z u v ∧ score Z u v ≤ (Z.length : ℤ) := ⟨score_pos Z u v, score_length hZ u v⟩

/-- **Sites.** -/
theorem sites_pick (H : ClipFit X a b Λ L Z mk f lo) {low : ℤ → Steps ℤ} (hl : ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → (low i).val = lo i ∧ (low i).cost ≤ κ) {i p s t : ℤ} (h : X.Asks i p s t) {r : Option (ℤ × ℤ × ℤ)}
    (hr : IsAnswer (within (offer (clipMat X f lo) (legA Z a X.x₀ X.x₁ X.p₀ X.p₁ mk) i) s t) p r) :
    IsLeast (Winners s t fun x => f i x + legFirst Z a mk L x p) (sitesT low i s t r).val.1 ∧ IsGreatest (Winners s t fun x => f i x + legFirst Z a mk L x p) (sitesT low i s t r).val.2 ∧ (sitesT low i s t r).cost ≤ κ := by
  obtain ⟨hi, hp, h1, h2, h3⟩ := h
  have B := H.bent i hi.1 hi.2
  have l := hl i hi.1 hi.2
  have sc : ∀ x, 0 ≤ score Z (a, x) (mk p) ∧ score Z (a, x) (mk p) ≤ (Z.length : ℤ) := fun x => score_small H.sorted _ _
  have ok : ∀ x, s ≤ x → x ≤ t → ((clipMat X f lo).ok i x ∧ (legA Z a X.x₀ X.x₁ X.p₀ X.p₁ mk).ok x p ↔ lo i ≤ x ∧ x ≤ (mk p).2) := fun x x1 x2 =>
    ⟨fun k => ⟨k.1.2, k.2.2.2⟩, fun k => ⟨⟨feas_full.2 ⟨hi, h1.trans x1, x2.trans h3⟩, k.1⟩, ⟨⟨h1.trans x1, x2.trans h3⟩, hp⟩, (H.marks.col p hp.1 hp.2).1, k.2⟩⟩
  match r, hr with
  | none, hr =>
    have no := answer_none (phys := fun x => lo i ≤ x ∧ x ≤ (mk p).2) ok hr
    obtain ⟨k1, k2⟩ := site_none B (h := (mk p).2) sc h1 h2 h3 no
    have e : (sitesT low i s t none).val = (clipSite (lo i) s t, clipSite (lo i) s t) := by simp only [sitesT, val_bind, val_pure, l.1]
    have c : (sitesT low i s t none).cost ≤ κ := by simp only [sitesT, cost_bind, cost_pure]; have := l.2; omega
    rw [e]
    have w := only_winner (φ := fun x => f i x + legFirst Z a mk L x p) k1 k2
    exact ⟨w.1, w.2, c⟩
  | some v, hr =>
    have w := answer_some (φ := fun x => f i x + legFirst Z a mk L x p) (phys := fun x => lo i ≤ x ∧ x ≤ (mk p).2) ok (fun x _ _ k => by simp only [legFirst, if_pos k.2]; rfl)
      (fun z z1 z2 z3 y y1 y2 y3 => site_some B (h := (mk p).2) sc h1 h3 z1 z2 z3 y1 y2 y3) hr
    exact ⟨w.1, w.2, Nat.zero_le _⟩

/-- The maxima of one name as `Tops`. -/
theorem tops_of {i : ℤ} (hi : X.i₀ ≤ i ∧ i ≤ X.i₁) {V : ℤ → ℤ} (hV : Top X.right (f i) (legFirst Z a mk L) V) {p : ℤ} (hp : X.p₀ ≤ p ∧ p ≤ X.p₁) :
    Tops X.x₀ X.x₁ L (f i) (mk p).2 (fun x => score Z (a, x) (mk p)) (V p) := by
  have _ := hi
  obtain ⟨x, x1, x2⟩ := hV.hit p (col_full.2 hp)
  exact ⟨⟨x, (feas_full.1 x1).1, x2⟩, fun y y1 y2 => hV.le y p (feas_full.2 ⟨⟨y1, y2⟩, hp⟩)⟩

/-- **The products of the physical entries**: they exist for the pivots that are not lower than the clip, and are the maxima of the extended matrix. -/
theorem clip_prod (H : ClipFit X a b Λ L Z mk f lo) {i : ℤ} (hi : X.i₀ ≤ i ∧ i ≤ X.i₁) {V : ℤ → ℤ} (hV : Top X.right (f i) (legFirst Z a mk L) V) {C : PMat}
    (hC : IsProd (clipMat X f lo) (legA Z a X.x₀ X.x₁ X.p₀ X.p₁ mk) C) (p : ℤ) (p1 : X.p₀ ≤ p) (p2 : p ≤ X.p₁) : (C.ok i p ↔ lo i ≤ (mk p).2) ∧ (lo i ≤ (mk p).2 → C.val i p = V p) := by
  have B := H.bent i hi.1 hi.2
  have ok : ∀ y, X.x₀ ≤ y ∧ y ≤ X.x₁ → lo i ≤ y ∧ y ≤ (mk p).2 → (clipMat X f lo).ok i y ∧ (legA Z a X.x₀ X.x₁ X.p₀ X.p₁ mk).ok y p := fun y y1 y2 =>
    ⟨⟨feas_full.2 ⟨hi, y1⟩, y2.1⟩, ⟨y1, p1, p2⟩, (H.marks.col p p1 p2).1, y2.2⟩
  have o : C.ok i p ↔ lo i ≤ (mk p).2 := by
    rw [(hC i p).1]
    exact ⟨fun ⟨z, z1, z2⟩ => z1.2.trans z2.2.2, fun k => ⟨lo i, ok _ B.clip ⟨le_rfl, k⟩⟩⟩
  refine ⟨o, fun k => ?_⟩
  obtain ⟨⟨x, x1, x2, x3⟩, -, -⟩ := (tops_of hi hV ⟨p1, p2⟩).up B (fun x => score_small H.sorted _ _) k
  obtain ⟨z, ⟨z1, z2⟩, z3⟩ := (hC i p).2 (o.2 k)
  have z' := (feas_full.1 z1.1.1).2
  have z'' : z ≤ (mk p).2 := z1.2.2.2
  have up := z2 x (ok x x1 x2)
  have dn := hV.le z p (feas_full.2 ⟨z', p1, p2⟩)
  simp only [legFirst, if_pos z''] at dn
  have e : C.val i p = f i z + score Z (a, z) (mk p) := z3.symm
  have e' : f i x + score Z (a, x) (mk p) ≤ f i z + score Z (a, z) (mk p) := up
  rw [e]; omega

/-- **Pivots.**  The sites are not after the terminals: `x₁ ≤ j`. -/
theorem pivots_pick (H : ClipFit X a b Λ L Z mk f lo) (hpn : X.p₁ - X.p₀ ≤ n) {low w : ℤ → Steps ℤ} {c : Entry} {h : ℤ → Steps ℤ} (hl : ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → (low i).val = lo i ∧ (low i).cost ≤ κ)
    (hh : ∀ p, X.p₀ ≤ p → p ≤ X.p₁ → (h p).val = (mk p).2 ∧ (h p).cost ≤ κ) (hc : c.Reads (full X.p₀ X.p₁ z₀ z₁) (legSecond Z b mk L) κ) {i : ℤ} (hi : X.i₀ ≤ i ∧ i ≤ X.i₁) {V : ℤ → ℤ}
    (hV : Top X.right (f i) (legFirst Z a mk L) V) (hw : ∀ p, X.p₀ ≤ p → p ≤ X.p₁ → (w p).val = V p ∧ (w p).cost ≤ κ) {C : PMat} (hC : IsProd (clipMat X f lo) (legA Z a X.x₀ X.x₁ X.p₀ X.p₁ mk) C)
    {j q q' : ℤ} (hj : z₀ ≤ j ∧ j ≤ z₁) (hx : X.x₁ ≤ j) (h1 : X.p₀ ≤ q) (h2 : q ≤ q') (h3 : q' ≤ X.p₁) {r : Option (ℤ × ℤ × ℤ)} (hr : IsAnswer (within (offer C (legB Z b X.p₀ X.p₁ z₀ z₁ mk) i) q q') j r) :
    IsLeast (Winners q q' fun p => V p + legSecond Z b mk L p j) (pivotsT low w c h i j q q' r).val.1 ∧ (pivotsT low w c h i j q q' r).cost ≤ lg n * (κ + 1) + 1 + 5 * κ := by
  have B := H.bent i hi.1 hi.2
  have l := hl i hi.1 hi.2
  have lj : lo i ≤ j := B.clip.2.trans hx
  have P : ∀ p, q ≤ p → p ≤ q' → X.p₀ ≤ p ∧ p ≤ X.p₁ := fun p p1 p2 => ⟨h1.trans p1, p2.trans h3⟩
  have sa : ∀ p x, 0 ≤ score Z (a, x) (mk p) ∧ score Z (a, x) (mk p) ≤ (Z.length : ℤ) := fun p x => score_small H.sorted _ _
  have sb : ∀ p, 0 ≤ score Z (mk p) (b, j) ∧ score Z (mk p) (b, j) ≤ (Z.length : ℤ) := fun p => score_small H.sorted _ _
  have T : ∀ p, q ≤ p → p ≤ q' → Tops X.x₀ X.x₁ L (f i) (mk p).2 (fun x => score Z (a, x) (mk p)) (V p) := fun p p1 p2 => tops_of hi hV (P p p1 p2)
  have D : ∀ p, q ≤ p → p ≤ q' → (C.ok i p ↔ lo i ≤ (mk p).2) ∧ (lo i ≤ (mk p).2 → C.val i p = V p) := fun p p1 p2 => clip_prod H hi hV hC p (P p p1 p2).1 (P p p1 p2).2
  have ok : ∀ p, q ≤ p → p ≤ q' → (C.ok i p ∧ (legB Z b X.p₀ X.p₁ z₀ z₁ mk).ok p j ↔ lo i ≤ (mk p).2 ∧ (mk p).2 ≤ j) := fun p p1 p2 =>
    ⟨fun k => ⟨(D p p1 p2).1.1 k.1, k.2.2.2⟩, fun k => ⟨(D p p1 p2).1.2 k.1, ⟨P p p1 p2, hj⟩, (H.marks.col p (P p p1 p2).1 (P p p1 p2).2).2, k.2⟩⟩
  match r, hr with
  | none, hr =>
    have no := answer_none (phys := fun p => lo i ≤ (mk p).2 ∧ (mk p).2 ≤ j) ok hr
    set t : ℤ → Steps Bool := fun p => do
      let y ← h p
      return decide (lo i ≤ y) with et
    have tv : ∀ p, q ≤ p → p ≤ q' → ((t p).val = true ↔ lo i ≤ (mk p).2) := fun p p1 p2 => by
      have := (hh p (P p p1 p2).1 (P p p1 p2).2).1
      simp only [et, val_bind, val_pure, this, decide_eq_true_eq]
    have up : Up q q' t := fun p p' p1 pp p2 k => by
      rw [tv p p1 (pp.trans p2)] at k
      rw [tv p' (p1.trans pp) p2]
      rcases pp.eq_or_lt with rfl | pp
      · exact k
      · exact k.trans (H.strict p p' (P p p1 (pp.le.trans p2)).1 pp (P p' (p1.trans pp.le) p2).2).le
    have m0 := first_range t (show q ≤ q' + 1 by omega)
    have mi : ∀ p, q ≤ p → p ≤ q' → (lo i ≤ (mk p).2 ↔ (first q q' t).val ≤ p) := fun p p1 p2 => (tv p p1 p2).symm.trans (first_iff up p1 p2)
    have mc : (first q q' t).cost ≤ lg n * (κ + 1) + 1 := first_cost_le (by omega) fun p p1 p2 => by
      have := (hh p (P p p1 p2).1 (P p p1 p2).2).2
      simp only [et, cost_bind, cost_pure]; omega
    set m := (first q q' t).val with em
    have R : ∀ p, q ≤ p → p ≤ q' → (w p).val = V p ∧ (c p j).val = legSecond Z b mk L p j ∧ (w p).cost ≤ κ ∧ (c p j).cost ≤ κ := fun p p1 p2 =>
      ⟨(hw p (P p p1 p2).1 (P p p1 p2).2).1, (hc p j (feas_full.2 ⟨P p p1 p2, hj⟩)).1, (hw p (P p p1 p2).1 (P p p1 p2).2).2, (hc p j (feas_full.2 ⟨P p p1 p2, hj⟩)).2⟩
    have less : ∀ p, q ≤ p → p < m - 1 → V p + legSecond Z b mk L p j < V (m - 1) + legSecond Z b mk L (m - 1) j := fun p p1 p2 =>
      pivot_low B (sa p) (sa (m - 1)) (sb p) (sb (m - 1)) (T p p1 (by omega)) (T (m - 1) (by omega) (by omega)) lj (H.strict p (m - 1) (P p p1 (by omega)).1 p2 (P (m - 1) (by omega) (by omega)).2)
        (by by_contra k; have := (mi (m - 1) (by omega) (by omega)).1 (not_lt.1 k); omega)
    have more : ∀ p, m < p → p ≤ q' → V p + legSecond Z b mk L p j < V m + legSecond Z b mk L m j := fun p p1 p2 =>
      pivot_high B (sa m) (sa p) (T m m0.1 (by omega)) (T p (by omega) p2) lj (H.strict m p (P m m0.1 (by omega)).1 p1 (P p (by omega) p2).2)
        (by by_contra k; exact no m m0.1 (by omega) ⟨(mi m m0.1 (by omega)).2 le_rfl, not_lt.1 k⟩)
    have ev : (pivotsT low w c h i j q q' none).val = (twoPivotsT w c j q q' m).val := by
      simp only [pivotsT, val_bind, l.1]; rfl
    have ec : (pivotsT low w c h i j q q' none).cost = (low i).cost + ((first q q' t).cost + (twoPivotsT w c j q q' m).cost) := by
      simp only [pivotsT, val_bind, cost_bind, l.1]; rfl
    have ec' : (twoPivotsT w c j q q' m).cost ≤ 4 * κ := by
      unfold twoPivotsT
      split_ifs with c1 c2
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · have u := R m m0.1 (by omega)
        have u' := R (m - 1) (by omega) (by omega)
        simp only [cost_bind, cost_pure]; omega
    have ev' : (twoPivotsT w c j q q' m).val.1 = if m = q then q else if m = q' + 1 then q' else if (w m).val + (c m j).val ≤ (w (m - 1)).val + (c (m - 1) j).val then m - 1 else m := by
      unfold twoPivotsT
      split_ifs with c1 c2 c3
      · rfl
      · rfl
      · simp only [val_bind, val_pure, if_pos c3]
      · simp only [val_bind, val_pure, if_neg c3]
    refine ⟨?_, by rw [ec]; have := l.2; omega⟩
    rw [ev, ev']
    split_ifs with c1 c2 c3
    · refine (only_winner ⟨le_rfl, h2⟩ fun y y1 y2 y3 => ?_).1
      have := more y (by omega) y2
      rwa [c1] at this
    · refine (only_winner ⟨h2, le_rfl⟩ fun y y1 y2 y3 => ?_).1
      have := less y y1 (by omega)
      rwa [c2, add_sub_cancel_right] at this
    · rw [(R m m0.1 (by omega)).1, (R m m0.1 (by omega)).2.1, (R (m - 1) (by omega) (by omega)).1, (R (m - 1) (by omega) (by omega)).2.1] at c3
      refine ⟨⟨⟨by omega, by omega⟩, fun y y1 y2 => ?_⟩, fun y hy => ?_⟩
      · rcases lt_trichotomy y (m - 1) with k | k | k
        · exact (less y y1 k).le
        · rw [k]
        · rcases (show m ≤ y by omega).eq_or_lt with rfl | k
          · exact c3
          · exact (more y k y2).le.trans c3
      · by_contra k
        have := less y hy.1.1 (not_le.1 k)
        have := hy.2 (m - 1) (by omega) (by omega)
        beta_reduce at this
        omega
    · rw [(R m m0.1 (by omega)).1, (R m m0.1 (by omega)).2.1, (R (m - 1) (by omega) (by omega)).1, (R (m - 1) (by omega) (by omega)).2.1] at c3
      refine (only_winner ⟨m0.1, by omega⟩ fun y y1 y2 y3 => ?_).1
      rcases lt_or_gt_of_ne y3 with k | k
      · rcases (show y ≤ m - 1 by omega).eq_or_lt with rfl | k
        · exact not_le.1 c3
        · exact (less y y1 k).trans (not_le.1 c3)
      · exact more y k y2
  | some v, hr =>
    have w := answer_some (φ := fun p => V p + legSecond Z b mk L p j) (phys := fun p => lo i ≤ (mk p).2 ∧ (mk p).2 ≤ j) ok (fun p p1 p2 k => by simp only [legSecond, if_pos k.2, (D p p1 p2).2 k.1]; rfl)
      (fun z z1 z2 z3 y y1 y2 y3 => ⟨z, ⟨z1, z2⟩, z3, pivot_some B (sa z) (sa y) (sb z) (sb y) (T z z1 z2) (T y y1 y2) lj z3 y3⟩) hr
    exact ⟨w.1, Nat.zero_le _⟩

end RangeLIS.Curve
