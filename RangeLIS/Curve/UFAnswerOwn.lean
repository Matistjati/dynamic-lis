import RangeLIS.Curve.UFAnswerGoals

/-!
# Own versions at a question

**Paper:** `lem:regions`.

`own_layer_is`, `own_flat_is`: the invariant `Searched` at the present date gives, at the key of the date `t`, a right version with a near reference: the last adoption or the last stored entries for real names (at most `P_C` events before `t`), the birth for artificial ones (after `π`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.Curve.Little (Log)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (compose sense composeMake meaning)
open DynLIS.CubeOuter (Price)

/-- The last start at a later key is the last one at every key in between. -/
theorem per_mid {L : List ℕ} {π κ κ' : ℕ} (h : perOf L κ = π) (hπ : π ∈ L) (h1 : 2 * π + 1 ≤ κ') (h2 : κ' ≤ κ) : perOf L κ' = π := by
  unfold perOf at h ⊢
  have e : L.filter (fun x => decide (2 * x + 1 ≤ κ')) = (L.filter fun x => decide (2 * x + 1 ≤ κ)).filter fun x => decide (2 * x + 1 ≤ κ') := by
    rw [List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    by_cases c : 2 * x + 1 ≤ κ'
    · simp [c, c.trans h2]
    · simp [c]
  have ne : L.filter (fun x => decide (2 * x + 1 ≤ κ)) ≠ [] := List.ne_nil_of_mem (List.mem_filter.2 ⟨hπ, by simpa using h1.trans h2⟩)
  obtain ⟨X, x, hX⟩ : ∃ X x, L.filter (fun x => decide (2 * x + 1 ≤ κ)) = X ++ [x] := ⟨_, _, (List.dropLast_append_getLast ne).symm⟩
  rw [hX] at h
  obtain rfl : x = π := by simpa using h
  have h3 : 2 * x < κ' := by omega
  rw [e, hX, List.filter_append]
  simp [h3]

variable {T₀ : Tools} {B : ℕ} {N : Ind.Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Ind.Truth} {r : Script (composeMake (withNames T₀ B) B N A A')} {κ₀ K k D π t κ κ' : ℕ} {g : Gen} {C : Term}

/-- The tale of a generation at the question. -/
noncomputable abbrev lb (Z : Spec A) (Z' : Spec A') (W : Ind.Truth) (r : Script (composeMake (withNames T₀ B) B N A A')) (κ₀ K k D : ℕ) (g : Gen) : Lab :=
  labOf (Φ := compose (withNames T₀ B) B) (sense (withNames T₀ B) B) Z Z' W r B κ₀ K birthP.1 k D g

namespace Asked

theorem loc_le (a : Asked Z Z' W r κ₀ K k D π t) : r.I.loc W t ≤ r.I.loc W D := Ind.Place.loc_mono (a.dates.1.trans a.dates.2.1) a.dates.2.2

/-- The slope of the continued family. -/
theorem slope (a : Asked Z Z' W r κ₀ K k D π t) : (kt W r k).steep = 8 * W.n + 8 ∧ (dp Z Z' W r k).steep = 8 * W.n + 8 := by
  obtain ⟨-, h1, -, h2⟩ := a.body.frame.slopes k D a.upto
  exact ⟨h2, h1.symm.trans h2⟩

/-- **The searches of a generation in use at the date `t` that has its own.** -/
theorem state (a : Asked Z Z' W r κ₀ K k D π t) (hg : g ∈ (mg Z Z' W r).G.V (r.I.loc W t)) (hr : r.φ.real = true ∨ π < r.I.date W g.birth) :
    ∃ n : St, Comp.GroupSt.searches (r.play W.seed k) g.name = some n ∧ (lb Z Z' W r κ₀ K k D g).StIs g r.φ.real (keyBorn r W g) (min (keyAt r k D) (2 * (lb Z Z' W r κ₀ K k D g).L + 1)) n ∧
      (keyBorn r W g ≤ keyOf π t ∧ keyOf π t ≤ min (keyAt r k D) (2 * (lb Z Z' W r κ₀ K k D g).L + 1)) ∧ (r.φ.real = false → n.π = π) := by
  have G := a.body.frame.good
  have h0 := a.dates.1.trans a.dates.2.1
  have sv := (serves_at (I := r.I) (W := W) (D := D) G h0 a.dates.2.2 hg).1
  have le : t ≤ (lb Z Z' W r κ₀ K k D g).L := le_useOf G h0 a.dates.2.2 hg
  have has : Has r W k g := by
    unfold Has
    split_ifs with c
    · exact List.ne_nil_of_mem a.start
    · exact ⟨π, a.start, hr.resolve_left c⟩
  obtain ⟨n, e1, e2, e3⟩ := a.searched _ a.loc_le g hg has
  have k1 : keyBorn r W g ≤ keyOf π t := by
    have := a.dates
    have b0 := (life_ends (I := r.I) (W := W) G h0 le_rfl hg).1.1
    unfold keyBorn keyOf
    split_ifs <;> omega
  refine ⟨n, e1, e2, ⟨k1, le_min a.key.1 ?_⟩, fun c => ?_⟩
  · unfold keyOf; split_ifs <;> omega
  · have no : ¬ r.φ.real = true := by rw [c]; simp
    rw [if_neg no] at e3
    refine e3.trans (per_mid a.key.2 a.start ?_ k1)
    have := hr.resolve_left no
    unfold keyBorn; omega

/-- The frozen family is read at a fixed price. -/
theorem family (a : Asked Z Z' W r κ₀ K k D π t) {i x : ℤ} (hi : r.φ.Name i) (hx : x ≤ r.I.e) :
    (inFam (r.Q k) (kt W r k).steep π i x).val = r.φ.steep (dp Z Z' W r k) π i x ∧ (inFam (r.Q k) (kt W r k).steep π i x).cost ≤ readK W.n K κ₀ := by
  obtain ⟨h1, h2⟩ := steep_reads (Λ := (kt W r k).steep) (a.right.lent k π a.start) (fam_ok (Φ := compose (withNames T₀ B) B) (r := r) a.right a.start) hi hx
  refine ⟨h1.trans ?_, h2.trans (by unfold readK; omega)⟩
  rw [a.slope.1]; unfold Fam.steep cont; rw [a.slope.2]

end Asked

/-- What the allowance pays for. -/
theorem Room.pays {n : ℕ} (h : Room B n K κ₀ κ) : ((ownLayerP.1.unit n (readK n K κ₀) ≤ κ ∧ lentSideP.1.unit n (readK n K κ₀) ≤ κ) ∧ (lentLayerP.1.unit n (readK n K κ₀) ≤ κ ∧ flatSidePrf.1.unit n (readK n K κ₀) ≤ κ)) ∧
    (acrossGood.1.unit n K + 1 ≤ κ ∧ readK n K κ₀ ≤ κ) ∧ 2 * Log.price.1.unit (2 * n ^ B + 2) 0 + 2 * K + 4 ≤ κ ∧ acrossGood.1.unit n K + K + 3 ≤ κ + 1 := by
  have h1 := ansP.2 n (readK n K κ₀)
  have h2 : acrossGood.1.unit n K ≤ acrossGood.1.unit n (readK n K κ₀) := DynLIS.CubeBlock.K3.unit_mono_right _ _ (by unfold readK; omega)
  dsimp only at h1
  unfold Room at h
  omega

/-- The allowance of a term pays for its events since the reference. -/
theorem wt_pays {p c e u : ℕ} (hu : u + K + 3 ≤ κ + 1) (h : c ≤ K * (p + 1) + e) : ((K + 2) * c ≤ κ * (K + 3) * (p + 1 + e) ∧ u * (p + 1 + c) ≤ κ * (K + 3) * (p + 1 + e)) ∧ (K * c ≤ κ * (K + 3) * (p + 1 + e) ∧ K * (p + c) ≤ κ * (K + 3) * (p + 1 + e)) ∧ c ≤ κ * (K + 3) * (p + 1 + e) := by
  have h1 : p + 1 + c ≤ (K + 3) * (p + 1 + e) := by nlinarith [Nat.zero_le (K * e)]
  have key : ∀ x y, x ≤ κ → y ≤ p + 1 + c → x * y ≤ κ * (K + 3) * (p + 1 + e) := fun x y hx hy => by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul hx (hy.trans h1)
  exact ⟨⟨key _ _ (by omega) (by omega), key _ _ (by omega) le_rfl⟩, ⟨key _ _ (by omega) (by omega), key _ _ (by omega) (by omega)⟩, by have := key 1 c (by omega) (by omega); omega⟩

/-! ### The four facts about the life of a term -/

section
variable (a : Asked Z Z' W r κ₀ K k D π t) (hg : g ∈ (mg Z Z' W r).G.V (r.I.loc W t))
include a hg

theorem Asked.serves : r.I.date W g.birth ≤ t ∧ t ≤ r.I.until_ W (mg Z Z' W r).G g D ∧ r.I.D₀ ≤ r.I.date W g.birth :=
  ⟨(serves_at a.body.frame.good (a.dates.1.trans a.dates.2.1) a.dates.2.2 hg).1, (serves_at a.body.frame.good (a.dates.1.trans a.dates.2.1) a.dates.2.2 hg).2, (life_ends a.body.frame.good a.upto.le.2.1 a.loc_le hg).1.1⟩

theorem Asked.box (hC : C ∈ g.terms) : r.I.d ≤ C.dom.r₁ ∧ C.dom.c₂ ≤ r.I.e ∧ C.dom.Proper := by
  obtain ⟨b1, -, b2, b3⟩ := in_group a.body.frame.good hg hC
  obtain ⟨g1, g2⟩ : (mg Z Z' W r).G.d = r.I.d ∧ (mg Z Z' W r).G.e = r.I.e := a.body.frame.shows.ends
  exact ⟨g1 ▸ b2, g2 ▸ b3, b1⟩

theorem Asked.high (hC : C ∈ g.terms) (hh : (kt W r k).high C = true) : HighTerm N K W r.I (mg Z Z' W r) (dp Z Z' W r k) (kt W r k) D g C := by
  have H := a.body.term a.upto a.loc_le hg hC
  split_ifs at H with c
  · exact H
  · exact absurd hh c

theorem Asked.flat (hC : C ∈ g.terms) (hh : (kt W r k).high C = false) : FlatTerm K W r.I (mg Z Z' W r) (kt W r k) D g C := by
  have H := a.body.term a.upto a.loc_le hg hC
  split_ifs at H with c
  · exact absurd (hh.symm.trans c) (by simp)
  · exact H
end

/-- **An own version of a layer is right.** -/
theorem own_layer_is (a : Asked Z Z' W r κ₀ K k D π t) (hκ : Room B W.n K κ₀ κ) (h : κ ≤ κ') : OwnLayerIs Z Z' W r K k π t κ κ' := by
  intro g hg hr C hC hh γ l hl R
  obtain ⟨n, e1, is, ⟨k1, k2⟩, e2⟩ := a.state hg hr
  obtain ⟨s1, s2, s3⟩ := a.serves hg
  obtain ⟨b1, b2, b3⟩ := a.box hg hC
  obtain ⟨⟨⟨q1, -⟩, -⟩, ⟨q3, q4⟩, q5, q6⟩ := hκ.pays
  have H := a.high hg hC hh
  obtain ⟨H₀, st⟩ := H.stand
  have ml := List.mem_of_getElem? hl
  obtain ⟨l0, l1, -⟩ := st.legs l ml
  have hγ : γ < ((lb Z Z' W r κ₀ K k D g).tale C).m := (List.getElem?_eq_some_iff.1 hl).1
  obtain ⟨x, x1, x2, x3, ⟨d, x4⟩, x5, O, x6, x7⟩ := read_layer (opened := Comp.GroupSt.opened (r.play W.seed k)) is (lab_row (Φ := compose (withNames T₀ B) B) (r := r) a.body a.upto hg) hC hh rfl e1 hγ k1 k2
  have eA : ((lb Z Z' W r κ₀ K k D g).tale C).A γ = (dp Z Z' W r k).A C l := onLay_eq hl _ _
  have eC : ((lb Z Z' W r κ₀ K k D g).tale C).C γ = (dp Z Z' W r k).C C l := onLay_eq hl _ _
  have e0 : ((lb Z Z' W r κ₀ K k D g).tale C).p₀ γ = l.p₀ := onLay_eq hl _ _
  have e0' : ((lb Z Z' W r κ₀ K k D g).tale C).p₁ γ = l.p₁ := onLay_eq hl _ _
  have ead : ((lb Z Z' W r κ₀ K k D g).tale C).ad γ = (dp Z Z' W r k).at_ C l := onLay_eq hl _ _
  rw [eA, eC] at x7
  -- the reference
  have rf : (∃ i, x.v = (dp Z Z' W r k).at_ C l i) ∧ x.v ≤ t ∧ evs (r.I.seen W C.dom) x.v t ≤ K * ((mg Z Z' W r).PC C + 1) + evs (r.I.seen W C.dom) π t := by
    by_cases c : r.φ.real = true
    · rw [if_pos c, keyOf_half] at x3
      obtain ⟨f1, f2, -⟩ := l1.find t (by rw [l0]; exact s1) s2
      have x3 : x.v = (dp Z Z' W r k).at_ C l (l.A.find t).val := x3.trans (by unfold Tale.ref; rw [ead]; exact Tale.ref_eq l1.dates f1 f2)
      have sh := l1.short _ t f1 f2.le s2
      rw [← x3] at sh f1
      have K1 : 1 ≤ K := (Nat.zero_lt_of_lt hγ).trans_le (by have := H.few.1; show ((kt W r k).stand C).length ≤ K; omega)
      have := Nat.le_mul_of_pos_left ((mg Z Z' W r).PC C + 1) K1
      exact ⟨⟨_, x3⟩, f1, (sh.trans l1.allow.1).trans (this.trans (Nat.le_add_right _ _))⟩
    · rw [if_neg c] at x3
      have x3 : x.v = r.I.date W g.birth := x3
      refine ⟨⟨0, by rw [x3, l0]⟩, x3 ▸ s1, ?_⟩
      rw [x3, evs_add (r.I.seen W C.dom) (hr.resolve_left c).le s1]; omega
  obtain ⟨r1, r2, r3⟩ := rf
  -- the weights
  have we : (if r.φ.real = true then (lb Z Z' W r κ₀ K k D g).Φ C (keyOf π t) else wts (lb Z Z' W r κ₀ K k D g).φ (lb Z Z' W r κ₀ K k D g).Λ C.dom.r₁ n.π) = rooted C.dom.r₁ (r.φ.steep (dp Z Z' W r k) π) := by
    have w0 : wts r.φ (8 * W.n + 8) C.dom.r₁ π = rooted C.dom.r₁ (r.φ.steep (dp Z Z' W r k) π) := by
      unfold wts cont Fam.steep; rw [a.slope.2]
    by_cases c : r.φ.real = true
    · rw [if_pos c, ← w0]
      show wts r.φ (8 * W.n + 8) C.dom.r₁ (perOf (r.starts k) (keyOf π t)) = _
      rw [a.key.2]
    · rw [if_neg c, ← w0, e2 (by simpa using c)]; rfl
  rw [we] at x7
  have ow := own_layer (κ' := κ') (num := (kt W r k).tag C γ) (w := wt Z Z' W r K π t κ C) (m := W.es.length) (Name := r.φ.Name) (rf := inFam (r.Q k) (kt W r k).steep π) (t := t)
    ownLayerP.2 acrossGood.2 H ml x6 x7 ⟨x4.trans (by unfold Tale.slab; rw [e0, e0']; rfl), x5.1, x5.2⟩ r1 r2 s2 (fun i hi => hi)
    (fun i x f => a.family (feas_full.1 f).1 ((feas_full.1 f).2.2.trans (b3.2.2.trans b2)))
    (by show K ≤ readK W.n K κ₀; unfold readK; omega) ⟨by omega, q1.trans h⟩ fun c hc => ⟨(wt_pays (u := acrossGood.1.unit W.n K) q6 (hc ▸ r3)).1, hc ▸ evs_le_all C.dom _ _⟩
  have vv : R.val = viaS Sum.getLeft? .inl (ownLayerT ((kt W r k).tag C γ) x (inFam (r.Q k) (kt W r k).steep π) (l.rA x.v) (l.rC x.v) (legScreen l l.A x.v t) (legScreen l l.C x.v t)) := by
    show (layerT _ _ _ _ _ _ _ _ _ _ _).val = _
    simp only [layerT, val_bind, val_tick, x1, val_pure]
  refine ⟨?_, ?_⟩
  · rw [vv]
    have ax : ∀ (num : ℕ) (f p c : Entry) (P Q : Screen), (ownLayerT num x f p c P Q).name = num ∧ (ownLayerT num x f p c P Q).p₀ = x.K.X.p₀ ∧ (ownLayerT num x f p c P Q).p₁ = x.K.X.p₁ := fun num f p c P Q => by
      unfold ownLayerT; cases x.s <;> exact ⟨rfl, rfl, rfl⟩
    obtain ⟨n1, n2, n3⟩ := ax ((kt W r k).tag C γ) (inFam (r.Q k) (kt W r k).steep π) (l.rA x.v) (l.rC x.v) (legScreen l l.A x.v t) (legScreen l l.C x.v t)
    refine ⟨n1, ⟨n2.trans (by rw [x4]; exact e0), n3.trans (by rw [x4]; exact e0')⟩, _, viaS_good ow fun _ => rfl, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun y p h1 h2 h3 h4 => ?_⟩
    obtain ⟨i, hi⟩ := r1
    exact st.slope.2 l ml x.v y p (by rw [hi, ← l0]; exact l1.dates.monotone (Nat.zero_le i)) (r2.trans s2) h1 h2 h3 h4
  · have : R.cost ≤ 2 * Log.price.1.unit (2 * W.n ^ B + 2) 0 + 1 + 1 := by
      show (layerT _ _ _ _ _ _ _ _ _ _ _).cost ≤ _
      simp only [layerT, cost_bind, cost_tick, val_tick, x1, cost_pure]
      have : ((bk W r k).layer g C γ (keyOf π t)).cost ≤ 2 * Log.price.1.unit (2 * W.n ^ B + 2) 0 + 1 := x2
      omega
    omega

/-- The weights of a term at the question. -/
theorem Asked.weights (a : Asked Z Z' W r κ₀ K k D π t) {ϖ : ℕ} (h : r.φ.real = false → ϖ = π) :
    (if r.φ.real = true then (lb Z Z' W r κ₀ K k D g).Φ C (keyOf π t) else wts (lb Z Z' W r κ₀ K k D g).φ (lb Z Z' W r κ₀ K k D g).Λ C.dom.r₁ ϖ) = rooted C.dom.r₁ (r.φ.steep (dp Z Z' W r k) π) := by
  have w0 : wts r.φ (8 * W.n + 8) C.dom.r₁ π = rooted C.dom.r₁ (r.φ.steep (dp Z Z' W r k) π) := by
    unfold wts cont Fam.steep; rw [a.slope.2]
  by_cases c : r.φ.real = true
  · rw [if_pos c, ← w0]
    show wts r.φ (8 * W.n + 8) C.dom.r₁ (perOf (r.starts k) (keyOf π t)) = _
    rw [a.key.2]
  · rw [if_neg c, ← w0, h (by simpa using c)]; rfl

/-- **An own version of another term is right.** -/
theorem own_flat_is (a : Asked Z Z' W r κ₀ K k D π t) (hκ : Room B W.n K κ₀ κ) (h : κ ≤ κ') : OwnFlatIs Z Z' W r K k π t κ κ' := by
  intro g hg hr C hC hh
  obtain ⟨n, e1, is, ⟨k1, k2⟩, e2⟩ := a.state hg hr
  obtain ⟨s1, s2, s3⟩ := a.serves hg
  obtain ⟨b1, b2, b3⟩ := a.box hg hC
  obtain ⟨⟨-, -, q2⟩, ⟨q3, q4⟩, q5, q6⟩ := hκ.pays
  have F := a.body.frame
  obtain ⟨x, x1, x2, x3, d, x4⟩ := read_flat (opened := Comp.GroupSt.opened (r.play W.seed k)) is (lab_row (Φ := compose (withNames T₀ B) B) (r := r) a.body a.upto hg) hC hh e1 k1 k2
  rw [a.weights e2] at x4
  have rf : (r.I.date W g.birth ≤ x.v ∧ x.v ≤ t) ∧ evs (r.I.seen W C.dom) x.v t ≤ K * ((mg Z Z' W r).PC C + 1) + evs (r.I.seen W C.dom) π t := by
    by_cases c : r.φ.real = true
    · rw [if_pos c] at x3
      unfold FlatTale.Near at x3
      rw [keyOf_half] at x3
      exact ⟨x3.1, x3.2.trans (Nat.le_add_right _ _)⟩
    · rw [if_neg c] at x3
      have x3 : x.v = r.I.date W g.birth := x3
      refine ⟨⟨x3.ge, x3 ▸ s1⟩, ?_⟩
      rw [x3, evs_add (r.I.seen W C.dom) (hr.resolve_left c).le s1]; omega
  obtain ⟨⟨r1, r2⟩, r3⟩ := rf
  have ow := own_flat (κ' := κ') (w := wt Z Z' W r K π t κ C) (m := W.es.length) (Name := r.φ.Name) (rf := inFam (r.Q k) (kt W r k).steep π) (t := t)
    flatSidePrf.2 a.truth a.right.place F.shows F.good ⟨b1, b2⟩ (a.flat hg hC hh) s3 ((life_ends F.good a.upto.le.2.1 a.loc_le hg).2.2.1.trans a.upto.le.2.2) x4 (fun i hi => hi)
    (fun i x f => a.family (feas_full.1 f).1 ((feas_full.1 f).2.2.trans (b3.2.2.trans b2))) r1 r2 s2 ⟨by omega, q2.trans h⟩ fun c hc => ⟨(wt_pays (u := acrossGood.1.unit W.n K) q6 (hc ▸ r3)).2, hc ▸ evs_le_all C.dom _ _⟩
  have vv : (flatT (kt W r k) (bk W r k) (r.Q k) (kt W r k).steep π t none g C).val = ⟨C.name, C.dom, ownSide x.pick x.X (inFam (r.Q k) (kt W r k).steep π) x.a x.J ((kt W r k).across C x.v t)⟩ := by
    simp only [flatT, val_bind, val_tick, x1, val_pure]
  refine ⟨?_, ?_⟩
  · rw [vv]; exact ⟨rfl, rfl, _, ow⟩
  · have : ((bk W r k).flat g C (keyOf π t)).cost ≤ 2 * Log.price.1.unit (2 * W.n ^ B + 2) 0 + 1 := x2
    simp only [flatT, cost_bind, cost_tick, val_tick, x1, cost_pure]
    omega

end RangeLIS.Curve.Quest
