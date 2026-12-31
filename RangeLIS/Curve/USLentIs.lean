import RangeLIS.Curve.UFAnswerOwn

/-!
# A layer in the version of the opening

**Paper:** `lem:joint`, `lem:layer-solvers`.

`O4`: "one version for each name".  A high cell that was in use at the opening of the period `π` answers all artificial names at a date `t ≥ π` by the versions that the parent has kept.  The state at the opening tells the layers of the captured block (`CaptureGoal`), the parent gives the versions (`Script.Right.opened`), and both states have the same legs at the date `π` (`alike_legs`).

* `loan_weights`: artificial names are whole, so the versions have the weights of the continued family.
* `lent_layer_is`: the layer is right, and costs one search for its number.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (compose sense composeMake meaning)
open DynLIS.CubeOuter (Price)

/-- What `Room` gives for a layer of the opening. -/
theorem room_layer {B n K κ₀ κ : ℕ} (h : Room B n K κ₀ κ) : (K ≤ readK n K κ₀ ∧ κ₀ ≤ readK n K κ₀) ∧ K + 1 ≤ κ := by
  unfold Room at h
  refine ⟨⟨?_, ?_⟩, by omega⟩ <;> unfold readK <;> omega

variable {T₀ : Tools} {B : ℕ} {N : Ind.Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Ind.Truth} {r : Script (composeMake (withNames T₀ B) B N A A')} {κ₀ K k D π t κ κ' : ℕ}

/-- Whole names have no clip on the sites of a term. -/
theorem loan_weights {φ : Fam} {Y : Ind.Depth} {d r₁ x i : ℤ} (h : φ.lo i = d) (h1 : d ≤ r₁) (h2 : r₁ ≤ x) : φ.f π i x - φ.f π i r₁ = rooted r₁ (φ.steep Y π) i x := by
  unfold rooted Fam.steep High.low
  rw [if_neg (by rw [h]; omega), if_neg (by rw [h]; omega)]

/-- **A layer in the version of the opening**, O4. -/
theorem lent_layer_is (a : Asked Z Z' W r κ₀ K k D π t) (hκ : Room B W.n K κ₀ κ) (h : κ ≤ κ') : LentLayerIs Z Z' W r K k π t κ κ' := by
  intro m hm E V hc g hg hb C hC hh γ l hl Bk R
  have F := a.body.frame
  have G := F.good
  have hr := a.right
  obtain ⟨d0, d1, d2⟩ := a.dates
  obtain ⟨re, hE, hV⟩ := hr.opened m π E V hc
  have up := pre_change hr rfl hc
  obtain ⟨-, sl⟩ := a.capture m π up π d0 le_rfl
  replace sl : Slots K W r.I (mg Z Z' W r) (dp Z Z' W r m) (kt W r m) ((composeMake (withNames T₀ B) B N A A').block E) (((sense (withNames T₀ B) B).of N Z Z').means E) (slotT E) (seatT E) π := by
    subst hE; exact sl
  -- the generation at the opening
  obtain ⟨⟨b1, b2⟩, -, -, -⟩ := life_ends (I := r.I) (W := W) G (d0.trans (d1.trans d2)) a.loc_le hg
  have hg' : g ∈ (mg Z Z' W r).G.V (r.I.loc W π) := G.since hg (by rw [← b2]; exact Ind.Place.loc_mono b1 hb) (Ind.Place.loc_mono d0 d1)
  have Al := alike_of F hm.le up a.upto le_rfl hg' hC
  have hh' : (kt W r m).high C = true := Al.high.symm.trans hh
  obtain ⟨-, s2, -⟩ := a.serves hg
  obtain ⟨-, u1⟩ := serves_at (I := r.I) (W := W) (D := π) G d0 le_rfl hg'
  have u2 := (life_ends (I := r.I) (W := W) G d0 le_rfl hg').2.2.1
  have H := a.high hg hC hh
  have H₀ : HighTerm N K W r.I (mg Z Z' W r) (dp Z Z' W r m) (kt W r m) π g C := by
    have H := a.body.term up le_rfl hg' hC
    split_ifs at H with c
    · exact H
    · exact absurd hh' c
  obtain ⟨y1, y2, y3, y4⟩ := F.slopes k D a.upto
  obtain ⟨z1, z2, z3, z4⟩ := F.slopes m π up
  -- the same layer in the two states
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, ((kt W r m).stand C)[γ]? = some l₀ := by
    have := (List.getElem?_eq_some_iff.1 hl).1
    exact ⟨_, List.getElem?_eq_getElem (by rw [← Al.size]; exact this)⟩
  obtain ⟨l', hl', e1, e2⟩ := Al.pair hl₀
  obtain rfl : l = l' := Option.some.inj (hl.symm.trans hl')
  obtain ⟨same1, same2⟩ := alike_legs a.truth hr.place H₀ H Al (u2.trans (d1.trans s2)) (y3.trans z3.symm) hl₀ hl e1 e2 hb u1
  rw [← e1, ← e2] at same1 same2
  -- its number in the block
  obtain ⟨⟨s1, s2'⟩, s3, s4⟩ := sl.layer g hg' C hC hh' γ l₀ hl₀ (H₀.few.2 γ l₀ hl₀).1
  obtain ⟨-, q⟩ := sl.is _ s1
  obtain ⟨⟨r1, r2⟩, r3⟩ := room_layer hκ
  obtain ⟨⟨-, ⟨q3, -⟩⟩, ⟨q5, -⟩, -, q6⟩ := hκ.pays
  have s1 : (seatT E C γ).val < _ := s1
  have s2' : (seatT E C γ).cost ≤ K := s2'
  have s3 : (slotT E (seatT E C γ).val).1 = C := s3
  have s4 : (slotT E (seatT E C γ).val).2.1 = γ := s4
  have vers := fun i (hi : r.φ.Name i) => hV i hi.1 hi.2 _ s1
  revert q
  show (match (slotT E (seatT E C γ).val).2.2 with | .inl Q => _ | .inr Q => _) → _
  rcases hQ : (slotT E (seatT E C γ).val).2.2 with Q | Q
  · rintro ⟨⟨x1, -⟩, -⟩
    have x1 : (kt W r m).high (slotT E (seatT E C γ).val).1 = false := x1
    rw [s3, hh'] at x1; cases x1
  rintro ⟨⟨-, x2, x3, x4, x5, x6⟩, l₁, w1, w2, w3, fits, means⟩
  rw [s3] at x3 x4 x5 x6 w1 fits means
  rw [s4, hl₀] at w1
  obtain rfl : l₀ = l₁ := Option.some.inj w1
  have fit := fits.move r1 (fun _ _ _ => rfl) fun _ _ _ => rfl
  have x0 : (((composeMake (withNames T₀ B) B N A A').block E).term (seatT E C γ).val).x₀ = C.dom.r₁ := by rw [x2]; exact x3
  obtain ⟨c1, c2, c3⟩ := a.box hg hC
  have whole := (fam_ok (Φ := compose (withNames T₀ B) B) (r := r) hr a.start).whole re
  obtain ⟨st₀, st⟩ := H₀.stand
  have ml₀ := List.mem_of_getElem? hl₀
  obtain ⟨-, l1, -⟩ := st.legs l₀ ml₀
  have ver : ∀ i, r.φ.Name i → Q.Is ((dp Z Z' W r m).A C l₀ π) ((dp Z Z' W r m).C C l₀ π) (lentOf ⟨slotT E, seatT E, V⟩ (seatT E C γ).val i).val (rooted C.dom.r₁ (r.φ.steep (dp Z Z' W r k) π) i) ∧ (lentOf ⟨slotT E, seatT E, V⟩ (seatT E C γ).val i).cost ≤ readK W.n K κ₀ := fun i hi => by
    obtain ⟨v1, s, v2, v3⟩ := vers i hi
    have e : (lentOf ⟨slotT E, seatT E, V⟩ (seatT E C γ).val i).val = s := by simp only [lentOf, val_bind, val_pure, v2, Option.getD_some]
    refine ⟨?_, by simp only [lentOf, cost_bind, cost_pure]; omega⟩
    rw [e]
    refine (Low.layerGood.2 W.n K Q _ _ _ _ fits).congr s _ _ ((means s _).1 v3) fun x h1 _ => ?_
    rw [x0]
    exact loan_weights (whole i) c1 (x3.symm.le.trans h1)
  have ow := lent_layer (κ' := κ') (num := (kt W r k).tag C γ) (w := wt Z Z' W r K π t κ C) (m := W.es.length) (Name := r.φ.Name) (rf := inFam (r.Q k) (kt W r k).steep π) (t := t)
    lentLayerP.2 acrossGood.2 H (List.mem_of_getElem? hl) fit ⟨⟨x3, x4, x5, x6⟩, w2.trans e1.symm, w3.trans e2.symm⟩ ⟨same1, same2⟩ ver
    (fun i x hi _ hx => a.family hi (hx.trans (c3.2.2.trans c2))) hb d1 s2 ⟨by omega, q3.trans h⟩
    fun c hc => ⟨(wt_pays (u := acrossGood.1.unit W.n K) q6 (hc ▸ Nat.le_add_left _ _)).1, hc ▸ evs_le_all C.dom _ _⟩
  have vv : R.val = viaS Sum.getRight? .inr (lentLayer ((kt W r k).tag C γ) Q (lentOf ⟨slotT E, seatT E, V⟩ (seatT E C γ).val) (inFam (r.Q k) (kt W r k).steep π) (legScreen l l.A π t) (legScreen l l.C π t)) := by
    show (layerT _ _ _ _ _ _ _ _ _ _ _).val = _
    simp only [layerT, val_bind, val_tick, hQ, val_pure]
  refine ⟨?_, ?_⟩
  · rw [vv]
    refine ⟨rfl, ⟨w2.trans e1.symm, w3.trans e2.symm⟩, _, viaS_good ow fun _ => rfl, ⟨fun _ _ f => patch_on f, fun _ _ f => patch_on f⟩, fun y p h1 h2 h3 h4 => ?_⟩
    have := st.slope.2 l₀ ml₀ π y p hb u1 h1 h2 (e1 ▸ h3) (e2 ▸ h4)
    rw [y2.symm.trans (y4.trans (z4.symm.trans z2))]; exact this
  · show (layerT _ _ _ _ _ _ _ _ _ _ _).cost ≤ _
    simp only [layerT, cost_bind, cost_tick, val_tick, hQ, cost_pure]
    omega

end RangeLIS.Curve.Quest
