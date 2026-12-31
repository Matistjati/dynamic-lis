import RangeLIS.Curve.UFAnswerGoals

/-!
# Another term in the version of the opening

**Paper:** `thm:levels`.

`lent_flat_is`: a term that is not a high cell and was in use at the opening of the period `π` answers all artificial names at a date `t ≥ π` by the versions that the parent has kept: `O4`, "one version for each name".  The state at the opening tells the terms of the block (`CaptureGoal`), the parent the versions (`Script.Right.opened`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.PaperText.Below (bits)
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (compose sense composeMake meaning)
open DynLIS.CubeOuter (Price)

/-- A term of the block with a larger price of the reads. -/
theorem fits_up {Q : Low.Plain} {A : Mat} {n κ κ' : ℕ} {Λ : ℤ} (h : Q.Fits A n κ Λ) (hκ : κ ≤ κ') : Q.Fits A n κ' Λ :=
  ⟨h.slab, h.first, ⟨h.drops.one, fun x j k => ⟨(h.drops.reads x j k).1, (h.drops.reads x j k).2.trans hκ⟩, h.drops.rising, h.drops.anti⟩, h.far⟩

/-- What `Room` gives for a term that is not a high cell. -/
theorem room_flat {B n K κ₀ κ : ℕ} (h : Room B n K κ₀ κ) : (K ≤ readK n K κ₀ ∧ 2 * κ₀ ≤ readK n K κ₀) ∧ lentSideP.1.unit n (readK n K κ₀) ≤ κ ∧ 2 * K + 4 ≤ κ := by
  have a := ansP.2 n (readK n K κ₀)
  unfold Room at h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold readK; omega
  · unfold readK; omega
  · dsimp only at a; omega
  · omega

theorem wt_room {κ K p c : ℕ} (h : 1 ≤ κ) : (K * c ≤ κ * (K + 3) * (p + 1 + c) ∧ K * (p + c) ≤ κ * (K + 3) * (p + 1 + c)) ∧ c ≤ κ * (K + 3) * (p + 1 + c) := by
  have k1 : K ≤ κ * (K + 3) := (Nat.le_add_right K 3).trans (Nat.le_mul_of_pos_left _ h)
  have k2 : 1 ≤ κ * (K + 3) := Nat.mul_pos h (Nat.succ_pos _)
  exact ⟨⟨Nat.mul_le_mul k1 (by omega), Nat.mul_le_mul k1 (by omega)⟩, (show c ≤ p + 1 + c by omega).trans (Nat.le_mul_of_pos_left _ k2)⟩

/-- **The versions of one term in a loan.** -/
theorem lent_term {K κ₀ u : ℕ} {W : Ind.Truth} {I : Ind.Place} {M : Meaning} {Y : Ind.Depth} {T : TermKit} {E : Took} {V : Low.Versions Low.Ver} {means : ℕ → Low.Ver → (ℤ → ℤ) → Prop} {n₀ n₁ : ℤ} {F : Mat} {g : Gen} {C : Term}
    (sl : Slots K W I M Y T (blockT E) means (slotT E) (seatT E) u) (hV : V.Is (blockT E) means n₀ n₁ F κ₀) (hg : g ∈ M.G.V (I.loc W u)) (hC : C ∈ g.terms) (hh : T.high C = false) (hr : C.dom.r₁ ≤ C.dom.r₂) :
    (seatT E C 0).cost ≤ K ∧ ∃ (Q : Low.Plain) (A : Mat), (slotT E (seatT E C 0).val).2.2 = .inl Q ∧ (Q.x₀ = C.dom.r₁ ∧ Q.x₁ = C.dom.r₂ ∧ Q.z₀ = C.dom.c₁ ∧ Q.z₁ = C.dom.c₂) ∧ (∀ x j, (One.half C.dom).Feas x j → A x j = I.score W u x j) ∧ Q.Fits A W.n K (2 * W.n) ∧
      ∀ i, n₀ ≤ i → i ≤ n₁ → ∀ w : Steps (Vec × Sw), w = (do let s ← lentOf ⟨slotT E, seatT E, V⟩ (seatT E C 0).val i; return s.one) → Low.OneIs Q.a Q.slab A w.val (rooted C.dom.r₁ F i) ∧ w.cost ≤ κ₀ := by
  obtain ⟨⟨s1, s2⟩, s3, -⟩ := sl.flat g hg C hC hh
  obtain ⟨-, q⟩ := sl.is _ s1
  have vs := fun i h1 h2 => hV i h1 h2 _ s1
  refine ⟨s2, ?_⟩
  rw [s3] at q
  match e : (slotT E (seatT E C 0).val).2.2, q with
  | .inr Q, q => have := q.1.1; rw [hh] at this; cases this
  | .inl Q, ⟨⟨_, q1, ax⟩, A, q2, q3, q4⟩ =>
    refine ⟨Q, A, rfl, ax, q2, q3, fun i h1 h2 w hw => ?_⟩
    obtain ⟨v1, s, v2, v3⟩ := vs i h1 h2
    have v3 := (q4 _ _).1 v3
    rw [q1] at v3
    have one : w.val = s.one ∧ w.cost ≤ κ₀ := by
      rw [hw]
      unfold lentOf
      simp only [val_bind, val_pure, cost_bind, cost_pure, v2, Option.getD_some, Nat.add_zero]
      exact ⟨trivial, v1⟩
    refine ⟨?_, one.2⟩
    rw [one.1]
    refine v3.congr (by show Q.x₀ ≤ Q.x₁; rw [ax.1, ax.2.1]; exact hr) fun x _ _ => ?_
    show F i x - F i Q.x₀ = F i x - F i C.dom.r₁
    rw [ax.1]

variable {T₀ : Tools} {B : ℕ} {N : Ind.Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Ind.Truth} {r : Script (composeMake (withNames T₀ B) B N A A')} {κ₀ K k D π t κ κ' : ℕ}

/-- **Another term in the version of the opening**, O4. -/
theorem lent_flat_is (a : Asked Z Z' W r κ₀ K k D π t) (hκ : Room B W.n K κ₀ κ) (h : κ ≤ κ') : LentFlatIs Z Z' W r K k π t κ κ' := by
  intro m hm E V hc g hg hb C hC hh Bk
  have F := a.body.frame
  have G := F.good
  have hr := a.right
  obtain ⟨d0, d1, d2⟩ := a.dates
  obtain ⟨re, hE, hV⟩ := hr.opened m π E V hc
  have up := pre_change hr rfl hc
  obtain ⟨-, sl⟩ := a.capture m π up π d0 le_rfl
  replace sl : Slots K W r.I (mg Z Z' W r) (dp Z Z' W r m) (kt W r m) (blockT E) (((sense (withNames T₀ B) B).of N Z Z').means E) (slotT E) (seatT E) π := by rw [hE]; exact sl
  replace hV : V.Is (blockT E) (((sense (withNames T₀ B) B).of N Z Z').means E) r.φ.n₀ r.φ.n₁ (r.φ.f π) κ₀ := hV
  -- the generation at the opening
  have ht : r.I.loc W t ≤ r.I.loc W D := Ind.Place.loc_mono (d0.trans d1) d2
  obtain ⟨⟨b1, b2⟩, b3, b4, -⟩ := life_ends (I := r.I) (W := W) G (d0.trans (d1.trans d2)) ht hg
  have hg' : g ∈ (mg Z Z' W r).G.V (r.I.loc W π) := G.since hg (by rw [← b2]; exact Ind.Place.loc_mono b1 hb) (Ind.Place.loc_mono d0 d1)
  have Al := alike_of F hm.le up a.upto le_rfl hg' hC
  have hh' : (kt W r m).high C = false := Al.high.symm.trans hh
  obtain ⟨⟨r1, r2⟩, rr, r4⟩ := room_flat hκ
  have fam : r.φ.Ok r.I W.n N.S π := by
    obtain ⟨i, -, c, e, ch⟩ := mem_starts.1 a.start
    exact hr.fam _ (List.mem_of_getElem? e) ch
  have lent := hr.lent k π a.start
  obtain ⟨-, y1, -, -⟩ := F.slopes k D a.upto
  obtain ⟨i1, i2, i3, i4⟩ := in_group G hg hC
  have whole := fam.whole re
  have low : r.I.d ≤ C.dom.r₁ := i3
  have top : C.dom.c₂ ≤ r.I.e := i4
  obtain ⟨s2, Q, A₀, e, ax, q2, q3, q4⟩ := lent_term sl hV hg' hC hh' i1.1.1
  have H := a.body.term a.upto ht hg hC
  rw [if_neg (by rw [hh]; simp)] at H
  have sv := serves_at G (d0.trans d1) d2 hg
  -- the program
  have prog : flatT (kt W r k) Bk (r.Q k) (kt W r k).steep π t (some ⟨slotT E, seatT E, V⟩) g C = ⟨⟨C.name, C.dom, lentSide Q.slab (fun i => do let s ← lentOf ⟨slotT E, seatT E, V⟩ (seatT E C 0).val i; return s.one) (inFam (r.Q k) (kt W r k).steep π) Q.a ((kt W r k).across C π t)⟩, 1 + (seatT E C 0).cost⟩ := by
    unfold flatT
    have ex : ∀ (x : Steps (One.LowS (Vec × Sw))) v c, x.val = v → x.cost = c → x = ⟨v, c⟩ := fun x v c h h' => by subst h; subst h'; rfl
    refine ex _ _ _ ?_ ?_
    · simp only [val_bind, e, val_pure]
    · simp only [cost_bind, cost_tick, val_bind, e, cost_pure, Nat.add_zero]
  rw [prog]
  refine ⟨⟨rfl, rfl, refOf W r.I C.dom π t, ?_⟩, by dsimp only; omega⟩
  refine lent_flat (κ := readK W.n K κ₀) lentSideP.2 a.truth hr.place F.shows G ⟨low, top⟩ H b1 (b4.trans a.upto.le.2.2) q2 (fits_up q3 r1) ax (fun i hi => ?_) (fun i x hi x1 x2 => ?_) hb d1 sv.2 ⟨by omega, rr.trans h⟩ fun c hc => ?_
  · obtain ⟨o1, o2⟩ := q4 i hi.1 hi.2 _ rfl
    refine ⟨o1.congr (by show Q.x₀ ≤ Q.x₁; rw [ax.1, ax.2.1]; exact i1.1.1) fun x x1 _ => ?_, by omega⟩
    have x1 : C.dom.r₁ ≤ x := by rw [← ax.1]; exact x1
    unfold rooted Fam.steep High.low
    rw [whole i, if_neg (by omega), if_neg (by omega)]
  · obtain ⟨o1, o2⟩ := steep_reads (Λ := (kt W r k).steep) lent fam hi (x2.trans (i1.2.2.trans top))
    exact ⟨o1.trans (by show cont r.φ _ π i x = High.low _ _ _ i x; rw [y1]), o2.trans r2⟩
  · obtain ⟨w1, w2⟩ := wt_room (K := K) (p := (mg Z Z' W r).PC C) (c := c) (show 1 ≤ κ by omega)
    subst hc
    exact ⟨⟨w1, w2⟩, evs_le_all _ _ _⟩

end RangeLIS.Curve.Quest
