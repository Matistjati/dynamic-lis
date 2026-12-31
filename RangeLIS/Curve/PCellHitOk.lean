import RangeLIS.Curve.PCellHitFlank
import RangeLIS.Curve.KBillRoles
import RangeLIS.Curve.QHScreen
import RangeLIS.Curve.THStay
import RangeLIS.Curve.IInduct

/-!
# D6, one event on the span of a high cell: **`hitOk : HitOk B`**, **`restOk : RestOk B`**

**Paper:** `lem:setup`.

* `Env.short`: the span has at most `n / 8` events: `V c ≤ Λ ≤ n`.
* `Env.role_rank`: every group of a flank is within its place `k` through the whole life: it has at most `max(S², y/A · S²)/4` points at its birth and at most the whole quota `p / S` of events (D3).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.PaperText.Below (Ev bits evsAt)
open RangeLIS.BelowHalf.Store (Table tableGood)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Little (Log)
open DynLIS.CubeOuter (Price)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {st : Stage} {k : ℕ × ℕ} {κ₀ B b K K₁ K' D v : ℕ} {I : Place} {q : Plot}

/-! ### Numbers -/

theorem four_le_bits (n : ℕ) : 4 ≤ bits n := by
  have h := two_bits n
  by_contra c
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show bits n ≤ 3 by omega)
  omega

theorem Env.slack (h : Env B b p st k κ₀ K K₁ K' A Z W I q v) (hb : 1 ≤ b) : 8 ≤ (2 * bits p.n) ^ b :=
  (by have := four_le_bits p.n; omega : 8 ≤ 2 * bits p.n).trans (Nat.le_self_pow (by omega) _)

/-- **The events of the span** through the life of the cell. -/
theorem Env.short (h : Env B b p st k κ₀ K K₁ K' A Z W I q v) (hb : 1 ≤ b) : 8 * (home I q).loc W v ≤ W.n := by
  have hW := h.truth.1
  have s := h.site
  have V := (h.slack hb).trans h.big.place.num.bins
  have S0 : 1 ≤ st.N.S := by rw [h.big.place.num.same.1]; exact h.big.par.one.1
  have lab := s.place.labels
  have box := s.box
  have t1 : (I.score W q.D q.dom.r₁ q.dom.c₂).toNat ≤ W.n := by
    have := RangeLIS.PaperText.Below.tr_le_heights (P := I.file W q.D) (a := I.a) (b := I.b) (x := q.dom.r₁) (z := q.dom.c₂) (by omega)
    show ((RangeLIS.PaperText.Below.tr (I.file W q.D) I.a I.b q.dom.r₁ q.dom.c₂ : ℕ) : ℤ).toNat ≤ _
    omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < st.N.S by omega)
  calc st.N.S * (8 * (home I q).loc W v) = 8 * ((home I q).loc W v * st.N.S) := by ring
    _ ≤ st.N.V * q.p := Nat.mul_le_mul V s.quota
    _ ≤ st.N.S * (I.score W q.D q.dom.r₁ q.dom.c₂).toNat := s.tall.1
    _ ≤ _ := Nat.mul_le_mul_left _ t1

theorem Env.fan_le (h : Env B b p st k κ₀ K K₁ K' A Z W I q v) (hb : 1 ≤ b) : 1 ≤ q.fx.N.F ∧ q.fx.N.F ≤ W.n := by
  have a := h.big.par
  have c := h.slack hb
  rw [h.site.fix]
  show 1 ≤ st.N.F ∧ st.N.F ≤ W.n
  rw [h.big.place.num.same.2, h.truth.2]
  refine ⟨a.one.2.1, ?_⟩
  calc p.F ≤ (2 * bits p.n) ^ b * (p.F * p.J 0) := (Nat.le_mul_of_pos_right _ (a.one.2.2.1 0)).trans (Nat.le_mul_of_pos_left _ (by omega))
    _ ≤ p.n := a.first.trans a.one.2.2.2

/-- The events of a group are events of its flank. -/
theorem spot_loc (F : Flank A) {r : Role} (h1 : F.J.a ≤ r.x) (h2 : r.y ≤ F.J.b) (D : ℕ) : (F.spot r).loc W D ≤ F.J.loc W D :=
  Place.own_le (C := F.spot r) (I := F.J) ⟨rfl, ⟨h1, h2⟩, ⟨le_rfl, le_rfl⟩, le_rfl⟩

/-- **Every group stays within its place**, D3. -/
theorem Env.role_rank (h : Env B b p st k κ₀ K K₁ K' A Z W I q v) (hb : 1 ≤ b) {F : Flank A} {T : ℕ → ℕ} {κ : ℕ} (own : F.Own W q.fx.N q.p T κ) {r : Role} (hr : r ∈ F.net.roles) (h1 : F.J.a ≤ r.x) (h2 : r.y ≤ F.J.b)
    (hl : F.J.loc W D ≤ (home I q).loc W v) : (F.spot r).Rank W p k D := by
  have a := own.start r hr
  have l := (spot_loc (W := W) F h1 h2 D).trans hl
  have quota := h.site.quota
  have hS := h.big.place.num.same.1
  have wide := (Nat.mul_le_mul_right st.N.G (h.slack hb)).trans h.big.place.num.wide.1
  rw [h.site.fix] at a
  simp only at a
  refine h.rank _ ?_
  show ((F.spot r).pop W F.J.D₀).card + (F.spot r).loc W D ≤ p.S ^ 2 ∨ 2 * st.N.G * (((F.spot r).pop W F.J.D₀).card + (F.spot r).loc W D) ≤ q.p
  rw [← hS]
  generalize ((F.spot r).pop W F.J.D₀).card = c at a ⊢
  generalize (F.spot r).loc W D = e at l ⊢
  have G0 := h.big.place.num.one.2.1
  have e1 : e * st.N.S ≤ q.p := (Nat.mul_le_mul_right _ l).trans quota
  have e2 : 8 * st.N.G * e ≤ q.p := le_trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ wide) e1
  rcases le_total q.p (st.N.G * st.N.S ^ 2) with x | x
  · left
    rw [max_eq_left x] at a
    have c1 : 4 * c ≤ st.N.S ^ 2 := Nat.le_of_mul_le_mul_left (by calc st.N.G * (4 * c) = 4 * st.N.G * c := by ring
                                                                      _ ≤ _ := a) (show 0 < st.N.G by omega)
    have c2 : 8 * e ≤ st.N.S ^ 2 := Nat.le_of_mul_le_mul_left (by calc st.N.G * (8 * e) = 8 * st.N.G * e := by ring
                                                                        _ ≤ _ := e2.trans x) (show 0 < st.N.G by omega)
    omega
  · right
    rw [max_eq_right x] at a
    have a' : 4 * (st.N.G * c) ≤ q.p := by rw [← Nat.mul_assoc]; exact a
    have b' : 8 * (st.N.G * e) ≤ q.p := by rw [← Nat.mul_assoc]; exact e2
    calc 2 * st.N.G * (c + e) = 2 * (st.N.G * c) + 2 * (st.N.G * e) := by ring
      _ ≤ q.p := by omega

/-! ### The turned grid -/

theorem own_turned (I : Place) (u t : ℕ) : (I.turn W).own W u t = (I.own W u t).map (Ev.turn W.X W.n) := by
  unfold Place.own
  show (evsAt W.X W.n W.es (!I.g) u t).filter _ = _
  rw [evs_turn, List.filter_map]
  congr 1
  refine List.filter_congr fun v _ => ?_
  show decide (Ev.InBox _ _ _ _ (v.turn W.X W.n)) = _
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  unfold Ev.InBox Ev.turn RangeLIS.PaperText.Below.turnPt Place.turn
  simp only; omega

/-! ### The price -/

theorem hit_mild (B : ℕ) : Mild fun n _ => 2 * Flank.hitC n (bits n) B := by
  have mb : Mild fun n _ => bits n := ⟨1, fun n K hK => by rw [pow_one, pow_one]; nlinarith [Nat.zero_le (bits n), Nat.mul_le_mul_left (bits n) hK]⟩
  have m16 : Mild fun n K => DynLIS.CubeOuter.lg (16 * n) := (Mild.lg_prod (Mild.lg_of_mild (Mild.const 16)) (Mild.lg_npow 1)).mono fun n K _ => by rw [pow_one]
  have m1 : Mild fun n K => DynLIS.CubeOuter.lg n := (Mild.lg_npow 1).mono fun n K _ => by rw [pow_one]
  have t : Mild fun n _ => tableGood.1.unit (16 * n) 0 := Mild.unit_at _ m16 (Mild.const 0)
  have l : Mild fun n _ => Log.price.1.unit n 0 := Mild.unit_at _ m1 (Mild.const 0)
  exact (Mild.const 2).mul ((((((mb.add (Mild.const 3)).add ((Mild.const 2).mul t)).add (Mild.const 1)).mul (Mild.const (B + 1))).add (Mild.const 2)).add l)

/-! ### One layer -/

/-- **D6, one event at a layer.** -/
theorem hitOk (B : ℕ) : HitOk B := by
  obtain ⟨e₀, hC⟩ := hit_mild B
  refine ⟨e₀, fun e he => ⟨1, fun p st k κ₀ K K₁ K' A Z W I q now E L T D v h1 h2 hv hL due => ?_⟩⟩
  intro r
  obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hv hL ⊢
  have hW := E.truth.1
  have site := E.site
  have hD : q.D ≤ D := by omega
  have es : D + 1 ≤ W.es.length := h2.trans site.dates.2.2
  have small_ : 2 * Flank.hitC W.n (bits W.n) B ≤ small W e := by
    have := hC W.n 1 le_rfl
    rw [one_pow, mul_one] at this
    exact this.trans (Nat.pow_le_pow_right (by have := one_le_bits W.n; omega) he)
  have fb : q.fx.b = bits W.n := by rw [site.fix]
  have eX : (q.fx.sd.X : ℤ) = W.X ∧ (q.fx.sd.n : ℤ) = W.n := by rw [site.fix]; exact ⟨rfl, rfl⟩
  have clock : (home I q).loc W (D + 1) = (home I q).loc W D + 1 := by
    rw [Place.loc_add (W := W) (I := home I q) hD (Nat.le_succ D), hv]; rfl
  have mono := Place.loc_mono (W := W) (I := home I q) (show q.D ≤ D + 1 by omega) h2
  have short := E.short le_rfl
  -- both flanks at once
  have side : ∀ two : Bool, let F := L.side two; let w := if two then v else v.turn W.X W.n; let x := F.hitT (bits W.n) (D + 1) w
      x.val.Good Z W p k κ₀ B q.fx.N.F T (D + 1) ∧ x.val.Own W q.fx.N q.p T (small W e) ∧ ∀ X, F.Bill Z W p k κ₀ T D X → ∃ X', x.val.Bill Z W p k κ₀ T (D + 1) X' ∧ X + x.cost ≤ X' + Flank.hitC W.n (bits W.n) B := fun two => by
    intro F w
    obtain ⟨g, own⟩ := hL.legs two
    have place : F.J = if two then home I q else (home I q).turn W := by
      cases two
      · show L.one.J = _; rw [hL.linked.one.1, site.fix]; rfl
      · show L.two.J = _; rw [hL.linked.two.1, site.fix]; rfl
    have hw : F.J.own W D (D + 1) = [w] := by
      rw [place]
      cases two
      · show ((home I q).turn W).own W D (D + 1) = _; rw [own_turned, hv]; rfl
      · exact hv
    have loc : ∀ t, F.J.loc W t = (home I q).loc W t := fun t => by
      rw [place]
      cases two
      · exact loc_turn
      · rfl
    have birth : F.J.D₀ = q.D := by rw [place]; cases two <;> rfl
    have size : F.evs.size = F.J.loc W D := by
      obtain ⟨_, _, -, -, e⟩ := g.evs
      have e := congrArg List.length e
      rw [List.length_map, List.length_range', List.length_map] at e
      rw [e]
      have := congrArg List.length (Place.dated_own (W := W) (I := F.J) g.place.2.1 le_rfl)
      rw [List.length_map] at this; exact this
    have hb := two_bits W.n
    refine Flank.hit_spec g hW own ⟨(E.fan_le le_rfl).2.trans (by omega), by have := g.sizes.2; omega⟩ es hw (fun i => ?_) (fun r hr => ?_) (by rw [size, loc]; omega)
    · have : F.log.size = L.two.log.size := by cases two; exacts [hL.size, rfl]
      rw [this]; exact due i
    · have := (Pass.Nest.Ok.role g.tree r hr).1
      exact E.role_rank le_rfl own hr this.1 this.2.2 (by rw [loc]; exact mono)
  have one := side false
  have two := side true
  have r1 : r.val.one = (L.one.hitT (bits W.n) (D + 1) (v.turn W.X W.n)).val := by
    show (L.one.hitT q.fx.b (D + 1) (v.turn q.fx.sd.X q.fx.sd.n)).val = _; rw [fb, eX.1, eX.2]
  have r2 : r.val.two = (L.two.hitT (bits W.n) (D + 1) v).val := by show (L.two.hitT q.fx.b (D + 1) v).val = _; rw [fb]
  have rc : r.cost = (L.one.hitT (bits W.n) (D + 1) (v.turn W.X W.n)).cost + (L.two.hitT (bits W.n) (D + 1) v).cost := by
    show (L.one.hitT q.fx.b (D + 1) (v.turn q.fx.sd.X q.fx.sd.n)).cost + ((L.two.hitT q.fx.b (D + 1) v).cost + 0) = _; rw [fb, eX.1, eX.2]; rfl
  refine ⟨⟨hL.pick, hL.lay, hL.stay, ⟨hL.linked.two, hL.linked.one⟩, fun b => ?_, hL.size, fun b => ?_, (trees_hit hL.trees (D + 1) v).1⟩, ⟨rfl, rfl⟩, fun X hX => ?_⟩
  · cases b
    · show r.val.one.Good Z W p k κ₀ B q.fx.N.F T (D + 1) ∧ r.val.one.Own W q.fx.N q.p T (small W e)
      rw [r1]; exact ⟨one.1, one.2.1⟩
    · show r.val.two.Good Z W p k κ₀ B q.fx.N.F T (D + 1) ∧ r.val.two.Own W q.fx.N q.p T (small W e)
      rw [r2]; exact ⟨two.1, two.2.1⟩
  · have := hL.moved b
    cases b <;> exact this
  · obtain ⟨x, y, b1, b2, rfl⟩ := hX
    obtain ⟨x', c1, c2⟩ := one.2.2 x b1
    obtain ⟨y', d1, d2⟩ := two.2.2 y b2
    refine ⟨x' + y', ⟨x', y', by rw [r1]; exact c1, by rw [r2]; exact d1, rfl⟩, ?_⟩
    rw [rc]
    have c2' : x + (L.one.hitT (bits W.n) (D + 1) (v.turn W.X W.n)).cost ≤ x' + Flank.hitC W.n (bits W.n) B := c2
    have d2' : y + (L.two.hitT (bits W.n) (D + 1) v).cost ≤ y' + Flank.hitC W.n (bits W.n) B := d2
    omega

end RangeLIS.Curve.Ind.Tall
