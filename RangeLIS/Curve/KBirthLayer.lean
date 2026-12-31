import RangeLIS.Curve.KBirthLegs
import RangeLIS.Curve.THStand

/-!
# D4, the birth of a high cell: one layer

**Paper:** `lem:high-step`.

* `Fitting`: what a layer needs of the numbers.
* `layer_two`, `layer_one`: the two flanks of `layerT`.
* `layer_good`: **`Layer.Good` at the birth**.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point score)
open RangeLIS.PaperText.Below (bits turnPt turnV)
open RangeLIS.Curve.Little (Log Lay)

variable {A : Maker} {W : Truth} {B : ℕ} {I : Place} {q : Plot} {N : Num} {v : ℕ} {P : List Point} {Y : Spec A} {par : Par} {k : ℕ × ℕ} {κ₀ κ E : ℕ} {T : ℕ → ℕ}

/-- **The numbers of a layer at the birth.** -/
structure Fitting (W : Truth) (B : ℕ) (par : Par) (k : ℕ × ℕ) (κ₀ κ : ℕ) (N : Num) (p E : ℕ) : Prop where
  nums : 2 ≤ N.S ∧ 1 ≤ N.G ∧ 2 ≤ N.F ∧ N.F ≤ W.n
  same : N.S = par.S
  rank : ∀ X', (X' ≤ par.S ^ 2 ∨ 2 * N.G * X' ≤ p) → par.Within X' k
  read : 1 ≤ κ₀ ∧ readC W.n ≤ κ₀
  born : Leg.bornC W.n ≤ κ ∧ fixedGood.1.unit (12 * W.n) 0 ≤ κ
  levels : E + 2 ≤ B + 1 ∧ E + 2 ≤ 8 * W.n

/-- The size of a layer. -/
structure Thin (W : Truth) (N : Num) (E : ℕ) (P : List Point) : Prop where
  few : P.length ≤ N.S ∧ P.length ≤ W.n
  thin : P.length ≤ N.F ^ E

/-- The layer of the pivots `P`. -/
abbrev layerOf (A : Maker) (q : Plot) (P : List Point) : Steps (Layer A) := layerT q.fx q.dom q.p q.D q.pts P

section
variable (hS : Site W I N q v) (hW : W.Ok B) (hP : Picked W I q P) (hT : Thin W N E P) (hF : Fitting W B par k κ₀ κ N q.p E)
include hS hP hT hF

theorem start_two : Start W q.fx q.p E (placeTwo q.fx q.dom q.D) 0 ((P.length : ℤ) - 1) P q.pts (legsReadT q.fx.I.a q.fx.I.b q.dom.r₁ q.dom.c₂ q.pts P).val.C :=
  ⟨leg_two hS hP, by rw [hS.fix]; exact ⟨rfl, rfl⟩, by rw [hS.fix]; exact hF.nums, by rw [hS.fix]; exact hT.few, by rw [hS.fix]; exact hT.thin, hS.list.2.2⟩

theorem start_one : Start W q.fx q.p E (placeOne q.fx q.dom q.D) (-((P.length : ℤ) - 1)) 0 (backV W P) (backP W q.pts) (legsReadT q.fx.I.a q.fx.I.b q.dom.r₁ q.dom.c₂ q.pts P).val.A := by
  have e : (backV W P).length = P.length := by simp [backV]
  have e' : (backP W q.pts).length = q.pts.length := by simp [backP]
  exact ⟨leg_one hS hP, by rw [hS.fix]; exact ⟨rfl, rfl⟩, by rw [hS.fix]; exact hF.nums, by rw [hS.fix, e]; exact hT.few, by rw [hS.fix, e]; exact hT.thin, by rw [e']; exact hS.list.2.2⟩

end

/-- The first steps of a layer: the pivots. -/
theorem layer_lay : (layerOf A q P).val.lay = (layT q.fx.I.a q.fx.I.b q.dom q.pts P).val ∧ (layerOf A q P).val.lay.ps = P.toArray ∧ (layerOf A q P).val.lay.last = (P.length : ℤ) - 1 := by
  refine ⟨rfl, rfl, ?_⟩
  show ((P.toArray.size : ℕ) : ℤ) - 1 = _
  rw [List.size_toArray]

theorem layer_two (A : Maker) (q : Plot) (P : List Point) : (layerOf A q P).val.two = (flankT (A := A) q.fx q.p (placeTwo q.fx q.dom q.D) 0 ((P.length : ℤ) - 1) q.dom.c₁ q.dom.c₂ P (legsReadT q.fx.I.a q.fx.I.b q.dom.r₁ q.dom.c₂ q.pts P).val.C q.pts).val := by
  rw [← (layer_lay (A := A) (q := q) (P := P)).2.2]; rfl

theorem layer_one (A : Maker) (hS : Site W I N q v) (P : List Point) : (layerOf A q P).val.one = (flankT (A := A) q.fx q.p (placeOne q.fx q.dom q.D) (-((P.length : ℤ) - 1)) 0 (q.fx.sd.n - q.dom.r₂) (q.fx.sd.n - q.dom.r₁) (backV W P) (legsReadT q.fx.I.a q.fx.I.b q.dom.r₁ q.dom.c₂ q.pts P).val.A (backP W q.pts)).val := by
  have e1 : ((revT P []).val.map (turnV q.fx.sd.X q.fx.sd.n)) = backV W P := by rw [(revT_spec _ _).1, List.append_nil, hS.fix]; rfl
  have e2 : ((revT q.pts []).val.map (turnPt q.fx.sd.X q.fx.sd.n)) = backP W q.pts := by rw [(revT_spec _ _).1, List.append_nil]; unfold backP; rw [hS.fix]; rfl
  rw [← (layer_lay (A := A) (q := q) (P := P)).2.2, ← e1, ← e2]; rfl

theorem sized_of (hS : Site W I N q v) (hW : W.Ok B) : Sized I.a I.b q.dom W.n (12 * W.n) := by
  have h := home_ok hS
  have s : 0 ≤ I.a ∧ I.a ≤ I.b ∧ I.b ≤ W.X := h.slab
  have l : 0 ≤ q.dom.r₁ ∧ q.dom.r₁ ≤ q.dom.c₂ ∧ q.dom.c₂ ≤ W.n := h.labels
  have b := hS.box.1
  have p := hW.pos
  exact ⟨⟨s.2.1, by omega⟩, ⟨⟨b.1, b.2.2⟩, by omega, by omega⟩, by omega, by omega⟩

theorem pts_of (hS : Site W I N q v) (hW : W.Ok B) : Pts q.pts I.a I.b q.dom.r₁ q.dom.c₂ ∧ q.pts.length ≤ W.n := by
  have hs : ∀ c ∈ q.pts, c ∈ (home I q).pop W q.D := fun c hc => (hS.list.1 c).1 hc
  have nd := heights_differ (file_one hW (home I q) q.D) hS.list.2.1 fun c hc => (Finset.mem_filter.1 (hs c hc)).1
  have h := (home_ok hS).labels
  refine ⟨⟨hS.list.2.1, nd, fun c hc => mem_home (hs c hc)⟩, ?_⟩
  have := few_points nd (fun c hc => (mem_home (hs c hc)).2) h.2.1
  have l : 0 ≤ q.dom.r₁ ∧ q.dom.r₁ ≤ q.dom.c₂ ∧ q.dom.c₂ ≤ W.n := h
  omega

variable (hS : Site W I N q v) (hW : W.Ok B) (hP : Picked W I q P) (hT : Thin W N E P) (hF : Fitting W B par k κ₀ κ N q.p E) (hm : StrictMono T) (h0 : T 0 = q.D)
include hS hW hP hT hF hm h0

/-- **Both flanks of a layer at the birth.** -/
theorem sides_born : (layerOf A q P).val.two.Born Y W par k κ₀ B κ q.fx q.p (placeTwo q.fx q.dom q.D) 0 ((P.length : ℤ) - 1) q.dom.c₁ q.dom.c₂ P T ∧
    (layerOf A q P).val.one.Born Y W par k κ₀ B κ q.fx q.p (placeOne q.fx q.dom q.D) (-((P.length : ℤ) - 1)) 0 (q.fx.sd.n - q.dom.r₂) (q.fx.sd.n - q.dom.r₁) (backV W P) T := by
  have eN : q.fx.N = N := by rw [hS.fix]
  rw [layer_two, layer_one A hS]
  exact ⟨(start_two hS hP hT hF).flank_born hW (by rw [eN]; exact hF.same) (by rw [eN]; exact hF.rank) hF.read hF.born.1 hm h0 hF.levels,
    (start_one hS hP hT hF).flank_born hW (by rw [eN]; exact hF.same) (by rw [eN]; exact hF.rank) hF.read hF.born.1 hm h0 hF.levels⟩

/-- **One layer at its birth.** -/
theorem layer_good (hp : P ∈ picks q) : (layerOf A q P).val.Good Y W par k κ₀ B κ I q T q.D := by
  obtain ⟨b2, b1⟩ := sides_born (A := A) (Y := Y) hS hW hP hT hF hm h0
  obtain ⟨-, eps, el⟩ := layer_lay (A := A) (q := q) (P := P)
  obtain ⟨z1, z2⟩ := pts_of hS hW
  have eI : q.fx.I = I := by rw [hS.fix]
  have en : q.fx.sd.n = W.n := by rw [hS.fix]; rfl
  have eX : q.fx.sd.X = W.X := by rw [hS.fix]; rfl
  have dr : Drawn P I.a I.b q.dom W.n := ⟨hP.some, hT.few.2, hP.chain, fun c hc => by have := mem_home (hP.inside c hc); omega⟩
  have ly := layT_good fixedGood.2 (sized_of hS hW) z1 (z2.trans (by omega)) dr (slope q.fx)
  have elay : (layerOf A q P).val.lay = (layT I.a I.b q.dom q.pts P).val := by rw [← eI]; rfl
  have ep : ∀ x : ℤ, (layerOf A q P).val.lay.pt x = Leg.pt P 0 x := fun x => by show ((layerOf A q P).val.lay.ps).getD _ _ = P.toArray.getD _ _; rw [eps, sub_zero]
  have tr := (trees_birth (A := A) (fx := q.fx) (z := q.dom) hm q.p q.pts P).1
  rw [h0] at tr
  refine ⟨by rw [eps]; simpa using hp, by rw [elay]; exact ly.1.1, ?_, ⟨⟨b2.same.1, ⟨b2.same.2.1.1, by rw [el]; exact b2.same.2.1.2⟩, b2.same.2.2.1, fun x _ _ => ?_⟩, b1.same.1, ⟨by rw [el]; exact b1.same.2.1.1, b1.same.2.1.2⟩, b1.same.2.2.1, fun x x1 x2 => ?_⟩, fun two => ?_, by rw [b1.log.1, b2.log.1], fun two => ?_, tr⟩
  · rw [elay]; exact ⟨ly.2.1.1, ly.2.1.2.wider hF.born.2 le_rfl⟩
  · rw [b2.same.2.2.2, ep]
  · rw [b1.same.2.2.2, ep, eX, en]; exact back_pt x1 (by rw [← el]; exact x2)
  · have eN : q.fx.N = N := by rw [hS.fix]
    cases two
    · exact ⟨b1.good, b1.own⟩
    · exact ⟨b2.good, b2.own⟩
  · cases two
    · obtain ⟨s, ver, l1, l2⟩ := b1.log
      exact ⟨ver, l1, l2, fun i hi => absurd (hi.trans_eq s) (Nat.not_lt_zero i)⟩
    · obtain ⟨s, ver, l1, l2⟩ := b2.log
      exact ⟨ver, l1, l2, fun i hi => absurd (hi.trans_eq s) (Nat.not_lt_zero i)⟩

end RangeLIS.Curve.Ind.Tall
