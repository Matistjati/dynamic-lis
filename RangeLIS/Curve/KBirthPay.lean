import RangeLIS.Curve.KBirthLayer

/-!
# D4, the birth of a high cell: the cost of one layer

**Paper:** `lem:high-step`.

* `layer_reads`: the profiles of both legs at the birth, as the trees of T2 read them.
* `layer_bill`: **one layer costs what its groups cost, and `≲ r (1 + 8 A + (B+1) F) + points`** (34).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point score)
open RangeLIS.PaperText.Below (bits turnPt turnV)
open RangeLIS.Curve.Little (Log Lay)
open DynLIS.CubeOuter (Price lg)

variable {A : Maker} {W : Truth} {B : ℕ} {I : Place} {q : Plot} {N : Num} {v : ℕ} {P : List Point} {Y : Spec A} {par : Par} {k : ℕ × ℕ} {κ₀ κ E : ℕ} {T : ℕ → ℕ}

/-- The profile at the last cut. -/
theorem last_read {F : Flank A} {tms : ℕ → ℕ} {D : ℕ} (h : F.Good Y W par k κ₀ B N.F tms D) {i x : ℤ} (h1 : F.n₀ ≤ i) (h2 : i ≤ F.n₁) (hx : (F.at_ i).2 ≤ x ∧ x ≤ F.J.e) :
    (F.scoreT F.J.D₀ F.J.b i x).val = F.kept W F.J.D₀ F.J.b i x ∧ (F.scoreT F.J.D₀ F.J.b i x).cost ≤ κ₀ := by
  have := h.score 0 (Nat.zero_le _) i h1 h2 F.J.b (linked_last (h.tree.linked i h1 h2)) x hx.1 hx.2
  rwa [h.dates.1] at this

/-- The factor of the birth of a layer. -/
def layerC (n b B κ : ℕ) : ℕ := 2 * flankC n b (B + 1) + layPrice fixedGood.1 (12 * n) + legsReadGood.1.unit (12 * n) 0 + 4 * (edgeTreeGood.1.unit n (κ + 1) + 9) + Log.price.1.unit n 0 + 6

theorem flankC_mono {n b m m' : ℕ} (h : m ≤ m') : flankC n b m ≤ flankC n b m' := by
  unfold flankC
  have := Nat.mul_le_mul_right (b + 4) h
  omega

variable (hS : Site W I N q v) (hW : W.Ok B) (hP : Picked W I q P) (hT : Thin W N E P) (hF : Fitting W B par k κ₀ κ N q.p E) (hm : StrictMono T) (h0 : T 0 = q.D)
include hS hW hP hT hF hm h0

/-- **The profiles at the birth**, extended with the slope (R5). -/
theorem layer_reads (Y : Spec A) : (layerOf A q P).val.LegsRead q.fx q.dom q.D q.pts (κ₀ + 1) := by
  obtain ⟨b2, b1⟩ := sides_born (A := A) (Y := Y) hS hW hP hT hF hm h0
  obtain ⟨-, eps, el⟩ := layer_lay (A := A) (q := q) (P := P)
  have eI : q.fx.I = I := by rw [hS.fix]
  have en : q.fx.sd.n = W.n := by rw [hS.fix]; rfl
  have bx := hS.box.1
  have ep : ∀ x : ℤ, (layerOf A q P).val.lay.pt x = Leg.pt P 0 x := fun x => by show ((layerOf A q P).val.lay.ps).getD _ _ = P.toArray.getD _ _; rw [eps, sub_zero]
  generalize (layerOf A q P).val = L at b1 b2 el ep ⊢
  have ins : ∀ r : ℤ, 0 ≤ r → r ≤ L.lay.last → (I.a ≤ (L.lay.pt r).1 ∧ (L.lay.pt r).1 ≤ I.b) ∧ q.dom.r₁ ≤ (L.lay.pt r).2 ∧ (L.lay.pt r).2 ≤ q.dom.c₂ := fun r r1 r2 => by
    have := (leg_two hS hP).at_mem r1 (by rw [← el]; exact r2)
    rw [ep, ← eI]; exact this
  constructor
  · intro x r f
    obtain ⟨⟨x1, x2⟩, r1, r2⟩ := feas_full.1 f
    have i := ins r r1 r2
    have e : L.readA q.fx q.D x r = (do let y ← L.lay.htT r; if x ≤ y then L.one.scoreT q.D L.one.J.b (-r) (q.fx.sd.n - x) else return -(slope q.fx) * (x - y)) := rfl
    have e' : legA L.lay q.pts q.fx.I.a (slope q.fx) x r = if x ≤ (L.lay.pt r).2 then score q.pts (q.fx.I.a, x) (L.lay.pt r) else -(slope q.fx) * (x - (L.lay.pt r).2) := rfl
    have hv : (L.lay.htT r).val = (L.lay.pt r).2 := rfl
    have hc : (L.lay.htT r).cost = 1 := rfl
    rw [e, e']
    simp only [val_bind, cost_bind, hv, hc]
    by_cases c : x ≤ (L.lay.pt r).2
    · rw [ite_eq_left c, ite_eq_left c]
      have at' : L.one.at_ (-r) = turnV W.X W.n (L.lay.pt r) := by rw [b1.same.2.2.2, ep]; exact back_pt r1 (by rw [← el]; exact r2)
      have D0 : L.one.J.D₀ = q.D := by rw [b1.same.1]; rfl
      have je : L.one.J.e = W.n - q.dom.r₁ := by rw [b1.same.1, hS.fix]; rfl
      obtain ⟨s1, s2⟩ := last_read (N := q.fx.N) b1.good (i := -r) (x := W.n - x) (by rw [b1.same.2.1.1]; omega) (by rw [b1.same.2.1.2]; omega) (by rw [at', je]; exact ⟨by show (W.n : ℤ) - (L.lay.pt r).2 ≤ _; omega, by omega⟩)
      rw [read_one hS hW b1.same.1 at' ⟨i.1.2, i.2.2⟩ x1] at s1
      rw [D0] at s1 s2
      rw [en, eI]
      exact ⟨s1, by omega⟩
    · rw [ite_eq_right c, ite_eq_right c]
      exact ⟨rfl, by rw [cost_pure]; omega⟩
  · intro r j f
    obtain ⟨⟨r1, r2⟩, j1, j2⟩ := feas_full.1 f
    have i := ins r r1 r2
    have e : L.readC q.fx q.D r j = (do let y ← L.lay.htT r; if y ≤ j then L.two.scoreT q.D L.two.J.b r j else return -(slope q.fx) * (y - j)) := rfl
    have e' : legC L.lay q.pts q.fx.I.b (slope q.fx) r j = if (L.lay.pt r).2 ≤ j then score q.pts (L.lay.pt r) (q.fx.I.b, j) else -(slope q.fx) * ((L.lay.pt r).2 - j) := rfl
    have hv : (L.lay.htT r).val = (L.lay.pt r).2 := rfl
    have hc : (L.lay.htT r).cost = 1 := rfl
    rw [e, e']
    simp only [val_bind, cost_bind, hv, hc]
    by_cases c : (L.lay.pt r).2 ≤ j
    · rw [ite_eq_left c, ite_eq_left c]
      have at' : L.two.at_ r = L.lay.pt r := by rw [b2.same.2.2.2, ep]
      have D0 : L.two.J.D₀ = q.D := by rw [b2.same.1]; rfl
      have je : L.two.J.e = q.dom.c₂ := by rw [b2.same.1]; rfl
      obtain ⟨s1, s2⟩ := last_read (N := q.fx.N) b2.good (i := r) (x := j) (by rw [b2.same.2.1.1]; exact r1) (by rw [b2.same.2.1.2, ← el]; exact r2) (by rw [at', je]; exact ⟨c, j2⟩)
      rw [read_two hS hW b2.same.1 at' ⟨i.1.1, i.2.1⟩ j2] at s1
      rw [D0] at s1 s2
      rw [eI]
      exact ⟨s1, by omega⟩
    · rw [ite_eq_right c, ite_eq_right c]
      exact ⟨rfl, by rw [cost_pure]; omega⟩

omit hS hW hP hT hF hm h0 in
/-- The steps of `layerT`. -/
theorem layerT_steps (A : Maker) (hS : Site W I N q v) (P : List Point) : (layerOf A q P).cost = (layT q.fx.I.a q.fx.I.b q.dom q.pts P).cost + ((legsReadT q.fx.I.a q.fx.I.b q.dom.r₁ q.dom.c₂ q.pts P).cost +
    ((flankT (A := A) q.fx q.p (placeTwo q.fx q.dom q.D) 0 ((P.length : ℤ) - 1) q.dom.c₁ q.dom.c₂ P (legsReadT q.fx.I.a q.fx.I.b q.dom.r₁ q.dom.c₂ q.pts P).val.C q.pts).cost + ((P.length + 1) + ((P.length + 1) + ((q.pts.length + 1) + ((q.pts.length + 1) +
    ((flankT (A := A) q.fx q.p (placeOne q.fx q.dom q.D) (-((P.length : ℤ) - 1)) 0 (q.fx.sd.n - q.dom.r₂) (q.fx.sd.n - q.dom.r₁) (backV W P) (legsReadT q.fx.I.a q.fx.I.b q.dom.r₁ q.dom.c₂ q.pts P).val.A (backP W q.pts)).cost +
    ((treesT q.dom (layerOf A q P).val.lay ((layerOf A q P).val.readA q.fx q.D) ((layerOf A q P).val.readC q.fx q.D)).cost + ((Log.start q.fx.sd.n q.D (treesT q.dom (layerOf A q P).val.lay ((layerOf A q P).val.readA q.fx q.D) ((layerOf A q P).val.readC q.fx q.D)).val).cost + 0))))))))) := by
  have r1 := revT_spec P []
  have r2 := revT_spec q.pts []
  have e1 : ((revT P []).val.map (turnV q.fx.sd.X q.fx.sd.n)) = backV W P := by rw [r1.1, List.append_nil, hS.fix]; rfl
  have e2 : ((revT q.pts []).val.map (turnPt q.fx.sd.X q.fx.sd.n)) = backP W q.pts := by rw [r2.1, List.append_nil]; unfold backP; rw [hS.fix]; rfl
  have l1 : (revT P []).val.length = P.length := by rw [r1.1, List.append_nil, List.length_reverse]
  have l2 : (revT q.pts []).val.length = q.pts.length := by rw [r2.1, List.append_nil, List.length_reverse]
  rw [← (layer_lay (A := A) (q := q) (P := P)).2.2, ← e1, ← e2]
  nth_rewrite 1 [← r1.2]
  nth_rewrite 1 [← r2.2]
  rw [← l1, ← l2]
  rfl

/-- **(34) for one layer**: what its groups cost, and the programs. -/
theorem layer_bill (Y : Spec A) : ∃ X, (layerOf A q P).val.Bill Y W par k κ₀ T q.D X ∧
    (layerOf A q P).cost ≤ X + layerC W.n (bits W.n) B (readC W.n + 1) * (P.length * (1 + 8 * N.G + (B + 1) * N.F) + q.pts.length + 1) := by
  have eN : q.fx.N = N := by rw [hS.fix]
  have eb : q.fx.b = bits W.n := by rw [hS.fix]
  have eI : q.fx.I = I := by rw [hS.fix]
  have en : q.fx.sd.n = W.n := by rw [hS.fix]; rfl
  -- the reads at the birth cost a power of the logarithm, whatever `κ₀` is
  have hF' : Fitting W B par k (readC W.n + 1) κ N q.p E := ⟨hF.nums, hF.same, hF.rank, ⟨by omega, by omega⟩, hF.born, hF.levels⟩
  have H₂ := start_two hS hP hT hF
  have H₁ := start_one hS hP hT hF
  obtain ⟨y, y1, y2⟩ := H₂.flank_bill (A := A) (c₀ := q.dom.c₁) (c₁ := q.dom.c₂) (Y := Y) hW (by rw [eN]; exact hF.same) (by rw [eN]; exact hF.rank) hF.read hm h0 hF.levels.2
  obtain ⟨x, x1, x2⟩ := H₁.flank_bill (A := A) (c₀ := q.fx.sd.n - q.dom.r₂) (c₁ := q.fx.sd.n - q.dom.r₁) (Y := Y) hW (by rw [eN]; exact hF.same) (by rw [eN]; exact hF.rank) hF.read hm h0 hF.levels.2
  refine ⟨x + y, ⟨x, y, by rw [layer_one A hS]; exact x1, by rw [layer_two]; exact y1, rfl⟩, ?_⟩
  have l1 : (backV W P).length = P.length := by simp [backV]
  have l2 : (backP W q.pts).length = q.pts.length := by simp [backP]
  rw [l1, l2] at x2
  -- both flanks with the same bound
  have one : ∀ (g t : ℕ), g ≤ 8 * N.G → t ≤ E → flankC W.n q.fx.b (t + 1 + 1) * (P.length * (1 + g + (t + 1 + 1) * q.fx.N.F) + q.pts.length + 1) ≤
      flankC W.n (bits W.n) (B + 1) * (P.length * (1 + 8 * N.G + (B + 1) * N.F) + q.pts.length + 1) := fun g t h1 h2 => by
    have ht : t + 1 + 1 ≤ B + 1 := by have := hF.levels.1; omega
    rw [eb, eN]
    have := Nat.mul_le_mul_right N.F ht
    exact Nat.mul_le_mul (flankC_mono ht) (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _) _)
  have w2 := (H₂.wide hW).1
  have w1 := (H₁.wide hW).1
  rw [eN] at w1 w2
  have a2 := y2.trans (Nat.add_le_add_left (one _ _ w2 (H₂.tall hW).2.1) _)
  have a1 := x2.trans (Nat.add_le_add_left (one _ _ w1 (H₁.tall hW).2.1) _)
  obtain ⟨z1, z2⟩ := pts_of hS hW
  have sz := sized_of hS hW
  have dr : Drawn P I.a I.b q.dom W.n := ⟨hP.some, hT.few.2, hP.chain, fun c hc => by have := mem_home (hP.inside c hc); omega⟩
  have b1 := (layT_good fixedGood.2 sz z1 (z2.trans (by omega)) dr (slope q.fx)).2.2
  have b2 := (legsReadGood.2 (12 * W.n) q.pts P I.a I.b q.dom.r₁ q.dom.c₂ z1 ⟨fun c hc => by have := dr.inside c hc; omega, hP.chain⟩ sz.slab.1 (by have := sz.span; have := sz.box; omega) sz.slab.2 (by have := sz.span; have := sz.le; omega)).1
  have g := layer_good (A := A) (Y := Y) hS hW hP hT hF hm h0
  have b3 : (treesT q.dom (layerOf A q P).val.lay ((layerOf A q P).val.readA q.fx q.D) ((layerOf A q P).val.readC q.fx q.D)).cost ≤ 4 * ((edgeTreeGood.1.unit W.n (readC W.n + 1 + 1) + 9) * (P.length + 1)) := by
    have lg' : LayGood (layerOf A q P).val.lay I.a I.b q.dom W.n := by
      have e : (layerOf A q P).val.lay = (layT I.a I.b q.dom q.pts P).val := by rw [← eI]; rfl
      rw [e]; exact (layT_good fixedGood.2 sz z1 (z2.trans (by omega)) dr (slope q.fx)).1.1
    have t := trees_price (L := (layerOf A q P).val) (fx := q.fx) (z := q.dom) (N := 12 * W.n) edgeTreeGood.2 (by rw [eI, en]; exact lg') (by rw [eI, en]; exact sz) (by rw [eI]; exact z1) (layer_reads hS hW hP hT hF' hm h0 Y)
    rw [en, (layer_lay (A := A) (q := q) (P := P)).2.1, List.size_toArray] at t
    exact t
  have b4 := (Log.start_is (n := W.n) hm (treesT q.dom (layerOf A q P).val.lay ((layerOf A q P).val.readA q.fx q.D) ((layerOf A q P).val.readC q.fx q.D)).val).2.2
  rw [h0] at b4
  rw [layerT_steps A hS P, eI, en]
  rw [eI] at a1 a2
  rw [en] at a1
  have r1 := hP.some
  have rU : P.length ≤ P.length * (1 + 8 * N.G + (B + 1) * N.F) := Nat.le_mul_of_pos_right _ (by omega)
  generalize P.length * (1 + 8 * N.G + (B + 1) * N.F) = R at rU a1 a2 ⊢
  unfold layerC
  generalize flankC W.n (bits W.n) (B + 1) = c₁ at a1 a2 ⊢
  generalize layPrice fixedGood.1 (12 * W.n) = c₂ at b1 ⊢
  generalize legsReadGood.1.unit (12 * W.n) 0 = c₃ at b2 ⊢
  generalize edgeTreeGood.1.unit W.n (readC W.n + 1 + 1) + 9 = c₄ at b3 ⊢
  generalize Log.price.1.unit W.n 0 = c₅ at b4 ⊢
  obtain ⟨U, hU⟩ : ∃ U, U = R + q.pts.length + 1 := ⟨_, rfl⟩
  rw [← hU] at a1 a2 ⊢
  have u1 := Nat.mul_le_mul_left c₂ (show q.pts.length + P.length + 1 ≤ U by omega)
  have u2 := Nat.mul_le_mul_left c₃ (show q.pts.length + P.length + 1 ≤ U by omega)
  have u3 := Nat.mul_le_mul_left c₄ (show P.length + 1 ≤ U by omega)
  have u4 : c₅ ≤ c₅ * U := Nat.le_mul_of_pos_right _ (by omega)
  have e : (2 * c₁ + c₂ + c₃ + 4 * c₄ + c₅ + 6) * U = 2 * (c₁ * U) + c₂ * U + c₃ * U + 4 * (c₄ * U) + c₅ * U + 6 * U := by ring
  rw [e]
  linarith

end RangeLIS.Curve.Ind.Tall
