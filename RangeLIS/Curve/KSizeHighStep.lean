import RangeLIS.Curve.KSizeHighTold

/-!
# The size of the stored numbers, high cells 11: what the groups of one layer are told

**Paper:** `sec:formal`, "The size of the numbers".

`LayTold` through the birth, a date without event, an event, an adoption: from the lemmas for one leg (`KSizeHighTold`). `moving_ok`: the hypotheses of an adoption, with the constants of `adoptOk`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size.High

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (bits Ev)
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Tall

variable {A : Maker} {L : Tall.Layer A} {Z : Spec A} {W : Truth} {p : Par} {st : Stage} {k : ℕ × ℕ} {κ₀ B b κ K K₁ K' D v : ℕ} {I : Ind.Place} {q : Plot} {T T' : ℕ → ℕ}

/-- Both legs. -/
def LayTold (Z : Spec A) (W : Truth) (p : Par) (k : ℕ × ℕ) (κ₀ : ℕ) (L : Tall.Layer A) (T : ℕ → ℕ) (D : ℕ) : Prop := ∀ two, FlankTold Z W p k κ₀ (2 * W.n) (L.side two) T D

theorem LayTold.redate (h : LayTold Z W p k κ₀ L T D) (s : L.one.log.size = L.two.log.size) (e : ∀ i ≤ L.two.log.size, T' i = T i) : LayTold Z W p k κ₀ L T' D := fun two =>
  (h two).redate (by cases two; exacts [by show ∀ i ≤ L.one.log.size, _; rw [s]; exact e, e])

theorem lay_told_rest {N : Ind.Num} (hs : Site W I N q v) (h1 : D + 1 ≤ W.es.length) (hv : (home I q).own W D (D + 1) = []) (g : L.Good Z W p k κ₀ B κ I q T D) (h : LayTold Z W p k κ₀ L T D) : LayTold Z W p k κ₀ L T (D + 1) :=
  fun two => told_rest (h two) (g.legs two).1 h1 (g.none_ hs hv two)

/-- **The birth of a layer.** -/
theorem lay_told_start {N : Ind.Num} {E : ℕ} {P : List Point} (hS : Site W I N q v) (hW : W.Ok B) (hP : Picked W I q P) (hT : Thin W N E P) (hF : Fitting W B p k κ₀ κ N q.p E) (hm : StrictMono T) (h0 : T 0 = q.D) :
    LayTold Z W p k κ₀ (layerOf A q P).val T q.D := by
  have eN : q.fx.N = N := by rw [hS.fix]
  intro two
  cases two
  · show FlankTold _ _ _ _ _ _ (layerOf A q P).val.one _ _
    rw [layer_one A hS]
    exact told_start (start_one hS hP hT hF) hW (by rw [eN]; exact hF.same) (by rw [eN]; exact hF.rank) hF.read hm h0 hF.levels.2 (by positivity)
  · show FlankTold _ _ _ _ _ _ (layerOf A q P).val.two _ _
    rw [layer_two]
    exact told_start (start_two hS hP hT hF) hW (by rw [eN]; exact hF.same) (by rw [eN]; exact hF.rank) hF.read hm h0 hF.levels.2 (by positivity)

/-- **An event at a layer.** -/
theorem lay_told_hit (E : Env B b p st k κ₀ K K₁ K' A Z W I q v) (hb : 1 ≤ b) (hD : q.D ≤ D) (h2 : D + 1 ≤ v) {e : Ev} (he : (home I q).own W D (D + 1) = [e]) (g : L.Good Z W p k κ₀ B κ I q T D) (h : LayTold Z W p k κ₀ L T D) :
    LayTold Z W p k κ₀ (L.hitT q.fx (D + 1) e).val T (D + 1) := by
  have hW := E.truth.1
  have site := E.site
  have es : D + 1 ≤ W.es.length := h2.trans site.dates.2.2
  have fb : q.fx.b = bits W.n := by rw [site.fix]
  have mono := Place.loc_mono (W := W) (I := home I q) (show q.D ≤ D + 1 by omega) h2
  have big := Tall.two_bits W.n
  have one : ∀ two : Bool, let w := if two then e else e.turn W.X W.n; FlankTold Z W p k κ₀ (2 * W.n) ((L.side two).hitT (bits W.n) (D + 1) w).val T (D + 1) := fun two => by
    intro w
    obtain ⟨g1, own⟩ := g.legs two
    have place : (L.side two).J = if two then home I q else (home I q).turn W := by
      cases two
      · show L.one.J = _; rw [g.linked.one.1, site.fix]; rfl
      · show L.two.J = _; rw [g.linked.two.1, site.fix]; rfl
    have hw : (L.side two).J.own W D (D + 1) = [w] := by
      rw [place]
      cases two
      · show ((home I q).turn W).own W D (D + 1) = _; rw [own_turned, he]; rfl
      · exact he
    refine told_hit (h two) g1 ⟨(E.fan_le hb).2.trans (by omega), by have := g1.sizes.2; omega⟩ es hw fun r hr => ?_
    have := (Pass.Nest.Ok.role g1.tree r hr).1
    exact E.role_rank hb own hr this.1 this.2.2 (by rw [(g.sides site two).2.2.1]; exact mono)
  have eX : q.fx.sd.X = W.X ∧ q.fx.sd.n = W.n := by rw [site.fix]; exact ⟨rfl, rfl⟩
  intro two
  cases two
  · show FlankTold _ _ _ _ _ _ (L.one.hitT q.fx.b (D + 1) (e.turn q.fx.sd.X q.fx.sd.n)).val _ _
    rw [fb, eX.1, eX.2]; exact one false
  · show FlankTold _ _ _ _ _ _ (L.two.hitT q.fx.b (D + 1) e).val _ _
    rw [fb]; exact one true

/-- **The hypotheses of an adoption.** -/
theorem moving_ok (B e : ℕ) : ∃ b₀, ∀ b ≥ b₀, ∀ (p : Par) (st : Stage) (k : ℕ × ℕ) (κ₀ K K₁ K' : ℕ) (A : Maker) (Z : Spec A) (W : Truth) (I : Ind.Place) (q : Plot) (v : ℕ), Env B b p st k κ₀ K K₁ K' A Z W I q v →
    ∀ (L : Tall.Layer A) (T T' : ℕ → ℕ) (D : ℕ), D ≤ v → L.Good Z W p k κ₀ B (small W e) I q T D → (StrictMono T' ∧ (∀ m ≤ L.two.log.size, T' m = T m) ∧ T' (L.two.log.size + 1) = D ∧ T L.two.log.size < D ∧ L.two.log.size + 1 ≤ W.n) →
      ((home I q).own W (T L.two.log.size) D).length = q.per → ∀ two, ∃ κ P Φ nn N N', Moving Z W p k κ₀ B q.fx.N.F D K κ P Φ nn q.fx.b (L.side two) T T' N N' := by
  obtain ⟨b₂, hb₂⟩ := scoreC_mild B e
  refine ⟨b₂ + 2, fun b hb p st k κ₀ K K₁ K' A Z W I q v E L T T' D hD g hT hH two => ?_⟩
  have hB : 1 ≤ bits p.n := one_le_bits p.n
  have big := E.big
  obtain ⟨hW, hn⟩ := E.truth
  have num := big.place.num
  have c4 : 4 ≤ (2 * bits p.n) ^ b := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ (2 * bits p.n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have ad := num.adopt
  rw [E.high] at ad
  have ad : p.F ^ 3 * p.J k.2 ≤ st.N.G := (Nat.le_mul_of_pos_left _ (by omega)).trans ad
  have hG : 1 ≤ st.N.G ∧ 4 * st.N.G ≤ st.N.S := ⟨num.one.2.1, (Nat.mul_le_mul_right _ c4).trans num.wide.1⟩
  have sc : scoreC B W.n (small W e) + 1 ≤ κ₀ := by
    have x := hb₂ W.n 1 le_rfl
    beta_reduce at x
    rw [one_pow, mul_one] at x
    refine x.trans (le_trans ?_ big.read.1)
    rw [hn]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨_, _, _, _, _, _, g.moving E.site ⟨hW, hn⟩ E.kids num.same big.par.one.1 ⟨big.par.one.2.1, (E.fan_le (by omega)).2⟩ hG ad ⟨by omega, by omega⟩ hD hT hH two⟩

/-- **An adoption of a layer.** -/
theorem lay_told_adopt (hW : W.Ok B) (hS : Site W I st.N q v) (g : L.Good Z W p k κ₀ B κ I q T D) (h : LayTold Z W p k κ₀ L T D)
    (M : ∀ two, ∃ κ P Φ nn N N', Moving Z W p k κ₀ B q.fx.N.F D K κ P Φ nn q.fx.b (L.side two) T T' N N') : LayTold Z W p k κ₀ (L.adoptT q.fx q.dom D).val T' D := by
  have fb : q.fx.b = bits W.n := by rw [hS.fix]
  have few := g.lay.few
  have some := g.lay.some
  have last : L.lay.last = (L.lay.ps.size : ℤ) - 1 := rfl
  obtain ⟨⟨-, ⟨a1, a2⟩, -⟩, ⟨-, ⟨b1, b2⟩, -⟩⟩ := g.linked
  intro two
  obtain ⟨_, _, _, _, _, _, X⟩ := M two
  cases two
  · exact told_adopt (F := L.one) X fb (h false) ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩ _ _
  · exact told_adopt (F := L.two) X fb (h true) ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩ _ _

end RangeLIS.Curve.Size.High
