import RangeLIS.Curve.KAdoptPart
import RangeLIS.Curve.KGrabOk
import RangeLIS.Curve.PCellHitOk

/-!
# `AdoptOk`: the constants of (30)

**Paper:** `lem:high-step`.

**`adoptOk`**: `AdoptOk` from (23) at the birth (`PicksOk`).  "`r (1 + G + F) ≲ S`" is `Layer.Good.lines_le`, "`max P'_G ≲ y`", (29), is `Layer.Good.moving`; the product is `S y = p / S`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open RangeLIS.BelowHalf.Store (tableGood vecGood)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Little (Log)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (lg_le_of_lt)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B D K K₀ κ v : ℕ} {T T' : ℕ → ℕ} {N : Num} {I : Place} {q : Plot} {L : Layer A}

/-- (29): the price of a group in a passage is at most `fareC · y`. -/
noncomputable def fareC (n K κ₀ : ℕ) : ℕ := 3 * ((K + tableGood.1.unit (16 * n) 0 + κ₀ + 1) * (K + 1)) + 2 * K ^ 4

/-- (28): the lines and the groups of one leg. -/
theorem Layer.Good.lines_le (g : L.Good Z W p k κ₀ B κ I q T D) (hS : Site W I N q v) (hN : N.F = p.F) (h1 : 1 ≤ N.S) (hG : 1 ≤ N.G ∧ 4 * N.G ≤ N.S) (hV : N.G + p.F ≤ 2 * N.V ∧ 1 ≤ N.V) (hr : L.lay.ps.size * N.V ≤ K₀ * N.S) (two : Bool) :
    (Moving.names (L.side two)).length * ((L.side two).net.width + (L.side two).m * q.fx.N.F + 1) + (L.side two).net.roles.length + 1 ≤ ((2 * B + 19) * K₀ + 4) * N.S := by
  obtain ⟨-, -, -, size, -⟩ := g.sides hS two
  obtain ⟨g', o⟩ := g.legs two
  have o' : (L.side two).Own W N q.p T κ := by have := o; rwa [hS.fix] at this
  have fan : q.fx.N.F = p.F := by rw [hS.fix]; exact hN
  have way := way_le (r := L.lay.ps.size) (ℓ := (L.side two).net.width + (L.side two).m * q.fx.N.F) (w := (L.side two).net.width) (m := (L.side two).m) (B := B) (F := p.F) (G := N.G) (by rw [fan]) o'.wide.1 g'.sizes.1.2 hV.1 hV.2 hr
  have w := o'.wide
  have rl : (L.side two).net.roles.length ≤ 2 * L.lay.ps.size + (L.side two).net.width + 1 := by omega
  have rv : L.lay.ps.size ≤ K₀ * N.S := (Nat.le_mul_of_pos_right _ hV.2).trans hr
  rw [Moving.names_length, size]
  have e : ((2 * B + 19) * K₀ + 4) * N.S = (2 * B + 17) * K₀ * N.S + 2 * (K₀ * N.S) + 4 * N.S := by ring
  rw [e]
  omega

set_option maxHeartbeats 1000000 in
/-- **The hypotheses of an adoption for one leg.** -/
theorem Layer.Good.moving (g : L.Good Z W p k κ₀ B κ I q T D) (hS : Site W I N q v) (hW : W.Ok B ∧ W.n = p.n) (H : Holds B p (p.num k.2) k κ₀ K A Z)
    (hN : N.S = p.S ∧ N.F = p.F) (h1 : 1 ≤ p.S) (hF : 1 ≤ p.F ∧ q.fx.N.F ≤ W.n) (hG : 1 ≤ N.G ∧ 4 * N.G ≤ N.S) (hJ : p.F ^ 3 * p.J k.2 ≤ N.G) (hκ : scoreC B W.n κ ≤ κ₀ ∧ 1 ≤ κ₀)
    (hD : D ≤ v) (hT : StrictMono T' ∧ (∀ m ≤ L.two.log.size, T' m = T m) ∧ T' (L.two.log.size + 1) = D ∧ T L.two.log.size < D ∧ L.two.log.size + 1 ≤ W.n) (hH : ((home I q).own W (T L.two.log.size) D).length = q.per) (two : Bool) :
    Moving Z W p k κ₀ B q.fx.N.F D K κ q.p (fareC W.n K κ₀ * q.p / N.S ^ 2) (2 ^ bits W.n) q.fx.b (L.side two) T T' (p.num k.2) q.fx.N := by
  obtain ⟨d0, own, loc, size, ex⟩ := g.sides hS two
  obtain ⟨g', o⟩ := g.legs two
  obtain ⟨t1, t2, t3, t4, t5⟩ := hT
  have sz : (L.side two).log.size = L.two.log.size := by cases two; exacts [g.size, rfl]
  have big := two_bits W.n
  have lab := g'.place.1.labels
  have l := hS.large.1
  have hP : 1 ≤ q.p := by omega
  have hb : (L.side two).J.e - (L.side two).J.d < 2 ^ bits W.n ∧ bits W.n ≤ lg (2 ^ bits W.n) + 1 := by
    refine ⟨?_, ?_⟩
    · have : ((8 * W.n + 8 : ℕ) : ℤ) < ((2 ^ bits W.n : ℕ) : ℤ) := by exact_mod_cast big
      push_cast at this; omega
    · have : bits W.n ≤ Nat.log 2 (2 ^ bits W.n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
      exact (this.trans (Nat.le_succ _)).trans (Nat.le_succ _)
  refine ⟨g', o, hW, H, by rw [hS.fix]; exact hb, hF.2, hκ, t1, by rw [sz]; exact t2, by rw [sz]; exact ⟨t3, t4, t5⟩, ex, fun scr hT r hr => Nat.mul_le_mul_left _ ?_⟩
  rw [sz]
  have o' : (L.side two).Own W N q.p T κ := by have := o; rwa [hS.fix] at this
  have sm : (L.side two).J.D₀ ≤ T L.two.log.size := by
    rw [← g'.dates.1]; obtain ⟨_, l⟩ := g'.log; exact l.mono.monotone (Nat.zero_le _)
  have hq : (L.side two).J.loc W D * N.S ≤ q.p := by
    rw [loc]
    refine (Nat.mul_le_mul_right _ (Place.loc_mono ?_ hD)).trans hS.quota
    rw [d0] at sm
    exact sm.trans t4.le
  have ld : ∀ s, (L.side two).J.D₀ ≤ s → s ≤ D → (L.side two).load Z W scr s r * N.S ^ 2 ≤ K ^ 3 * q.p := fun s a b =>
    (L.side two).load_role g' hW.1 o' hT hN.1 h1 hF.1 hG hJ hP hq a b hr
  have a1 := ld _ sm t4.le
  have a2 := ld _ (sm.trans t4.le) le_rfl
  have hh : (((L.side two).J.own W (T L.two.log.size) D).length + 1) * N.S ^ 2 ≤ 3 * q.p := by rw [own, hH]; exact per_le hS
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))]
  unfold Flank.fare fareC
  calc _ = (K + tableGood.1.unit (16 * W.n) 0 + κ₀ + 1) * (K + 1) * ((((L.side two).J.own W (T L.two.log.size) D).length + 1) * N.S ^ 2) + K * ((L.side two).load Z W scr (T L.two.log.size) r * N.S ^ 2 + (L.side two).load Z W scr D r * N.S ^ 2) := by ring
    _ ≤ (K + tableGood.1.unit (16 * W.n) 0 + κ₀ + 1) * (K + 1) * (3 * q.p) + K * (K ^ 3 * q.p + K ^ 3 * q.p) := by gcongr
    _ = _ := by ring

/-- The constant of `AdoptOk`. -/
noncomputable def dueC (B n K₀ K κ₀ : ℕ) : ℕ := layC B n (2 ^ bits n) K κ₀ * (((2 * B + 19) * K₀ + 4) * (3 + fareC n K κ₀))

theorem dueC_mono (B n K₀ : ℕ) {K K₁ κ₀ : ℕ} (h : K ≤ K₁) (h' : κ₀ ≤ K₁) : dueC B n K₀ K κ₀ ≤ dueC B n K₀ K₁ K₁ := by
  unfold dueC layC fareC adoptC; gcongr
  unfold Price.unit; gcongr

theorem lg_two_bits : Mild fun n _ => lg (2 ^ bits n) := by
  have : Mild fun n _ => 2 * bits n + 2 := ⟨2, fun n K hK => by
    have h1 := one_le_bits n
    have h2 : 1 ≤ K ^ 2 := Nat.pow_pos hK
    calc 2 * bits n + 2 ≤ (2 * bits n) ^ 2 := by nlinarith
      _ ≤ _ := Nat.le_mul_of_pos_right _ h2⟩
  exact this.mono fun n _ _ => lg_le_of_lt (by
    have := Nat.one_le_two_pow (n := bits n)
    calc 2 ^ bits n + 2 < 2 ^ bits n * 2 ^ 2 := by omega
      _ = 2 ^ (bits n + 2) := by rw [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega))

theorem lg_sixteen : Mild fun n _ => lg (16 * n) := Mild.lg_prod (Mild.lg_of_mild (Mild.const _)) Mild.log

theorem idxC_mild : Mild fun n _ => idxC n := by
  have l : Mild fun n _ => lg (n + n * (2 * n + 1)) := Mild.lg_sum Mild.log (Mild.lg_prod Mild.log (Mild.lg_sum (Mild.lg_prod (Mild.lg_of_mild (Mild.const _)) Mild.log) (Mild.lg_of_mild (Mild.const _))))
  unfold idxC
  mild

theorem dueC_mild (B b : ℕ) : Mild fun n K => dueC B n ((2 * bits n) ^ b * K ^ b) K K := by
  have l1 := lg_two_bits
  have l2 := lg_sixteen
  have i := idxC_mild
  have z : Mild fun n K => (2 * bits n) ^ b * K ^ b := ⟨b, fun _ _ _ => le_rfl⟩
  unfold dueC layC fareC adoptC
  mild

theorem scoreC_mild (B e : ℕ) : Mild fun n _ => scoreC B n ((2 * bits n) ^ e) + 1 := by
  have z : Mild fun n _ => (2 * bits n) ^ e := ⟨e, fun n K hK => Nat.le_mul_of_pos_right _ (Nat.pow_pos hK)⟩
  have l : Mild fun n _ => lg (roomy B n) := by
    unfold roomy
    exact Mild.lg_prod (Mild.lg_of_mild (Mild.const _)) (Mild.lg_sum Mild.log (Mild.lg_of_mild (Mild.const _)))
  unfold scoreC gainC
  mild

set_option maxHeartbeats 1000000 in
/-- **(30): `AdoptOk`.** -/
theorem adoptOk {B : ℕ} (hP : PicksOk B) : AdoptOk B := by
  obtain ⟨e₀, hP⟩ := hP
  obtain ⟨e₁, he₁⟩ := idxC_mild
  refine ⟨e₀ + e₁, fun e he => ?_⟩
  obtain ⟨b, hP⟩ := hP e (by omega)
  obtain ⟨b₁, hb₁⟩ := dueC_mild B b
  obtain ⟨b₂, hb₂⟩ := scoreC_mild B e
  refine ⟨b + b₁ + b₂ + 2, fun p st k κ₀ K K₁ K' A Z W I q now E L T T' D _ hD hL => ?_⟩
  intro m t1 t2 t3 t4 hH t5 r
  have hB : 1 ≤ bits p.n := one_le_bits p.n
  have big := E.big
  have k1 : 1 ≤ K₁ := (Nat.one_le_pow _ _ (by omega)).trans (big.read.1.trans big.read.2)
  obtain ⟨hW, hn⟩ := E.truth
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = (2 * bits p.n) ^ b * K₁ ^ b := ⟨_, rfl⟩
  have E' := env_less E (show b ≤ b + b₁ + b₂ + 2 by omega)
  rw [← hK₀] at E'
  obtain ⟨-, l2⟩ := hP p st k κ₀ K K₁ K₀ A Z W I q now E'
  obtain ⟨-, -, r1, -⟩ := l2 _ hL.pick
  rw [Array.length_toList] at r1
  have num := big.place.num
  have c4 : 4 ≤ (2 * bits p.n) ^ (b + b₁ + b₂ + 2) := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ (2 * bits p.n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have ad := num.adopt
  rw [E.high] at ad
  have ad : p.F ^ 3 * p.J k.2 ≤ st.N.G := (Nat.le_mul_of_pos_left _ (by omega)).trans ad
  have hG : 1 ≤ st.N.G ∧ 4 * st.N.G ≤ st.N.S := ⟨num.one.2.1, (Nat.mul_le_mul_right _ c4).trans num.wide.1⟩
  have hS1 : 1 ≤ st.N.S := by omega
  have sc : scoreC B W.n (small W e) + 1 ≤ κ₀ := by
    have x := hb₂ W.n 1 le_rfl
    beta_reduce at x
    rw [one_pow, mul_one] at x
    refine x.trans (le_trans ?_ big.read.1)
    rw [hn]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have ic : idxC W.n ≤ small W e := by
    have x := he₁ W.n 1 le_rfl
    beta_reduce at x
    rw [one_pow, mul_one] at x
    exact x.trans (Nat.pow_le_pow_right (by have := one_le_bits W.n; omega) (by omega))
  have M := hL.moving E.site ⟨hW, hn⟩ E.kids num.same big.par.one.1 ⟨big.par.one.2.1, (E.fan_le (by omega)).2⟩ hG ad ⟨by omega, by omega⟩ hD ⟨t1, t2, t3, t4, t5⟩ hH
  have hn' : q.per ≤ W.n := by
    have a : ((home I q).own W (T m) D).length ≤ (home I q).loc W D := by
      have d : (home I q).D₀ ≤ T m := by
        have g2 := (hL.legs true).1
        obtain ⟨_, l⟩ := g2.log
        have := l.mono.monotone (Nat.zero_le m)
        rw [g2.dates.1, (hL.sides E.site true).1] at this
        exact this
      have := Place.loc_add (W := W) (I := home I q) d t4.le
      omega
    have d : (home I q).loc W D ≤ (home I q).loc W now := Place.loc_mono (by
      show q.D ≤ D
      omega) hD
    have := E.short (by omega)
    omega
  obtain ⟨g1, g2, g3, g4⟩ := hL.adopt E.site hW M ic hH hn' fun two => hL.lines_le E.site num.same.2 hS1 hG ⟨num.roles, num.one.1⟩ r1 two
  refine ⟨g1, g2, fun X hX => ⟨X, g3 X hX, ?_⟩⟩
  rw [Nat.add_mul]
  refine Nat.add_le_add_left ?_ _
  have pe := per_le E.site
  have dv := Nat.div_mul_le_self (fareC W.n K κ₀ * q.p) (st.N.S ^ 2)
  have cst : dueC B W.n K₀ K κ₀ ≤ K' := by
    have m := dueC_mono B W.n K₀ E.le big.read.2
    have x := (hb₁ W.n K₁ k1).trans (pow_up k1 (show b₁ ≤ b + b₁ + b₂ + 2 by omega))
    beta_reduce at x
    rw [hn] at x m ⊢
    rw [← hK₀] at x
    have := big.up
    omega
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = fareC W.n K κ₀ * q.p / st.N.S ^ 2 := ⟨_, rfl⟩
  rw [← hΦ] at g4 dv
  calc r.cost * st.N.S ≤ layC B W.n (2 ^ bits W.n) K κ₀ * (((2 * B + 19) * K₀ + 4) * st.N.S * (q.per + 1 + Φ)) * st.N.S := Nat.mul_le_mul_right _ g4
    _ = layC B W.n (2 ^ bits W.n) K κ₀ * ((2 * B + 19) * K₀ + 4) * ((q.per + 1) * st.N.S ^ 2 + Φ * st.N.S ^ 2) := by ring
    _ ≤ layC B W.n (2 ^ bits W.n) K κ₀ * ((2 * B + 19) * K₀ + 4) * (3 * q.p + fareC W.n K κ₀ * q.p) := Nat.mul_le_mul_left _ (Nat.add_le_add pe dv)
    _ = dueC B W.n K₀ K κ₀ * q.p := by unfold dueC; ring
    _ ≤ _ := Nat.mul_le_mul_right _ cst

end RangeLIS.Curve.Ind.Tall
