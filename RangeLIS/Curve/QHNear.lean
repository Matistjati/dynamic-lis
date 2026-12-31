import RangeLIS.Curve.QHLeg
import RangeLIS.Curve.PCellHighOk
import RangeLIS.Curve.THShifts

/-!
# `NearOk`: the screens inside an adoption interval, with the price (31)

**Paper:** `lem:row-screen`, `cor:row-long`.

`PriceOk` (`PCellPrice.lean`) is the only hypothesis: (31) for the two sums in the price of `Flank.Good.screen`.
`near_ok : PriceOk B → NearOk B`.  A period has at most `H` events (`own_period`), and the constant `screenC` is a power of the logarithm and of the constants of the groups (`near_mild`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open RangeLIS.PaperText.Below (bits NN)
open RangeLIS.BelowHalf.Store (tableGood)
open RangeLIS.Curve.Net (Role)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (lg_le_of_lt lt_two_pow_lg)

/-- **(31) for one leg**: the loads of its groups at one date, and the solitary work of its names. -/
def PriceOk (B : ℕ) : Prop := ∃ e₀, ∀ e ≥ e₀, ∃ b, ∀ (p : Par) (st : Stage) (k : ℕ × ℕ) (κ₀ K K₁ K' : ℕ) (A : Maker) (Z : Spec A) (W : Truth) (I : Place) (q : Plot) (v : ℕ), Env B b p st k κ₀ K K₁ K' A Z W I q v →
  ∀ (L : Layer A), L.Good Z W p k κ₀ B (small W e) I q (tms W I q) v → ∀ two : Bool, let F := L.side two
    (1 + F.net.width + st.N.F) * (q.per + 1) * st.N.S ^ 2 ≤ K' * (st.N.hi * q.p) ∧
      ∀ (κg : ℕ) (scr : Role → Script A), F.Team (p.num k.2) K Z W p k κ₀ κg (tms W I q) v scr → ∀ t, q.D ≤ t → t ≤ v → F.loads Z W scr t * st.N.S ^ 2 ≤ K' * (st.N.hi * q.p)

/-! ### The constant -/

theorem mild_bits : Mild fun n _ => bits n := ⟨1, fun n K hK => by rw [pow_one, pow_one]; exact (by omega : bits n ≤ 2 * bits n).trans (Nat.le_mul_of_pos_right _ hK)⟩

theorem mild_power (b : ℕ) : Mild fun n K => (2 * bits n) ^ b * K ^ b := ⟨b, fun _ _ _ => le_rfl⟩

theorem mild_two {f : ℕ → ℕ → ℕ} (h : Mild f) : Mild fun n K => lg (2 ^ f n K) := (h.add (Mild.const 2)).mono fun n K _ => lg_le_of_lt (by
  rw [pow_add]; have := Nat.one_le_two_pow (n := f n K); omega)

theorem screenC_mild (B : ℕ) : Mild fun n K => screenC n B K K := by
  have l1 : Mild fun n K => lg (longest n B) := by
    unfold longest
    exact Mild.lg_sum (Mild.lg_prod (Mild.lg_of_mild (Mild.const _)) Mild.log) (mild_two mild_bits)
  have l2 : Mild fun n _ => lg (16 * n) := Mild.lg_prod (Mild.lg_of_mild (Mild.const _)) Mild.log
  have r : Mild fun n K => reads n K K := by
    unfold reads
    exact ((Mild.self.add (Mild.unit_at _ l2 (Mild.const 0))).add Mild.self).add (((Mild.const 4).mul (Mild.unit _ (Mild.const 0))).add (Mild.const 1))
  have d : Mild fun n K => depthC n B K := by
    unfold depthC Pass.levels
    exact ((((Mild.const 2).mul (l1.add (Mild.const 2))).pow _).mul (Mild.self.add (Mild.const 1))).mul (Mild.self.add (Mild.const 1))
  unfold screenC
  exact ((((Mild.const 40).mul (((Mild.unit_at _ l1 r).add (Mild.const 1)).pow 2)).mul (d.pow 2)).mul (Mild.const _)).mul (Mild.self.add (Mild.const 1))

theorem screenC_mono (n B : ℕ) {K K₁ κ κ₁ : ℕ} (h : K ≤ K₁) (h' : κ ≤ κ₁) : screenC n B K κ ≤ screenC n B K₁ κ₁ := by
  have r : reads n K κ ≤ reads n K₁ κ₁ := by unfold reads; omega
  have u : Pass.nestScreenGood.1.unit (longest n B) (reads n K κ) ≤ Pass.nestScreenGood.1.unit (longest n B) (reads n K₁ κ₁) := by unfold Price.unit; gcongr
  unfold screenC depthC
  gcongr

/-- The arithmetic of the end: a price that is `≲ hi p / S²` after multiplication. -/
theorem near_price {X S c H C K : ℕ} (hS : 1 ≤ S) (h : X * S ≤ 4 * c * H) (hK : 4 * C * c ≤ K) : C * X ≤ K * (H / S + 1) := by
  have h1 : H < (H / S + 1) * S := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; have := Nat.div_add_mod H S; have := Nat.mod_lt H hS; omega
  have h2 : X ≤ 4 * c * (H / S + 1) := by
    refine Nat.le_of_mul_le_mul_right ?_ hS
    calc X * S ≤ 4 * c * H := h
      _ ≤ 4 * c * ((H / S + 1) * S) := Nat.mul_le_mul_left _ h1.le
      _ = _ := by ring
  calc C * X ≤ C * (4 * c * (H / S + 1)) := Nat.mul_le_mul_left _ h2
    _ = 4 * C * c * (H / S + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hK

/-! ### The period -/

variable {W : Truth} {I : Place} {q : Plot}

/-- **"Every `H` events"**: at most `H` events between an adoption and any date until the next one. -/
theorem own_period {i t : ℕ} (hD : q.D ≤ W.es.length) (hn : t ≤ W.es.length) (h1 : tms W I q i ≤ t) (h2 : t ≤ tms W I q (i + 1)) : ((home I q).own W (tms W I q i) t).length ≤ q.per := by
  obtain ⟨a1, a2, -⟩ := tms_first hD hn h1
  have a3 := Place.loc_add (W := W) (I := home I q) a1 h1
  have key : (home I q).loc W t ≤ (i + 1) * q.per := by
    by_cases c : tms W I q (i + 1) ≤ t
    · have e : t = tms W I q (i + 1) := le_antisymm h2 c
      have := (tms_first hD hn c).2.1
      rw [← e] at this; exact this.le
    · by_contra o
      have o1 : (i + 1) * period q.fx q.p ≤ (home I q).loc W t := (not_le.1 o).le
      have o2 := o1.trans (Place.loc_mono (W := W) (I := home I q) (a1.trans h1) hn)
      refine c ?_
      unfold tms
      rw [if_pos o2]
      exact Place.date_le (I := home I q) (a1.trans h1) o1
  have : (i + 1) * q.per = i * q.per + q.per := by ring
  omega

/-! ### The theorem -/

/-- **`NearOk` from (31).** -/
theorem near_ok {B : ℕ} (hP : PriceOk B) : NearOk B := by
  obtain ⟨e₀, hP⟩ := hP
  refine ⟨e₀, fun e he => ?_⟩
  obtain ⟨b₁, hP⟩ := hP e he
  obtain ⟨b₂, hC⟩ : Mild fun n K => (5 * screenC n B K K + 25) + 4 * screenC n B K K * ((2 * bits n) ^ b₁ * K ^ b₁) :=
    (((Mild.const 5).mul (screenC_mild B)).add (Mild.const 25)).add (((Mild.const 4).mul (screenC_mild B)).mul (mild_power b₁))
  refine ⟨max b₁ b₂, fun p st k κ₀ K K₁ K' A Z W I q now E L hL two i u t h1 h2 h3 h4 => ?_⟩
  have big := E.big
  have hn := E.truth.2
  obtain ⟨-, d2, d3⟩ := E.site.dates
  have fN : q.fx.N = st.N := by rw [E.site.fix]
  -- the numbers
  have L1 : 1 ≤ (2 * bits p.n) ^ max b₁ b₂ := Nat.pow_pos (by have := one_le_bits p.n; omega)
  have K1 : 1 ≤ K₁ := (L1.trans big.read.1).trans big.read.2
  have le : (5 * screenC W.n B K₁ K₁ + 25) + 4 * screenC W.n B K₁ K₁ * ((2 * bits p.n) ^ b₁ * K₁ ^ b₁) ≤ K' := by
    rw [hn]
    exact ((hC p.n K₁ K1).trans (pow_up K1 (le_max_right b₁ b₂))).trans big.up
  have mono := screenC_mono W.n B E.le big.read.2
  obtain ⟨same, sF⟩ := big.place.num.same
  have S1 : 1 ≤ st.N.S := by rw [same]; exact big.par.one.1
  have F1 : 1 ≤ q.fx.N.F ∧ q.fx.N.F ≤ W.n := by
    rw [fN, sF, hn]
    refine ⟨big.par.one.2.1, ?_⟩
    have a := big.par.first
    have b := big.par.one.2.2.1 0
    calc p.F ≤ (2 * bits p.n) ^ max b₁ b₂ * (p.F * p.J 0) := (Nat.le_mul_of_pos_right _ b).trans (Nat.le_mul_of_pos_left _ L1)
      _ ≤ p.S := a
      _ ≤ p.n := big.par.one.2.2.2
  -- the dates
  have g := (hL.legs two).1
  have hi : i ≤ (L.side two).log.size := (g.dates.2 i).1 (h1.trans (h2.trans h4))
  have wu : (L.side two).Within (tms W I q) now i u := ⟨hi, h1, h2.trans h4, fun _ => h2.trans h3⟩
  have wt : (L.side two).Within (tms W I q) now i t := ⟨hi, h1.trans h2, h4, fun _ => h3⟩
  have hD : q.D ≤ W.es.length := d2.trans d3
  have q0 := (tms_first hD d3 (h1.trans (h2.trans h4))).1
  obtain ⟨scr, team⟩ := g.team E.truth.1 hn E.kids
  have R := hL.leg_screen E.site E.truth.1 two team F1 wu wt h2
  obtain ⟨p1, p2⟩ := hP p st k κ₀ K K₁ _ A Z W I q now (E.low (le_max_left b₁ b₂)) L hL two
  have p2 := p2 _ scr team
  have own := own_period hD (h4.trans d3) (h1.trans h2) h3
  refine R.looser (by omega) (Nat.mul_le_mul_right _ (by omega)) ?_
  rw [fN]
  refine near_price (Nat.pow_pos S1) (c := (2 * bits p.n) ^ b₁ * K₁ ^ b₁) (C := screenC W.n B K κ₀) (H := st.N.hi * q.p) ?_ ?_
  · have a0 := p2 _ q0 (h1.trans (h2.trans h4))
    have a1 := p2 u (q0.trans h1) (h2.trans h4)
    have a2 := p2 t (q0.trans (h1.trans h2)) h4
    have a3 := Nat.mul_le_mul_right (st.N.S ^ 2) (Nat.mul_le_mul_left (1 + (L.side two).net.width + st.N.F) (Nat.add_le_add_right own 1))
    have a4 := a3.trans p1
    generalize (2 * bits p.n) ^ b₁ * K₁ ^ b₁ = c at *
    have split : ∀ x a b c s : ℕ, (x + (a + b + c)) * s = x * s + (a * s + b * s + c * s) := fun x a b c s => by ring
    rw [split, Nat.mul_assoc 4 c]
    omega
  · have := Nat.mul_le_mul_right ((2 * bits p.n) ^ b₁ * K₁ ^ b₁) (Nat.mul_le_mul_left 4 mono)
    omega

end RangeLIS.Curve.Ind.Tall
