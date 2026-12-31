import RangeLIS.Curve.KBirthPay
import RangeLIS.Curve.KGrabCell

/-!
# D4, the birth of a high cell: `LayerOk` and `BirthOk`

**Paper:** `lem:high-step`.

* `env_fit`: the numbers of a step are those that a layer needs: `r F ≤ S ≤ n < F^B`, so the starting trees have at most `B + 1` levels.
* `layerOk`: **the birth of one layer**.
* `birthOk`: **`BirthOk`**, with the sum over the layers (`birthOk_of`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Sample (bins)
open RangeLIS.Curve.Little (Log)
open DynLIS.CubeOuter (Price lg)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {st : Stage} {k : ℕ × ℕ} {κ₀ B b K K₁ K' : ℕ} {I : Place} {q : Plot} {N : Num} {v : ℕ}

/-- The dates of the adoptions increase, and the first one is the birth. -/
theorem tms_birth (hs : Site W I N q v) (hS : 1 ≤ N.S) : StrictMono (tms W I q) ∧ tms W I q 0 = q.D := by
  have h1 := (per_large hs hS).2
  have hD : (home I q).D₀ ≤ W.es.length := hs.dates.2.1.trans hs.dates.2.2
  constructor
  · intro i j hij
    have lt : i * q.per < j * q.per := Nat.mul_lt_mul_of_pos_right hij h1
    unfold tms
    by_cases c : j * q.per ≤ (home I q).loc W W.es.length
    · rw [if_pos c, if_pos (lt.le.trans c)]
      obtain ⟨a1, a2, a3⟩ := Place.date_spec (I := home I q) hD (lt.le.trans c)
      obtain ⟨b1, b2, b3⟩ := Place.date_spec (I := home I q) hD c
      by_contra n
      have := Place.loc_mono (W := W) (I := home I q) b1 (not_lt.1 n)
      rw [a3, b3] at this
      omega
    · rw [if_neg c]
      by_cases c' : i * q.per ≤ (home I q).loc W W.es.length
      · rw [if_pos c']
        exact lt_of_le_of_lt (Place.date_le (W := W) (I := home I q) hD c') (by omega)
      · rw [if_neg c']; omega
  · unfold tms
    rw [Nat.zero_mul, if_pos (Nat.zero_le _)]
    exact Place.date_birth (W := W) (I := home I q)

/-- What the prices of a layer need of the slack. -/
def readyC (B n : ℕ) : ℕ := readC n + 2 * bins n + (B + 2)

theorem small_mono {W : Truth} {e e' : ℕ} (h : e ≤ e') : small W e ≤ small W e' := Nat.pow_le_pow_right (by have := one_le_bits W.n; omega) h

/-- **The numbers of a step fit.** -/
theorem env_fit (E : Env B b p st k κ₀ K K₁ K' A Z W I q v) (hb : 7 ≤ b) (hc : readyC B W.n ≤ (2 * bits W.n) ^ b) {κ : ℕ} (hκ : Leg.bornC W.n ≤ κ ∧ fixedGood.1.unit (12 * W.n) 0 ≤ κ) :
    Fitting W B p k κ₀ κ st.N q.p (B - 1) ∧ ∀ P ∈ picks q, Thin W st.N (B - 1) P := by
  have hW := E.truth.1
  have en := E.truth.2
  have num := E.big.place.num
  have par := E.big.par
  rw [← en] at num par
  have deep := E.big.deep
  have read := E.big.read
  rw [← en] at deep read
  have hV := env_bins E hb
  generalize hcc : (2 * bits W.n) ^ b = c at hc num par read
  unfold readyC at hc
  have hB1 : 1 ≤ bins W.n := by have := Nat.one_le_pow 6 (bits W.n) (one_le_bits W.n); unfold Sample.bins; omega
  have pos := hW.pos.1
  have j0 := par.one.2.2.1 0
  have cF : c ≤ p.F := par.big
  have cS : c * p.F ≤ p.S := (Nat.mul_le_mul_left c (Nat.le_mul_of_pos_right _ j0)).trans par.first
  have F1 := par.one.2.1
  have Sn : p.S ≤ W.n := by rw [en]; exact par.one.2.2.2
  have FS : p.F ≤ p.S := (Nat.le_mul_of_pos_left _ (by omega)).trans cS
  have cS' : c ≤ p.S := cF.trans FS
  have B1 : 1 ≤ B := by
    by_contra h
    obtain rfl : B = 0 := by omega
    rw [pow_zero] at deep; omega
  obtain ⟨sS, sF⟩ := num.same
  refine ⟨⟨⟨by rw [sS]; omega, num.one.2.1, by rw [sF]; omega, by rw [sF]; exact FS.trans Sn⟩, sS, E.rank, ⟨by omega, by omega⟩, hκ, by omega, by omega⟩, fun P hP => ?_⟩
  -- `r F ≤ S`
  have thin := pick_thin hW E.site hV hP
  have Jh : 1 ≤ p.factor st.high := by rw [E.high]; exact par.one.2.2.1 k.2
  have ad : c * p.F ^ 3 ≤ 2 * st.N.V := ((Nat.mul_le_mul_left c (Nat.le_mul_of_pos_right _ Jh)).trans num.adopt).trans (by have := num.roles; omega)
  have F3 : p.F ≤ p.F ^ 3 := Nat.le_self_pow (by omega) _
  have rF : P.length * p.F ≤ st.N.S := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 * bins W.n by omega)
    calc 2 * bins W.n * (P.length * p.F) ≤ c * (P.length * p.F ^ 3) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ F3)
      _ = P.length * (c * p.F ^ 3) := by ring
      _ ≤ P.length * (2 * st.N.V) := Nat.mul_le_mul_left _ ad
      _ = 2 * (P.length * st.N.V) := by ring
      _ ≤ 2 * (bins W.n * st.N.S) := Nat.mul_le_mul_left _ thin
      _ = _ := by ring
  have rS : P.length ≤ st.N.S := (Nat.le_mul_of_pos_right _ F1).trans rF
  refine ⟨⟨rS, by rw [sS] at rS; exact rS.trans Sn⟩, ?_⟩
  rw [sF]
  refine Nat.le_of_mul_le_mul_right ?_ F1
  rw [← pow_succ, Nat.sub_add_cancel B1]
  rw [sS] at rF
  exact (rF.trans Sn).trans deep.le

/-- The factor of `LayerOk`. -/
def mainC (B n : ℕ) : ℕ := Leg.bornC n + fixedGood.1.unit (12 * n) 0 + layerC n (bits n) B (readC n + 1) * (B + 9)

theorem bits_mild : Mild fun n _ => bits n := ⟨1, fun n K hK => by
  rw [pow_one, pow_one]; exact (by omega : bits n ≤ 2 * bits n).trans (Nat.le_mul_of_pos_right _ hK)⟩

theorem read_mild : Mild fun n _ => readC n := by
  unfold readC gainC Leg.bornC
  mild

theorem ready_mild (B : ℕ) : Mild fun n _ => readyC B n := by
  have h1 := read_mild
  have h2 := bits_mild
  unfold readyC Sample.bins
  mild

theorem main_mild (B : ℕ) : Mild fun n _ => mainC B n := by
  have h1 := read_mild
  have h2 := bits_mild
  unfold mainC layerC flankC layPrice Leg.bornC
  mild

/-- **The birth of one layer.** -/
theorem layerOk (B : ℕ) : LayerOk B := by
  obtain ⟨e₀, h₀⟩ := main_mild B
  obtain ⟨b₁, h₁⟩ := ready_mild B
  obtain ⟨e₂, g⟩ := picksOk B
  obtain ⟨b₂, g₂⟩ := g e₂ le_rfl
  refine ⟨e₀, fun e he => ⟨max 7 (max b₁ b₂), fun p st k κ₀ K K₁ K' A Z W I q v E P hP => ?_⟩⟩
  have hW := E.truth.1
  have hs := E.site
  have L1 := one_le_bits W.n
  have hκ : mainC B W.n ≤ small W e := by
    have := h₀ W.n 1 le_rfl
    rw [Nat.one_pow, Nat.mul_one] at this
    exact this.trans (small_mono he)
  have hr : readyC B W.n ≤ (2 * bits W.n) ^ max 7 (max b₁ b₂) := by
    have := h₁ W.n 1 le_rfl
    rw [Nat.one_pow, Nat.mul_one] at this
    exact this.trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨⟨ne, few, chain⟩, sub, -⟩ := (g₂ p st k κ₀ K K₁ K' A Z W I q v (E.less (by omega))).2 P hP
  have pick : Picked W I q P := ⟨List.length_pos_iff.2 ne, chain, sub⟩
  unfold mainC at hκ
  obtain ⟨fit, thin⟩ := env_fit E (Nat.le_max_left 7 _) hr (κ := small W e) ⟨by omega, by omega⟩
  have S1 : 1 ≤ st.N.S := by have := fit.nums.1; omega
  obtain ⟨hm, h0⟩ := tms_birth hs S1
  have good := layer_good (A := A) (Y := Z) hs hW pick (thin P hP) fit hm h0 hP
  obtain ⟨X, x1, x2⟩ := layer_bill (A := A) hs hW pick (thin P hP) fit hm h0 Z
  refine ⟨good, ⟨by rw [layer_lay.2.1], ?_⟩, X, x1, x2.trans (Nat.add_le_add_left ?_ X)⟩
  · exact (sides_born (A := A) (Y := Z) hs hW pick (thin P hP) fit hm h0).1.log.1
  · have a : P.length * (1 + 8 * st.N.G + (B + 1) * st.N.F) + q.pts.length + 1 ≤ (B + 9) * (P.length * (1 + st.N.G + st.N.F) + q.pts.length + 1) := by
      have e : (B + 9) * (P.length * (1 + st.N.G + st.N.F) + q.pts.length + 1) = P.length * ((B + 9) * (1 + st.N.G + st.N.F)) + (B + 9) * (q.pts.length + 1) := by ring
      have h1 : 1 + 8 * st.N.G + (B + 1) * st.N.F ≤ (B + 9) * (1 + st.N.G + st.N.F) := by nlinarith [Nat.zero_le (B * st.N.G)]
      have h2 := Nat.mul_le_mul_left P.length h1
      have h3 : q.pts.length + 1 ≤ (B + 9) * (q.pts.length + 1) := Nat.le_mul_of_pos_left _ (by omega)
      rw [e]; omega
    refine (Nat.mul_le_mul_left _ a).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

/-- **`BirthOk`: the birth of a high cell**, (34). -/
theorem birthOk (B : ℕ) : BirthOk B := birthOk_of B (layerOk B)

end RangeLIS.Curve.Ind.Tall
