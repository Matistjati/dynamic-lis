import RangeLIS.Curve.KGrab

/-!
# `GrabOk`: the constants of (30)

**Paper:** `lem:high-step`.

**`grabOk`**: `GrabOk` from (23) at the birth (`PicksOk`).  The constant `capC` is a power of the logarithm and of the constant of the groups.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open RangeLIS.BelowHalf.Store (tableGood vecGood)
open RangeLIS.PaperText.Below (bits)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (lg_le_of_lt)

theorem capC_mono (B n K₀ : ℕ) {K K₁ κ₀ : ℕ} (h : K ≤ K₁) (h' : κ₀ ≤ K₁) : capC B n K₀ K κ₀ ≤ capC B n K₀ K₁ K₁ := by unfold capC; gcongr

theorem capC_mild (B b : ℕ) : Mild fun n K => 2 * capC B n ((2 * bits n) ^ b * K ^ b) K K + grabC n K + 1 := by
  have l1 : Mild fun n _ => lg (2 ^ bits n) := by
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
  have l2 : Mild fun n _ => lg (16 * n) := Mild.lg_prod (Mild.lg_of_mild (Mild.const _)) Mild.log
  have z : Mild fun n K => (2 * bits n) ^ b * K ^ b := ⟨b, fun _ _ _ => le_rfl⟩
  unfold capC grabC
  mild

/-- **(30): `GrabOk`.** -/
theorem grabOk {B : ℕ} (hP : PicksOk B) : GrabOk B := by
  obtain ⟨e₀, hP⟩ := hP
  refine ⟨e₀, fun e he => ?_⟩
  obtain ⟨b, hP⟩ := hP e he
  obtain ⟨b', hb'⟩ := capC_mild B b
  refine ⟨b + b' + 2, fun p st k κ₀ K K₁ K' A Z W I q now E L hL t h0 ht => ?_⟩
  have hB : 1 ≤ bits p.n := one_le_bits p.n
  have big := E.big
  have k1 : 1 ≤ K₁ := (Nat.one_le_pow _ _ (by omega)).trans (big.read.1.trans big.read.2)
  obtain ⟨hW, hn⟩ := E.truth
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = (2 * bits p.n) ^ b * K₁ ^ b := ⟨_, rfl⟩
  have E' := env_less E (show b ≤ b + b' + 2 by omega)
  rw [← hK₀] at E'
  obtain ⟨-, l2⟩ := hP p st k κ₀ K K₁ K₀ A Z W I q now E'
  obtain ⟨-, -, r1, -⟩ := l2 _ hL.pick
  rw [Array.length_toList] at r1
  have num := big.place.num
  have c4 : 4 ≤ (2 * bits p.n) ^ (b + b' + 2) := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ (2 * bits p.n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have ad := num.adopt
  rw [E.high] at ad
  have ad : p.F ^ 3 * p.J k.2 ≤ st.N.G := (Nat.le_mul_of_pos_left _ (by omega)).trans ad
  have s := hL.grab E.site hW (t := t) (C := capC B W.n K₀ K κ₀) fun two =>
    hL.grab_side E.site hW hn E.kids num.same big.par.one.1 big.par.one.2.1 ⟨num.one.2.1, (Nat.mul_le_mul_right _ c4).trans num.wide.1⟩ ⟨num.roles, num.one.1⟩ ad r1 h0 ht two
  have cst : 2 * capC B W.n K₀ K κ₀ + grabC W.n κ₀ + 1 ≤ K' := by
    have m := capC_mono B W.n K₀ E.le big.read.2
    have g : grabC W.n κ₀ ≤ grabC W.n K₁ := by unfold grabC; have := big.read.2; omega
    have x := (hb' W.n K₁ k1).trans (pow_up k1 (show b' ≤ b + b' + 2 by omega))
    beta_reduce at x
    rw [hn] at x m g ⊢
    rw [← hK₀] at x
    have := big.up
    omega
  obtain ⟨s1, s2, s3⟩ := s
  exact ⟨s1.trans (Nat.mul_le_mul_right _ (by omega)), s2.mono (by omega), s3.mono (by omega)⟩

end RangeLIS.Curve.Ind.Tall
