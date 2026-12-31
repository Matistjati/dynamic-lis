import RangeLIS.Curve.DRanks

/-!
# Letter D: one fixed case of B3

**Paper:** `lem:dense`.

`words`: the counting for independent uniform draws.  The text chooses the bad places, `C(Q,h) (10δ)^h`; here each bad word has the weight 4, as in paper 2 (`BelowHalf/OddsTail.lean`), which gives the same `2^(-h)`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Sample

open Finset RangeLIS.PaperText.Below RangeLIS.BelowHalf

/-- **Many bad draws are unlikely.**  If at most a fraction `10/K` of the `w` words are bad, then at least `h` of `Q` words are bad with probability at most `2^(-h)`, provided `(1+30/K)^Q ≤ 2^h`. -/
theorem words {w K h Q : ℕ} (Bad : Fin w → Prop) [DecidablePred Bad] (few : K * ((univ : Finset (Fin w)).filter Bad).card ≤ 10 * w) (hK : 0 < K) (num : (K + 30) ^ Q ≤ 2 ^ h * K ^ Q) :
    ((univ : Finset (Fin Q → Fin w)).filter fun v => h ≤ ((univ : Finset (Fin Q)).filter fun r => Bad (v r)).card).card * 2 ^ h ≤ w ^ Q := by
  set F := (univ : Finset (Fin Q → Fin w)).filter fun v => h ≤ ((univ : Finset (Fin Q)).filter fun r => Bad (v r)).card
  let g : Fin w → ℕ := fun x => if Bad x then 4 else 1
  have one : K * ∑ x, g x ≤ (K + 30) * w := by
    have : ∑ x, g x = w + 3 * ((univ : Finset (Fin w)).filter Bad).card := by
      have e : ∀ x, g x = 1 + 3 * if Bad x then 1 else 0 := fun x => by simp only [g]; split_ifs <;> rfl
      simp only [e, sum_add_distrib, ← mul_sum, sum_boole, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.cast_id]
    rw [this]
    calc K * (w + 3 * ((univ : Finset (Fin w)).filter Bad).card) = K * w + 3 * (K * ((univ : Finset (Fin w)).filter Bad).card) := by ring
      _ ≤ K * w + 3 * (10 * w) := by omega
      _ = _ := by ring
  have all : (∑ x, g x) ^ Q = ∑ v : Fin Q → Fin w, ∏ r, g (v r) := by
    have := prod_univ_sum (fun _ : Fin Q => (univ : Finset (Fin w))) fun _ => g
    rw [prod_const, card_univ, Fintype.card_fin, Fintype.piFinset_univ] at this
    exact this
  have big : F.card * 4 ^ h ≤ (∑ x, g x) ^ Q := by
    rw [all, ← smul_eq_mul, ← sum_const]
    refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset (subset_univ F))
    have h' := (mem_filter.1 hv).2
    simp only [g]
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    exact Nat.pow_le_pow_right (by norm_num) h'
  have up : F.card * 2 ^ h * (2 ^ h * K ^ Q) ≤ w ^ Q * (2 ^ h * K ^ Q) := by
    calc F.card * 2 ^ h * (2 ^ h * K ^ Q) = F.card * 4 ^ h * K ^ Q := by rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]; ring
      _ ≤ (∑ x, g x) ^ Q * K ^ Q := Nat.mul_le_mul_right _ big
      _ = (K * ∑ x, g x) ^ Q := by rw [mul_pow, Nat.mul_comm]
      _ ≤ ((K + 30) * w) ^ Q := Nat.pow_le_pow_left one _
      _ = (K + 30) ^ Q * w ^ Q := mul_pow _ _ _
      _ ≤ 2 ^ h * K ^ Q * w ^ Q := Nat.mul_le_mul_right _ num
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right up (by positivity)

/-- The number that the counting needs: `(1 + 30/K)^m ≤ 2` if `60 m ≤ K` (Bernoulli). -/
theorem grow_small {K m : ℕ} (hK : 60 * m ≤ K) : (K + 30) ^ m ≤ 2 * K ^ m := by
  have h0 : (0 : ℝ) < (K : ℝ) + 30 := by positivity
  have h1 : (60 : ℝ) * m ≤ K := by exact_mod_cast hK
  have b := one_add_mul_le_pow (a := -(30 / ((K : ℝ) + 30))) (by
    rw [neg_le_neg_iff, div_le_iff₀ h0]; nlinarith [Nat.cast_nonneg (α := ℝ) K]) m
  have e : 1 + -(30 / ((K : ℝ) + 30)) = K / (K + 30) := by field_simp; ring
  have half : (1 : ℝ) / 2 ≤ 1 + (m : ℝ) * -(30 / ((K : ℝ) + 30)) := by
    have : (m : ℝ) * (30 / ((K : ℝ) + 30)) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ h0]; linarith
    linarith
  rw [e, div_pow] at b
  have k := half.trans b
  rw [div_le_div_iff₀ (by norm_num) (by positivity)] at k
  have : ((K : ℝ) + 30) ^ m ≤ 2 * (K : ℝ) ^ m := by linarith
  exact_mod_cast this

/-! ### The constants -/

theorem bits_pos (n : ℕ) : 8 ≤ bits n ∨ n = 0 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · exact .inr h
  left
  have h1 := two_pow_bits n
  by_contra h2
  have h3 : 2 ^ bits n ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold NN at h1
  omega

theorem bits_one (n : ℕ) : 1 ≤ bits n := by
  have h1 := two_pow_bits n
  by_contra h2
  rw [show bits n = 0 by omega] at h1
  unfold NN at h1
  omega

/-- `Q = L³ · ηQ`. -/
theorem draws_eq (B n : ℕ) : draws B n = bits n ^ 3 * lost B n := by unfold draws lost; ring

theorem lost_pos (B n : ℕ) : 1 ≤ lost B n := Nat.mul_pos (by omega) (Nat.pow_pos (bits_one n))

theorem bins_pos (n : ℕ) : 1 ≤ bins n := Nat.mul_pos (by norm_num) (Nat.pow_pos (bits_one n))

theorem bins_num (B n : ℕ) : (bins n + 30) ^ draws B n ≤ 2 ^ lost B n * bins n ^ draws B n := by
  have h : 60 * bits n ^ 3 ≤ bins n := by
    unfold bins
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (bits_one n) (by norm_num))
  rw [draws_eq, pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (grow_small h) _

/-! ### One layer, and `Q` layers -/

variable {P₀ : Finset Pt} {a b x₁ z₂ x j : ℤ} {M : ℕ}

/-- "The modulo distribution multiplies the miss probability by at most two since `2^L ≥ Λ`." -/
theorem one_layer {w : ℕ} (hM : 1 ≤ M) (es : List Ev) (h0 : OneEach P₀) (hr : OkRun P₀ es) (hΛ : 1 ≤ tr P₀ a b x₁ z₂) (hw : tr P₀ a b x₁ z₂ ≤ w)
    (hes : M * (es.filter fun e => decide (e.InBox a b x₁ z₂)).length ≤ tr P₀ a b x₁ z₂) (h1 : x₁ ≤ x) (h3 : j ≤ z₂)
    (loss : M * tr P₀ a b x₁ z₂ ≤ M * tr P₀ a b x j + 2 * tr P₀ a b x₁ z₂) :
    M * ((univ : Finset (Fin w)).filter fun v : Fin w => ¬ Hits (runEv P₀ es) a b (drawn M P₀ a b x₁ z₂ v) x j).card ≤ 10 * w := by
  have hb := ranks_miss hM es h0 hr hΛ hes h1 h3 loss
  set Λ := tr P₀ a b x₁ z₂
  set F := (Icc 1 Λ).filter fun ρ => ¬ Hits (runEv P₀ es) a b (layerAt M P₀ a b x₁ z₂ ρ) x j
  have k1 := Odds.bias (H := Λ) (M := w) (by omega) hw F
  have k2 : ((univ : Finset (Fin w)).filter fun v : Fin w => ¬ Hits (runEv P₀ es) a b (drawn M P₀ a b x₁ z₂ v) x j) ⊆
      (univ : Finset (Fin w)).filter fun v : Fin w => 1 + (v : ℕ) % Λ ∈ F := by
    intro v hv
    rw [mem_filter] at hv ⊢
    refine ⟨hv.1, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, ?_⟩, hv.2⟩⟩
    have := Nat.mod_lt (v : ℕ) (show Λ > 0 by omega)
    omega
  have k3 := card_le_card k2
  set c := ((univ : Finset (Fin w)).filter fun v : Fin w => ¬ Hits (runEv P₀ es) a b (drawn M P₀ a b x₁ z₂ v) x j).card
  set d := ((univ : Finset (Fin w)).filter fun v : Fin w => 1 + (v : ℕ) % Λ ∈ F).card
  have k4 : Λ * (M * c) ≤ Λ * (10 * w) := by
    calc Λ * (M * c) ≤ Λ * (M * d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ k3)
      _ = M * (Λ * d) := by ring
      _ ≤ M * (2 * (F.card * w)) := Nat.mul_le_mul_left _ k1
      _ = 2 * ((M * F.card) * w) := by ring
      _ ≤ 2 * ((5 * Λ) * w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
      _ = Λ * (10 * w) := by ring
  exact Nat.le_of_mul_le_mul_left k4 (by omega)

/-- One case, counted in outcomes. -/
theorem case_count (B n : ℕ) (hx0 : 0 ≤ x₁) (hzn : z₂ ≤ n) (es : List Ev) (h0 : OneEach P₀) (hr : OkRun P₀ es) (hΛ : 1 ≤ tr P₀ a b x₁ z₂)
    (hes : bins n * (es.filter fun e => decide (e.InBox a b x₁ z₂)).length ≤ tr P₀ a b x₁ z₂) (h1 : x₁ ≤ x) (h3 : j ≤ z₂)
    (loss : bins n * tr P₀ a b x₁ z₂ ≤ bins n * tr P₀ a b x j + 2 * tr P₀ a b x₁ z₂) :
    ((univ : Finset (Omega (draws B n) (bits n))).filter fun χ => lost B n ≤ missing (bins n) (num χ) P₀ (runEv P₀ es) a b x₁ z₂ x j).card * 2 ^ lost B n ≤ (2 ^ bits n) ^ draws B n := by
  have hx : x₁ < z₂ := by
    by_contra h
    have : tr P₀ a b x₁ z₂ = 0 := ch_zero fun k => h k.2
    omega
  have hM : tr P₀ a b x₁ z₂ ≤ 2 ^ bits n := by
    have := tr_le_heights (P := P₀) (a := a) (b := b) hx.le
    have := two_pow_bits n
    unfold NN at this
    omega
  exact words (fun v : Fin (2 ^ bits n) => ¬ Hits (runEv P₀ es) a b (drawn (bins n) P₀ a b x₁ z₂ v) x j)
    (one_layer (bins_pos n) es h0 hr hΛ hM hes h1 h3 loss) (bins_pos n) (bins_num B n)

/-- **One case**: "the probability of at least `h = ηQ` misses is at most `2^(-h)`". Everything except `χ` is fixed before the draw. -/
theorem one_case (B n : ℕ) (hx0 : 0 ≤ x₁) (hzn : z₂ ≤ n) (es : List Ev) (h0 : OneEach P₀) (hr : OkRun P₀ es) (hΛ : 1 ≤ tr P₀ a b x₁ z₂)
    (hes : bins n * (es.filter fun e => decide (e.InBox a b x₁ z₂)).length ≤ tr P₀ a b x₁ z₂) (h1 : x₁ ≤ x) (h3 : j ≤ z₂)
    (loss : bins n * tr P₀ a b x₁ z₂ ≤ bins n * tr P₀ a b x j + 2 * tr P₀ a b x₁ z₂) :
    Pr {χ : Omega (draws B n) (bits n) | lost B n ≤ missing (bins n) (num χ) P₀ (runEv P₀ es) a b x₁ z₂ x j} ≤ (2 : ℝ) ^ (-(lost B n : ℝ)) := by
  classical
  have k := case_count B n hx0 hzn es h0 hr hΛ hes h1 h3 loss
  rw [Pr_eq, Real.rpow_neg (by norm_num), Real.rpow_natCast, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast k

end RangeLIS.Curve.Sample
