import RangeLIS.BelowHalf.ScaleReal
import RangeLIS.CubeOuter.Spec

/-!
# Powers of `n`, and `≪` (D1, E1)

**Paper:** `sec:numbers`, `def:contract`, `lem:query`, `lem:assignments`.

* `Pw f e`: "`f ≍ n^e`" for all `n ≥ 1`.
* `Ll f g`: "`f ≪ g`": "Write `A ≪ C` if `A/C = O(n^{-γ})` for some fixed `γ > 0`."
* `Pw.ll`: the exponents decide `≪`.  `Ll.large`: then `f` times every fixed power of the logarithm is at most `g`, for all sufficiently large `n`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Rates

open DynLIS.CubeOuter (lg)

/-- `f ≍ n^e`. -/
def Pw (f : ℕ → ℝ) (e : ℝ) : Prop := ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ e ≤ f n ∧ f n ≤ C * (n : ℝ) ^ e

/-- `f ≪ g`. -/
def Ll (f g : ℕ → ℝ) : Prop := ∃ γ C : ℝ, 0 < γ ∧ ∀ n : ℕ, 1 ≤ n → f n ≤ C * (n : ℝ) ^ (-γ) * g n

variable {f g : ℕ → ℝ} {a b : ℝ}

theorem cast_pos' {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < n := by exact_mod_cast hn

theorem Pw.pos (h : Pw f a) {n : ℕ} (hn : 1 ≤ n) : 0 < f n := by
  obtain ⟨c, C, hc, -, h⟩ := h
  exact (mul_pos hc (Real.rpow_pos_of_pos (cast_pos' hn) _)).trans_le (h n hn).1

theorem Pw.self (e : ℝ) : Pw (fun n => (n : ℝ) ^ e) e := ⟨1, 1, one_pos, one_pos, fun n _ => by simp⟩

theorem Pw.one : Pw (fun _ => 1) 0 := ⟨1, 1, one_pos, one_pos, fun n _ => by simp⟩

theorem Pw.id : Pw (fun n => (n : ℝ)) 1 := ⟨1, 1, one_pos, one_pos, fun n _ => by simp⟩

theorem Pw.congr (h : Pw f a) (e : a = b) (hfg : ∀ n, f n = g n) : Pw g b := by
  have : f = g := funext hfg
  subst e; subst this; exact h

theorem Pw.mul (h : Pw f a) (h' : Pw g b) : Pw (fun n => f n * g n) (a + b) := by
  have hf := fun n (hn : 1 ≤ n) => (h.pos hn).le
  have hg := fun n (hn : 1 ≤ n) => (h'.pos hn).le
  obtain ⟨c, C, hc, hC, h⟩ := h
  obtain ⟨c', C', hc', hC', h'⟩ := h'
  refine ⟨c * c', C * C', mul_pos hc hc', mul_pos hC hC', fun n hn => ?_⟩
  have n0 := cast_pos' hn
  rw [Real.rpow_add n0]
  constructor
  · calc _ = (c * (n : ℝ) ^ a) * (c' * (n : ℝ) ^ b) := by ring
      _ ≤ _ := mul_le_mul (h n hn).1 (h' n hn).1 (by positivity) (hf n hn)
  · calc _ ≤ (C * (n : ℝ) ^ a) * (C' * (n : ℝ) ^ b) := mul_le_mul (h n hn).2 (h' n hn).2 (hg n hn) (by positivity)
      _ = _ := by ring

/-- A fixed real power, of any sign. -/
theorem Pw.inv (h : Pw f a) : Pw (fun n => (f n)⁻¹) (-a) := by
  have hf := fun n (hn : 1 ≤ n) => h.pos hn
  obtain ⟨c, C, hc, hC, h⟩ := h
  refine ⟨C⁻¹, c⁻¹, inv_pos.2 hC, inv_pos.2 hc, fun n hn => ?_⟩
  have n0 := cast_pos' hn
  rw [Real.rpow_neg n0.le, ← mul_inv, ← mul_inv]
  exact ⟨inv_anti₀ (hf n hn) (h n hn).2, inv_anti₀ (by positivity) (h n hn).1⟩

theorem Pw.div (h : Pw f a) (h' : Pw g b) : Pw (fun n => f n / g n) (a - b) :=
  (h.mul h'.inv).congr (by ring) fun n => (div_eq_mul_inv _ _).symm

theorem Pw.rpow (h : Pw f a) {e : ℝ} (he : 0 ≤ e) : Pw (fun n => f n ^ e) (a * e) := by
  have hf := fun n (hn : 1 ≤ n) => (h.pos hn).le
  obtain ⟨c, C, hc, hC, h⟩ := h
  refine ⟨c ^ e, C ^ e, Real.rpow_pos_of_pos hc _, Real.rpow_pos_of_pos hC _, fun n hn => ?_⟩
  have n0 := cast_pos' hn
  rw [Real.rpow_mul n0.le, ← Real.mul_rpow hc.le (by positivity), ← Real.mul_rpow hC.le (by positivity)]
  exact ⟨Real.rpow_le_rpow (by positivity) (h n hn).1 he, Real.rpow_le_rpow (hf n hn) (h n hn).2 he⟩

theorem Pw.pow (h : Pw f a) (k : ℕ) : Pw (fun n => f n ^ k) (a * k) :=
  (h.rpow (Nat.cast_nonneg k)).congr rfl fun n => Real.rpow_natCast _ _

/-- "Round up the following powers to integers": the exponent stays, if it is not negative. -/
theorem Pw.ceil (h : Pw f a) (ha : 0 ≤ a) : Pw (fun n => (⌈f n⌉₊ : ℝ)) a := by
  have hf := fun n (hn : 1 ≤ n) => (h.pos hn).le
  obtain ⟨c, C, hc, hC, h⟩ := h
  refine ⟨c, C + 1, hc, by linarith, fun n hn => ⟨(h n hn).1.trans (Nat.le_ceil _), ?_⟩⟩
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ a := Real.one_le_rpow (by exact_mod_cast hn) ha
  have := (Nat.ceil_lt_add_one (hf n hn)).le
  have := (h n hn).2
  linarith

/-- **The smaller exponent is `≪`.** -/
theorem Pw.ll (h : Pw f a) (h' : Pw g b) (hab : a < b) : Ll f g := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  obtain ⟨c', C', hc', hC', h'⟩ := h'
  refine ⟨b - a, C / c', by linarith, fun n hn => (h n hn).2.trans ?_⟩
  have n0 := cast_pos' hn
  calc C * (n : ℝ) ^ a = C / c' * (n : ℝ) ^ (-(b - a)) * (c' * (n : ℝ) ^ b) := by
        rw [show a = -(b - a) + b by ring, Real.rpow_add n0]; field_simp; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (h' n hn).1 (by positivity)

/-- The exponents bound the quotient. -/
theorem Pw.le (h : Pw f a) (h' : Pw g b) (hab : a ≤ b) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → f n ≤ C * g n := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  obtain ⟨c', C', hc', hC', h'⟩ := h'
  refine ⟨C / c', by positivity, fun n hn => (h n hn).2.trans ?_⟩
  calc C * (n : ℝ) ^ a ≤ C * (n : ℝ) ^ b := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hab) hC.le
    _ = C / c' * (c' * (n : ℝ) ^ b) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h' n hn).1 (by positivity)

/-- A fixed power of the logarithm is below every fixed power of `n`. -/
theorem lg_small (k : ℕ) {γ : ℝ} (hγ : 0 < γ) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (lg n : ℝ) ^ k ≤ C * (n : ℝ) ^ γ := by
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / γ)
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · have : 0 < 1 / γ := by positivity
      norm_num at hq; linarith
    · exact h
  refine ⟨(4 + 2 * (q * k) : ℝ) ^ k, by positivity, fun n hn => (BelowHalf.Scale.lg_pow hn k q hq0).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_) (by positivity)
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq0
  rw [div_le_iff₀ q0]
  rw [div_lt_iff₀ hγ] at hq
  linarith

/-- **For all sufficiently large `n` the gap is wider than any fixed power of the logarithm.** -/
theorem Ll.large (h : Ll f g) (hf : ∀ n, 1 ≤ n → 0 ≤ f n) (hg : ∀ n, 1 ≤ n → 0 ≤ g n) (c : ℝ) (k : ℕ) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → c * (lg n : ℝ) ^ k * f n ≤ g n := by
  obtain ⟨γ, C, hγ, h⟩ := h
  obtain ⟨D, hD, hl⟩ := lg_small k (half_pos hγ)
  set B := |c| * D * |C| with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (B ^ (2 / γ))
  refine ⟨m + 1, by omega, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have n0 := cast_pos' hn1
  have hBn : B ≤ (n : ℝ) ^ (γ / 2) := by
    have h1 : B ^ (2 / γ) ≤ n := hm.trans (by exact_mod_cast (by omega : m ≤ n))
    calc B = (B ^ (2 / γ)) ^ (γ / 2) := by rw [← Real.rpow_mul hB0, show 2 / γ * (γ / 2) = 1 by field_simp, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have g0 := hg n hn1
  have h2 : f n ≤ |C| * (n : ℝ) ^ (-γ) * g n := (h n hn1).trans (by gcongr; exact le_abs_self C)
  have h3 : (0 : ℝ) ≤ |C| * (n : ℝ) ^ (-γ) * g n := by positivity
  have hlk : (0 : ℝ) ≤ (lg n : ℝ) ^ k := by positivity
  calc c * (lg n : ℝ) ^ k * f n ≤ |c| * (lg n : ℝ) ^ k * (|C| * (n : ℝ) ^ (-γ) * g n) := by
        have f0 := hf n hn1
        have : c ≤ |c| := le_abs_self c
        gcongr
    _ ≤ |c| * (D * (n : ℝ) ^ (γ / 2)) * (|C| * (n : ℝ) ^ (-γ) * g n) := by gcongr; exact hl n hn1
    _ = B * (n : ℝ) ^ (γ / 2) * (n : ℝ) ^ (-γ) * g n := by rw [hB]; ring
    _ ≤ (n : ℝ) ^ (γ / 2) * (n : ℝ) ^ (γ / 2) * (n : ℝ) ^ (-γ) * g n := by gcongr
    _ = g n := by rw [← Real.rpow_add n0, ← Real.rpow_add n0, show γ / 2 + γ / 2 + -γ = 0 by ring, Real.rpow_zero, one_mul]

end RangeLIS.Curve.Rates
