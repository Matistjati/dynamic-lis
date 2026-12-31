module

public import RangeLIS.Corridor.Wrap
public import RangeLIS.Corridor.RateReal

/-!
# The wrapper with `Φ = Phi c`: the trade-off and the exponents

`tradeoff`: `Wrap.good` with every constant inside `Phi (c + 4)`. `exponents`: with a period between `(n + 1)^a` and `(n + 1)^a + 1`, queries take
`(n + 1)^(a + ε)` steps and assignments `(n + 1)^(1 − a + ε)`, amortised, with one constant for all `a` in `[0, 1]`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Wrap

open Steps

variable {S : SnapAlg} {c : ℕ}

/-- `Wrap.good` for `Phi c`, with the constants absorbed. -/
theorem tradeoff (hS : S.Good (Phi c)) {per : ℕ → Steps ℕ} (a₀ : Arr) {n E : ℕ} (hn : a₀.length = n) (hE : 1 ≤ E)
    (hp : (per n).val = E) (hp' : (per n).cost ≤ 3 * (n + 1)) (ops : List (ℕ × Option ℤ)) :
    (∀ l r, (query S (run S per a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
      (query S (run S per a₀ ops) l r).cost ≤ (1 + changed E n ops) * Phi (c + 4) n) ∧
    changed E n ops < E ∧
    (build S per a₀).cost ≤ (n + 1) * Phi (c + 4) n ∧
    total S per a₀ ops ≤ ops.length * ((n / E + 1) * Phi (c + 4) n) ∧
    (∀ x v, (assign S (run S per a₀ ops) x v).cost ≤ (n + 1) * Phi (c + 4) n) ∧
    memory S per a₀ ops ≤ (n + E + 1) * Phi (c + 4) n := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := good hS a₀ hn hE hp hp' ops
  have hΦ : Phi c n + 8 ≤ Phi (c + 4) n := phi_add_const (by norm_num) c n
  generalize Phi (c + 4) n = Q at *
  generalize Phi c n = P at *
  refine ⟨fun l r => ⟨(h1 l r).1, (h1 l r).2.trans (Nat.mul_le_mul_left _ (by omega))⟩, h2,
    h3.trans (Nat.mul_le_mul_left _ (by omega)), h4.trans ?_, fun x v => (h5 x v).trans ?_, h6.trans ?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  · split_ifs
    · exact Nat.mul_le_mul_left _ (by omega)
    · have := Nat.mul_le_mul_left (n + 1) (show 8 ≤ Q by omega)
      omega
  · have e : (n + E + 1) * Q = (n + 1) * Q + E * Q := by ring
    have h7 := Nat.mul_le_mul_left (n + 1) hΦ
    have h8 := Nat.mul_le_mul_left E (show 3 ≤ Q by omega)
    omega

/-- **The exponents** `a` for a query and `1 − a` for an assignment, `0 ≤ a ≤ 1`. The constant does not depend on `a`. -/
theorem exponents (hS : S.Good (Phi c)) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
    ∀ (per : ℕ → Steps ℕ) (a₀ : Arr) (n E : ℕ), a₀.length = n → (per n).val = E → (per n).cost ≤ 3 * (n + 1) →
      ((n : ℝ) + 1) ^ a ≤ E → (E : ℝ) ≤ ((n : ℝ) + 1) ^ a + 1 →
      ((build S per a₀).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε) ∧
      ∀ ops : List (ℕ × Option ℤ),
        (∀ l r, (query S (run S per a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
          ((query S (run S per a₀ ops) l r).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (a + ε)) ∧
        (total S per a₀ ops : ℝ) ≤ ops.length * (K * ((n : ℝ) + 1) ^ (1 - a + ε)) ∧
        (∀ x v, ((assign S (run S per a₀ ops) x v).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε)) ∧
        (memory S per a₀ ops : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε) := by
  obtain ⟨K, hK, h⟩ := phi_subpoly (c + 4) hε
  refine ⟨3 * K, fun a ha ha1 per a₀ n E hn hp hp' hE1 hE2 => ?_⟩
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hna : 1 ≤ ((n : ℝ) + 1) ^ a := Real.one_le_rpow hN ha
  have hE : 1 ≤ E := by exact_mod_cast hna.trans hE1
  have hΦ := h n
  have hG := fun ops => tradeoff hS a₀ hn hE hp hp' ops
  generalize Phi (c + 4) n = Q at hΦ hG
  -- a bound of the form `x · Q` with `x ≤ j (n + 1)^b`
  have key : ∀ (x m : ℕ) (b : ℝ), m ≤ x * Q → (x : ℝ) ≤ 3 * ((n : ℝ) + 1) ^ b → (m : ℝ) ≤ 3 * K * ((n : ℝ) + 1) ^ (b + ε) := by
    intro x m b h1 h2
    calc (m : ℝ) ≤ x * Q := by exact_mod_cast h1
      _ ≤ 3 * ((n : ℝ) + 1) ^ b * (K * ((n : ℝ) + 1) ^ ε) := by gcongr
      _ = _ := by rw [Real.rpow_add hN0]; ring
  have hone : ((n + 1 : ℕ) : ℝ) ≤ 3 * ((n : ℝ) + 1) ^ (1 : ℝ) := by rw [Real.rpow_one]; push_cast; linarith
  have hEN : ((n : ℝ) + 1) ^ a ≤ (n : ℝ) + 1 := (Real.rpow_le_rpow_of_exponent_le hN ha1).trans_eq (Real.rpow_one _)
  refine ⟨key _ _ _ (hG []).2.2.1 hone, fun ops => ?_⟩
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := hG ops
  refine ⟨fun l r => ⟨(h1 l r).1, key E _ _ ((h1 l r).2.trans (Nat.mul_le_mul_right _ (by omega))) (by linarith)⟩, ?_,
    fun x v => key _ _ _ (h5 x v) hone, key _ _ _ h6 ?_⟩
  · have h7 : ((n / E + 1 : ℕ) : ℝ) ≤ 3 * ((n : ℝ) + 1) ^ (1 - a) := by
      have h8 : ((n / E : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ (1 - a) := by
        rw [Real.rpow_sub hN0, Real.rpow_one]
        exact Nat.cast_div_le.trans (div_le_div₀ hN0.le (by linarith) (by linarith) hE1)
      have h9 : 1 ≤ ((n : ℝ) + 1) ^ (1 - a) := Real.one_le_rpow hN (by linarith)
      push_cast at h8 ⊢; linarith
    have h10 := key (n / E + 1) _ _ le_rfl h7
    calc (total S per a₀ ops : ℝ) ≤ ops.length * (((n / E + 1) * Q : ℕ) : ℝ) := by exact_mod_cast h4
      _ ≤ _ := by gcongr
  · rw [Real.rpow_one]; push_cast; linarith

/-- The period `⌊√n⌋ + 1` is one of those for `a = 1/2`. -/
theorem rootPer_between (n : ℕ) : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (Nat.sqrt n + 1 : ℕ) ∧
    ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) + 1 := by
  rw [← Real.sqrt_eq_rpow]
  constructor
  · refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
    have : n + 1 ≤ (Nat.sqrt n + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt n
    exact_mod_cast this
  · have h1 : (Nat.sqrt n : ℝ) ≤ √(n : ℝ) := Real.nat_sqrt_le_real_sqrt
    have h2 : √(n : ℝ) ≤ √((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    push_cast; linarith

end RangeLIS.Corridor.Wrap
