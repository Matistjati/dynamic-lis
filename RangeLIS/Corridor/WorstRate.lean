module

public import RangeLIS.Corridor.Worst
public import RangeLIS.Corridor.WrapRate

/-!
# The worst-case variant with `Φ = Phi c`: the trade-off and the exponents

`phiS_val`, `phiS_cost`: the structure computes `Phi c n` itself. `tradeoff`: `Worst.good` with every constant inside `Phi (c + 4)`. `exponents`:
with a period between `(n + 1)^a` and `(n + 1)^a + 1`, a query takes `(n + 1)^(a + ε)` steps and **every** assignment `(n + 1)^(1 − a + ε)`, with
one constant for all `a` in `[0, 1]`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Worst

open Steps Wrap

variable {S : SnapAlg} {c : ℕ}

/-! ### The factor `Phi c n` -/

theorem pow2S_spec : ∀ k : ℕ, (pow2S k).val = 2 ^ k ∧ (pow2S k).cost = k + 1
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := pow2S_spec k
    simp only [pow2S, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1, h2, pow_succ]
    exact ⟨Nat.mul_comm _ _, by omega⟩

theorem phiS_val (c n : ℕ) : (phiS c n).val = Phi c n := by
  simp only [phiS, val_bind, (SqrtAlg.log2S_spec _).1, SqrtAlg.rootS_val, (pow2S_spec _).1]; rfl

theorem phiS_cost (hc : 2 ≤ c) (n : ℕ) : (phiS c n).cost ≤ (n + 1) * (2 * Phi c n + 10) := by
  have h1 := SqrtAlg.rootS_cost (lg n * lg (lg n))
  -- the root is found in `2 √` steps
  have h2 : Nat.log 2 (lg n * lg (lg n) + 1) ≤ 2 * rt n := by
    have h3 : lg n * lg (lg n) + 1 ≤ (rt n + 1) * (rt n + 1) := Nat.lt_succ_sqrt _
    have h4 : (rt n + 1) * (rt n + 1) ≤ 2 ^ (2 * rt n) := by
      rw [Nat.mul_comm 2, pow_mul, sq]
      exact Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self
    calc _ ≤ Nat.log 2 (2 ^ (2 * rt n)) := Nat.log_mono_right (h3.trans h4)
      _ = _ := Nat.log_pow (by norm_num) _
  have h5 : Nat.log 2 (n + 2) < n + 2 := Nat.log_lt_self 2 (by omega)
  have h6 : Nat.log 2 (lg n + 2) < lg n + 2 := Nat.log_lt_self 2 (by omega)
  have h7 := lg_le n
  have h8 : c * rt n < Phi c n := Nat.lt_two_pow_self
  have h9 : 2 * rt n ≤ c * rt n := Nat.mul_le_mul_right _ hc
  have e : (phiS c n).cost = 1 + ((Nat.log 2 (n + 2) + 1) + ((Nat.log 2 (lg n + 2) + 1) +
      ((SqrtAlg.rootS (lg n * lg (lg n))).cost + (c * rt n + 1)))) := by
    simp only [phiS, cost_bind, cost_tick, (SqrtAlg.log2S_spec _).1, (SqrtAlg.log2S_spec _).2, SqrtAlg.rootS_val, (pow2S_spec _).2]; rfl
  have h10 : 2 * Phi c n + 10 + n * 10 ≤ (n + 1) * (2 * Phi c n + 10) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) _
  omega

/-! ### The trade-off -/

/-- `Worst.good` for `Phi c`, with the constants absorbed. -/
theorem tradeoff (hS : S.Good (Phi c)) (hc : 2 ≤ c) {per : ℕ → Steps ℕ} (a₀ : Arr) {n E : ℕ} (hn : a₀.length = n) (hE : 1 ≤ E)
    (hp : (per n).val = E) (hp' : (per n).cost ≤ 3 * (n + 1)) (ops : List (ℕ × Option ℤ)) :
    (∀ l r, (query S (run S per (phiS c) a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
      (query S (run S per (phiS c) a₀ ops) l r).cost ≤ (1 + changed E n ops) * Phi (c + 4) n) ∧
    changed E n ops < 2 * E ∧
    (build S per (phiS c) a₀).cost ≤ (n + 1) * Phi (c + 4) n ∧
    (∀ x v, (assign S (run S per (phiS c) a₀ ops) x v).cost ≤ (n / E + 1) * Phi (c + 4) n) ∧
    memory S per (phiS c) a₀ ops ≤ (n + E + 1) * Phi (c + 4) n := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := good hS a₀ hn hE hp hp' (phiS_val c n) (phiS_cost hc n) ops
  have h6 : 4 ≤ Phi c n := by
    have h8 : 2 ^ 2 ≤ 2 ^ (2 * rt n) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right 2 (one_le_rt n))
    exact h8.trans (phi_mono hc n)
  have h7 : 16 * Phi c n ≤ Phi (c + 4) n := const_mul_phi (by norm_num) c n
  exact ⟨fun l r => ⟨(h1 l r).1, (h1 l r).2.trans (Nat.mul_le_mul_left _ (by omega))⟩, h2,
    h3.trans (Nat.mul_le_mul_left _ (by omega)), fun x v => (h4 x v).trans (Nat.mul_le_mul_left _ (by omega)),
    h5.trans (Nat.mul_le_mul_left _ (by omega))⟩

/-- **The exponents** `a` for a query and `1 − a` for every assignment, `0 ≤ a ≤ 1`. The constant does not depend on `a`. -/
theorem exponents (hS : S.Good (Phi c)) (hc : 2 ≤ c) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
    ∀ (per : ℕ → Steps ℕ) (a₀ : Arr) (n E : ℕ), a₀.length = n → (per n).val = E → (per n).cost ≤ 3 * (n + 1) →
      ((n : ℝ) + 1) ^ a ≤ E → (E : ℝ) ≤ ((n : ℝ) + 1) ^ a + 1 →
      ((build S per (phiS c) a₀).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε) ∧
      ∀ ops : List (ℕ × Option ℤ),
        (∀ l r, (query S (run S per (phiS c) a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
          ((query S (run S per (phiS c) a₀ ops) l r).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (a + ε)) ∧
        (∀ x v, ((assign S (run S per (phiS c) a₀ ops) x v).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 - a + ε)) ∧
        (memory S per (phiS c) a₀ ops : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε) := by
  obtain ⟨K, hK, h⟩ := phi_subpoly (c + 4) hε
  refine ⟨4 * K, fun a ha ha1 per a₀ n E hn hp hp' hE1 hE2 => ?_⟩
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hna : 1 ≤ ((n : ℝ) + 1) ^ a := Real.one_le_rpow hN ha
  have hE : 1 ≤ E := by exact_mod_cast hna.trans hE1
  have hΦ := h n
  have hG := fun ops => tradeoff hS hc a₀ hn hE hp hp' ops
  generalize Phi (c + 4) n = Q at hΦ hG
  -- a bound of the form `x · Q` with `x ≤ 4 (n + 1)^b`
  have key : ∀ (x m : ℕ) (b : ℝ), m ≤ x * Q → (x : ℝ) ≤ 4 * ((n : ℝ) + 1) ^ b → (m : ℝ) ≤ 4 * K * ((n : ℝ) + 1) ^ (b + ε) := by
    intro x m b h1 h2
    calc (m : ℝ) ≤ x * Q := by exact_mod_cast h1
      _ ≤ 4 * ((n : ℝ) + 1) ^ b * (K * ((n : ℝ) + 1) ^ ε) := by gcongr
      _ = _ := by rw [Real.rpow_add hN0]; ring
  have hone : ((n + 1 : ℕ) : ℝ) ≤ 4 * ((n : ℝ) + 1) ^ (1 : ℝ) := by rw [Real.rpow_one]; push_cast; linarith
  have hEN : ((n : ℝ) + 1) ^ a ≤ (n : ℝ) + 1 := (Real.rpow_le_rpow_of_exponent_le hN ha1).trans_eq (Real.rpow_one _)
  refine ⟨key _ _ _ (hG []).2.2.1 hone, fun ops => ?_⟩
  obtain ⟨h1, h2, -, h4, h5⟩ := hG ops
  refine ⟨fun l r => ⟨(h1 l r).1, key (2 * E) _ _ ((h1 l r).2.trans (Nat.mul_le_mul_right _ (by omega))) (by push_cast; linarith)⟩,
    fun x v => key _ _ _ (h4 x v) ?_, key _ _ _ h5 ?_⟩
  · have h8 : ((n / E : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ (1 - a) := by
      rw [Real.rpow_sub hN0, Real.rpow_one]
      exact Nat.cast_div_le.trans (div_le_div₀ hN0.le (by linarith) (by linarith) hE1)
    have h9 : 1 ≤ ((n : ℝ) + 1) ^ (1 - a) := Real.one_le_rpow hN (by linarith)
    push_cast at h8 ⊢; linarith
  · rw [Real.rpow_one]; push_cast; linarith

end RangeLIS.Corridor.Worst
