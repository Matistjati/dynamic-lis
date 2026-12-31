module

public import RangeLIS.LowerFinal.RDefs
public import RangeLIS.LowerFinal.Roots

/-!
# Budgets with rational parameters, and `asmRS` versus `asmR`

* `powQ_bounds`: `N^a ≤ ⌈N^a⌉ ≤ N^a + 1` for rational `a ≥ 0`.
* `budPreQ_ge/le`, `budRunQ_ge/le`: the budgets are at least `24×` the expectations and at most
  that plus one (with `⌈N^a⌉ ≤ N^a + 1`).
-/

@[expose] public section

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Rand

theorem rpow_rat_pow (r : ℚ) (hr : 0 ≤ r) (n : ℕ) :
    ((n : ℝ) ^ (r : ℝ)) ^ r.den = ((n ^ r.num.toNat : ℕ) : ℝ) := by
  have hnum : ((r.num.toNat : ℕ) : ℝ) = (r : ℝ) * r.den := by
    have h1 : (0 : ℤ) ≤ r.num := Rat.num_nonneg.2 hr
    have h2 : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg h1
    have h3 : (r : ℝ) * r.den = (r.num : ℝ) := by
      have := Rat.mul_den_eq_num r
      exact_mod_cast this
    rw [h3]; exact_mod_cast h2
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), ← hnum, Real.rpow_natCast]
  push_cast; rfl

theorem ceilRoot_bounds (q m : ℕ) (hq : 1 ≤ q) (x : ℝ) (hx0 : 0 ≤ x) (hxq : x ^ q = m) :
    x ≤ ceilRoot q m ∧ (ceilRoot q m : ℝ) ≤ x + 1 := by
  have hf := iroot_eq_floor q m hq x hx0 hxq
  have hq0 : q ≠ 0 := by omega
  unfold ceilRoot
  rw [hf]
  split_ifs with h
  · have e : ((⌊x⌋₊ : ℕ) : ℝ) ^ q = x ^ q := by rw [hxq]; exact_mod_cast h
    have e' : ((⌊x⌋₊ : ℕ) : ℝ) = x := (pow_left_inj₀ (Nat.cast_nonneg _) hx0 hq0).1 e
    rw [e']; constructor <;> linarith
  · have hne : ((⌊x⌋₊ : ℕ) : ℝ) ≠ x := by
      intro e
      apply h
      have : ((⌊x⌋₊ ^ q : ℕ) : ℝ) = m := by push_cast; rw [e, hxq]
      exact_mod_cast this
    have hlt : ((⌊x⌋₊ : ℕ) : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx0) hne
    have h1 := Nat.lt_floor_add_one x
    push_cast
    constructor <;> linarith

theorem powQ_bounds (N : ℕ) (a : ℚ) (ha : 0 ≤ a) :
    (N : ℝ) ^ (a : ℝ) ≤ powQ N a ∧ (powQ N a : ℝ) ≤ (N : ℝ) ^ (a : ℝ) + 1 :=
  ceilRoot_bounds _ _ a.den_pos _ (by positivity) (rpow_rat_pow a ha N)

section Bud

variable {cP : ℕ} {KP cU a b : ℚ}

theorem budPreQ_ge (N : ℕ) :
    24 * ((KP : ℝ) * (N : ℝ) ^ (cP : ℝ)) ≤ budPreQ cP KP N := by
  have h := Nat.le_ceil (24 * KP * (N : ℚ) ^ cP)
  rw [Real.rpow_natCast]
  have h' : ((24 * KP * (N : ℚ) ^ cP : ℚ) : ℝ) ≤ ((⌈24 * KP * (N : ℚ) ^ cP⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  unfold budPreQ; linarith

theorem budPreQ_le (hKP : 0 ≤ KP) (N : ℕ) :
    (budPreQ cP KP N : ℝ) ≤ 24 * ((KP : ℝ) * (N : ℝ) ^ (cP : ℝ)) + 1 := by
  have h := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ 24 * KP * (N : ℚ) ^ cP by positivity)
  rw [Real.rpow_natCast]
  have h' : ((⌈24 * KP * (N : ℚ) ^ cP⌉₊ : ℕ) : ℝ) < ((24 * KP * (N : ℚ) ^ cP + 1 : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  unfold budPreQ; linarith

theorem budRunQ_ge (hcU : 0 ≤ cU) (ha : 0 ≤ a) (hb : 0 ≤ b) (n N R C : ℕ) :
    24 * (((N : ℝ) + n * R) * ((cU : ℝ) * (N : ℝ) ^ (a : ℝ)) +
      ((N : ℝ) + n * C) * ((cU : ℝ) * (N : ℝ) ^ (b : ℝ))) ≤ budRunQ cU a b n N R C := by
  have h := Nat.le_ceil
    (24 * (((N : ℚ) + n * R) * (cU * powQ N a) + ((N : ℚ) + n * C) * (cU * powQ N b)))
  have h' : ((24 * (((N : ℚ) + n * R) * (cU * powQ N a) + ((N : ℚ) + n * C) * (cU * powQ N b)) : ℚ)
      : ℝ) ≤ (budRunQ cU a b n N R C : ℝ) := by unfold budRunQ; exact_mod_cast h
  push_cast at h'
  have pa := (powQ_bounds N a ha).1
  have pb := (powQ_bounds N b hb).1
  have hc : (0 : ℝ) ≤ cU := by exact_mod_cast hcU
  have h1 : (0 : ℝ) ≤ (N : ℝ) + n * R := by positivity
  have h2 : (0 : ℝ) ≤ (N : ℝ) + n * C := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pa hc) h1,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pb hc) h2]

theorem budRunQ_le (hcU : 0 ≤ cU) (ha : 0 ≤ a) (hb : 0 ≤ b) (n N R C : ℕ) :
    (budRunQ cU a b n N R C : ℝ) ≤ 24 * (((N : ℝ) + n * R) * ((cU : ℝ) * ((N : ℝ) ^ (a : ℝ) + 1)) +
      ((N : ℝ) + n * C) * ((cU : ℝ) * ((N : ℝ) ^ (b : ℝ) + 1))) + 1 := by
  have h := Nat.ceil_lt_add_one (show (0 : ℚ) ≤
    24 * (((N : ℚ) + n * R) * (cU * powQ N a) + ((N : ℚ) + n * C) * (cU * powQ N b)) by positivity)
  have h' : (budRunQ cU a b n N R C : ℝ) <
      ((24 * (((N : ℚ) + n * R) * (cU * powQ N a) + ((N : ℚ) + n * C) * (cU * powQ N b)) + 1 : ℚ)
      : ℝ) := by unfold budRunQ; exact_mod_cast h
  push_cast at h'
  have pa := (powQ_bounds N a ha).2
  have pb := (powQ_bounds N b hb).2
  have hc : (0 : ℝ) ≤ cU := by exact_mod_cast hcU
  have h1 : (0 : ℝ) ≤ (N : ℝ) + n * R := by positivity
  have h2 : (0 : ℝ) ≤ (N : ℝ) + n * C := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pa hc) h1,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pb hc) h2]

end Bud

end RangeLIS.Lower.Final
