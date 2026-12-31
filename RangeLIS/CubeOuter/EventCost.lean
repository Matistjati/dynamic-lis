module

public import RangeLIS.CubeOuter.EventBoth
public import RangeLIS.CubeOuter.EventWalk
public import RangeLIS.CubeBlock.StoreUnit

/-!
# The steps of a local event are within the bound of `BlockEvent`

`total` adds up the steps of all stages of `eventS`; `total_le` bounds it by `P.unit n κ · (κ + 1) · (R + 1)² · (c + 1) · (T + M / T)`. With `u`
one unit that is at least every price that occurs and `10 lg n + 10`, `k = κ + 1`, `r = R + 1`, `e = c + 1`, `Z = T + M / T`: a probe costs
`A = 6 u k r`, the windows of the point a constant times `u² k r e Z`, the bands `u² k² r Z`, and the walk has `5 u r e Z` steps of `93 u k² r`
each. Every term is a constant times `u² k² r² e Z`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O6

open CubeBlock.K3

/-- The bound for one probe, one reading of a second half, one reading of a report. -/
def probeCost (Q : Price) (n κ R : ℕ) : ℕ := 6 * (Q.unit n κ * (R + 1))

/-- All stages: windows, short windows, bands, walk, ends. -/
def total (P₂ P₃ P₄ : Price) (M R T c n κ A : ℕ) : ℕ :=
  bothCost P₂ P₃ P₄ M R T n κ (4 * (c + 1) * (T + M / T)) + 2 * (3 * lg M + 1) +
    ((2 * (P₄.unit n 0 * T * (κ * (A + 2) + 2 * A + 3) + 2) + 1) + (fuelOf T M R c * (stepCost κ A 2 + 1) + 1)) + (2 * (κ * (2 * A + 3)) + 1)

theorem fuel_le {T M R c L : ℕ} (hT : 1 ≤ T) (hL : Nat.log 2 M + 1 ≤ L) :
    fuelOf T M R c ≤ 2 * ((R + 1) * (c + 1) * L * (T + M / T)) + 3 := by
  have h₄ : M < T * (M / T + 1) := by have := Nat.lt_mul_div_succ M hT; simpa using this
  have : c * (2 * M * (Nat.log 2 M + 1)) / T ≤ 2 * c * L * (M / T + 1) := by
    refine Nat.div_le_of_le_mul ?_
    calc c * (2 * M * (Nat.log 2 M + 1)) ≤ c * (2 * (T * (M / T + 1)) * L) := by gcongr
      _ = _ := by ring
  unfold fuelOf
  calc R * (c * (2 * M * (Nat.log 2 M + 1)) / T) + 3 ≤ (R + 1) * (2 * (c + 1) * L * (T + M / T)) + 3 := by
        have h : M / T + 1 ≤ T + M / T := by rw [Nat.add_comm]; exact Nat.add_le_add_right hT _
        have h' : 2 * c * L ≤ 2 * (c + 1) * L := by gcongr; omega
        exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_succ R) (this.trans (Nat.mul_le_mul h' h))) 3
    _ = _ := by ring

/-- A smaller product. -/
theorem prod_le {u k r e Z : ℕ} (hu : 1 ≤ u) (hk : 1 ≤ k) (hr : 1 ≤ r) (he : 1 ≤ e) (hZ : 1 ≤ Z) {a b c d f : ℕ} (ha : a ≤ 2) (hb : b ≤ 2)
    (hc : c ≤ 2) (hd : d ≤ 1) (hf : f ≤ 1) : u ^ a * k ^ b * r ^ c * e ^ d * Z ^ f ≤ u ^ 2 * k ^ 2 * r ^ 2 * e * Z := by
  have := Nat.pow_le_pow_right hu ha
  have := Nat.pow_le_pow_right hk hb
  have := Nat.pow_le_pow_right hr hc
  have h₁ := Nat.pow_le_pow_right he hd
  have h₂ := Nat.pow_le_pow_right hZ hf
  rw [pow_one] at h₁ h₂
  gcongr

theorem both_le {p₂ p₃ p₄ L u k R e T Z : ℕ} (h₂ : p₂ ≤ u) (h₃ : p₃ ≤ u * k) (h₄ : p₄ ≤ u * k) (hL : 10 * L + 10 ≤ u) (hk : 1 ≤ k) (he : 1 ≤ e)
    (hT : 1 ≤ T) (hZ : T ≤ Z) :
    1 + p₂ + (3 * L + 1) + (((p₃ * (T + 1) + 1) * R + p₄ * (T + 1) + 2 + 1) * (3 * L) + 1) +
      (((p₃ * (4 * e * Z) + 4) * R + p₄ * (T + 2) + 5 + 1) * (3 * L) + 1) + 3 * (3 * L + 1) + 2 * (3 * L * (p₂ + 1) + 1) + 2 * (3 * L + 1) ≤
        60 * (u ^ 2 * k ^ 2 * (R + 1) ^ 2 * e * Z) := by
  have hu : 1 ≤ u := by omega
  have hZ' : 1 ≤ Z := hT.trans hZ
  set r := R + 1 with hr
  have r1 : 1 ≤ r := by omega
  have Rr : R ≤ r := by omega
  have p := fun {a b c d f : ℕ} => prod_le hu hk r1 he hZ' (a := a) (b := b) (c := c) (d := d) (f := f)
  -- one window
  have w₁ : (p₃ * (T + 1) + 1) * R + p₄ * (T + 1) + 2 + 1 ≤ 8 * (u * k * r * e * Z) := by
    have a : 1 ≤ u * k * Z := Nat.mul_pos (Nat.mul_pos hu hk) hZ'
    have b : 1 ≤ u * k * r * Z := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu hk) r1) hZ'
    have c : u * k * (2 * Z) ≤ u * k * (2 * Z) * r := Nat.le_mul_of_pos_right _ r1
    have d₁ : (p₃ * (T + 1) + 1) * R ≤ (u * k * (2 * Z) + u * k * Z) * r := by gcongr; omega
    have d₂ : p₄ * (T + 1) ≤ u * k * (2 * Z) := by gcongr; omega
    calc _ ≤ (u * k * (2 * Z) + u * k * Z) * r + u * k * (2 * Z) * r + 3 * (u * k * r * Z) := by omega
      _ = 8 * (u * k * r * 1 * Z) := by ring
      _ ≤ _ := by gcongr 8 * (u * k * r * ?_ * Z)
  have w₂ : (p₃ * (4 * e * Z) + 4) * R + p₄ * (T + 2) + 5 + 1 ≤ 17 * (u * k * r * e * Z) := by
    have a : 1 ≤ u * k * e * Z := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu hk) he) hZ'
    have b : 1 ≤ u * k * r * e * Z := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu hk) r1) he) hZ'
    calc _ ≤ (u * k * (4 * e * Z) + 4 * (u * k * e * Z)) * r + u * k * (3 * Z) * (r * e) + 6 * (u * k * r * e * Z) := by
          have c : u * k * (3 * Z) ≤ u * k * (3 * Z) * (r * e) := Nat.le_mul_of_pos_right _ (Nat.mul_pos r1 he)
          have d : p₄ * (T + 2) ≤ u * k * (3 * Z) := by gcongr; omega
          have e' : (p₃ * (4 * e * Z) + 4) * R ≤ (u * k * (4 * e * Z) + 4 * (u * k * e * Z)) * r := by gcongr; omega
          omega
      _ = _ := by ring
  have hL' : 3 * L ≤ u := by omega
  have v₁ := Nat.mul_le_mul w₁ hL'
  have v₂ := Nat.mul_le_mul w₂ hL'
  have v₃ : 3 * L * (p₂ + 1) ≤ u * (2 * u) := by gcongr; omega
  have m₁ := p (a := 2) (b := 1) (c := 1) (d := 1) (f := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have m₂ := p (a := 2) (b := 0) (c := 0) (d := 0) (f := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
  have m₃ := p (a := 1) (b := 0) (c := 0) (d := 0) (f := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [pow_zero, pow_one, mul_one] at m₁ m₂ m₃
  have e₁ : 8 * (u * k * r * e * Z) * u = 8 * (u ^ 2 * k * r * e * Z) := by ring
  have e₂ : 17 * (u * k * r * e * Z) * u = 17 * (u ^ 2 * k * r * e * Z) := by ring
  have e₃ : u * (2 * u) = 2 * u ^ 2 := by ring
  rw [e₁] at v₁
  rw [e₂] at v₂
  rw [e₃] at v₃
  generalize u ^ 2 * k ^ 2 * r ^ 2 * e * Z = W at *
  omega

theorem search_le {b L u k κ R e T Z A fuel : ℕ} (hb : b ≤ u) (hL : 10 * L + 10 ≤ u) (hk : k = κ + 1) (he : 1 ≤ e) (hT : 1 ≤ T) (hZ : T ≤ Z)
    (hA : A = 6 * (u * k * (R + 1))) (hf : fuel ≤ 2 * ((R + 1) * e * L * Z) + 3) :
    ((2 * (b * T * (κ * (A + 2) + 2 * A + 3) + 2) + 1) + (fuel * (stepCost κ A 2 + 1) + 1)) + (2 * (κ * (2 * A + 3)) + 1) ≤
      900 * (u ^ 2 * k ^ 2 * (R + 1) ^ 2 * e * Z) := by
  have hu : 1 ≤ u := by omega
  have hZ' : 1 ≤ Z := hT.trans hZ
  have k1 : 1 ≤ k := by omega
  have κk : κ ≤ k := by omega
  set r := R + 1 with hr
  have r1 : 1 ≤ r := by omega
  have p := fun {a b c d f : ℕ} => prod_le hu k1 r1 he hZ' (a := a) (b := b) (c := c) (d := d) (f := f)
  set x := u * k ^ 2 * r with hx
  have x1 : 1 ≤ x := Nat.mul_pos (Nat.mul_pos hu (Nat.pow_pos k1)) r1
  have kA : k * A = 6 * x := by rw [hA, hx]; ring
  have Ax : A ≤ 6 * x := by rw [← kA]; exact Nat.le_mul_of_pos_left _ k1
  have kx : k ≤ x := by
    calc k = 1 * (k * 1) * 1 := by ring
      _ ≤ u * (k * k) * r := by gcongr
      _ = x := by rw [hx]; ring
  have kk : k * k ≤ x := by
    calc k * k = 1 * (k * k) * 1 := by ring
      _ ≤ u * (k * k) * r := by gcongr
      _ = x := by rw [hx]; ring
  have κA : κ * A ≤ 6 * x := by rw [← kA]; gcongr
  have κκ : κ * κ ≤ x := le_trans (by gcongr) kk
  have t₁ : κ * (A + 2) + 2 * A + 3 ≤ 23 * x := by rw [mul_add]; omega
  have t₂ : stepCost κ A 2 + 1 ≤ 93 * x := by
    have : stepCost κ A 2 + 1 = 8 * A + 2 * (κ * A) + 2 * (κ * κ) + 8 * κ + 14 := by unfold stepCost; ring
    omega
  have t₃ : κ * (2 * A + 3) ≤ 15 * x := by
    have : κ * (2 * A + 3) = 2 * (κ * A) + 3 * κ := by ring
    omega
  have f₁ : fuel ≤ 5 * (r * e * u * Z) := by
    have a : r * e * L * Z ≤ r * e * u * Z := by gcongr; omega
    have b : 1 ≤ r * e * u * Z := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos r1 he) hu) hZ'
    omega
  have s₁ : b * T * (κ * (A + 2) + 2 * A + 3) ≤ u * Z * (23 * x) := by gcongr
  have s₂ : fuel * (stepCost κ A 2 + 1) ≤ 5 * (r * e * u * Z) * (93 * x) := by gcongr
  have m₁ := p (a := 2) (b := 2) (c := 1) (d := 0) (f := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have m₂ := p (a := 1) (b := 2) (c := 1) (d := 0) (f := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [pow_zero, pow_one, mul_one] at m₁ m₂
  have e₁ : u * Z * (23 * x) = 23 * (u ^ 2 * k ^ 2 * r * Z) := by rw [hx]; ring
  have e₂ : 5 * (r * e * u * Z) * (93 * x) = 465 * (u ^ 2 * k ^ 2 * r ^ 2 * e * Z) := by rw [hx]; ring
  rw [e₁] at s₁
  rw [e₂] at s₂
  rw [← hx] at m₂
  generalize u ^ 2 * k ^ 2 * r ^ 2 * e * Z = W at *
  omega

/-- **The bound.** `Q` is the unit for one probe. -/
def total_le (P₁ P₂ P₃ P₄ : Price) : Σ' P : Price, {Q : Price //
    (∀ n κ, P₁.unit n κ + P₂.unit n κ + P₃.unit n κ + P₄.unit n κ + (10 * lg n + 10) ≤ Q.unit n κ) ∧
    ∀ M R T c n κ, 1 ≤ T → M ≤ n →
      total P₂ P₃ P₄ M R T c n κ (probeCost Q n κ R) ≤ P.unit n κ * (κ + 1) * (R + 1) ^ 2 * (c + 1) * (T + M / T)} := by
  obtain ⟨Q, hQ⟩ : Cheap fun n κ => P₁.unit n κ + P₂.unit n κ + P₃.unit n κ + P₄.unit n κ + (10 * lg n + 10) := by cheap
  obtain ⟨P, hP⟩ : Cheap fun n κ => 960 * Q.unit n 0 * Q.unit n κ := by cheap
  refine ⟨P, Q, hQ, fun M R T c n κ hT hM => ?_⟩
  beta_reduce at hQ hP
  have q0 := hQ n 0
  have mM := unit_mono_left P₂ 0 hM
  have lM := lg_mono hM
  have ue := fun P : Price => unit_eq P n κ
  have up {P : Price} (h : P.unit n 0 ≤ Q.unit n 0) : P.unit n κ ≤ Q.unit n 0 * (κ + 1) := by rw [ue]; gcongr
  have log : Nat.log 2 M + 1 ≤ lg M := by unfold lg; exact Nat.succ_le_succ (Nat.log_mono_right (by omega))
  have a := both_le (p₂ := P₂.unit M 0) (L := lg M) (R := R) (e := c + 1) (T := T) (Z := T + M / T) (by omega) (up (by omega : P₃.unit n 0 ≤ _))
    (up (by omega : P₄.unit n 0 ≤ _)) (by omega) (by omega) (by omega) hT (Nat.le_add_right _ _)
  have b := search_le (b := P₄.unit n 0) (L := lg M) (u := Q.unit n 0) (k := κ + 1) (κ := κ) (R := R) (e := c + 1) (T := T) (Z := T + M / T)
    (by omega) (by omega) rfl (by omega) hT (Nat.le_add_right _ _) (A := probeCost Q n κ R) (by rw [probeCost, ue]) (fuel_le hT log)
  have c' := Nat.mul_le_mul_right ((κ + 1) * (R + 1) ^ 2 * (c + 1) * (T + M / T)) (hP n κ)
  rw [ue Q] at c'
  unfold total bothCost
  calc _ ≤ 960 * (Q.unit n 0 ^ 2 * (κ + 1) ^ 2 * (R + 1) ^ 2 * (c + 1) * (T + M / T)) := by omega
    _ = 960 * Q.unit n 0 * (Q.unit n 0 * (κ + 1)) * ((κ + 1) * (R + 1) ^ 2 * (c + 1) * (T + M / T)) := by ring
    _ ≤ _ := c'
    _ = _ := by ring

end DynLIS.CubeOuter.O6
