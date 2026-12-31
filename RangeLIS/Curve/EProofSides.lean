import RangeLIS.Curve.EStatements

/-!
# E3, E4: the numbers of a plan

**Paper:** `lem:right`, `sec:left`.

`Fact`: what the powers give for the numbers `S`, `E`, `J`, `Ep`, `q` of a `Plan`, for one `n`; `x` is the exponent of the query.  **`facts_left`** (E4), **`facts_right`**, **`facts_wide`** (E3).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Rates

open DynLIS.CubeOuter (lg)

/-- The numbers of the plan `P` at `n`, for the logarithmic factor `M`. -/
structure Fact (P : Plan) (x C : ℝ) (M n : ℕ) : Prop where
  S1 : 1 ≤ P.S n
  J1 : 1 ≤ P.J n
  E1 : 1 ≤ P.E M n
  room : P.E M n ≤ P.S n * sR P.α n
  full : n ≤ 4 * M * (P.S n * P.E M n)
  epoch : ((P.S n * P.E M n : ℕ) : ℝ) ≤ C * n
  S : (P.S n : ℝ) ≤ C * (n : ℝ) ^ (P.α : ℝ)
  q : (P.q n : ℝ) ≤ C * (n : ℝ) ^ x
  piv : ((P.S n / P.J n : ℕ) : ℝ) ≤ C * (n : ℝ) ^ x
  ep : ((P.Ep n * sR P.α n : ℕ) : ℝ) ≤ C * (n : ℝ) ^ x

variable {f g : ℕ → ℝ} {e x : ℝ}

/-- `f ≍ n^e` and `e ≤ x`: `f ≤ C n^x`. -/
theorem Pw.up (h : Pw f e) (hx : e ≤ x) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → f n ≤ C * (n : ℝ) ^ x := by
  obtain ⟨C, h0, h1⟩ := h.le (Pw.self x) hx
  refine ⟨C + 1, by linarith, fun n hn => (h1 n hn).trans ?_⟩
  have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) x
  exact mul_le_mul_of_nonneg_right (by linarith) this

/-- `f ≪ g` gives `f ≤ C g`. -/
theorem Ll.le (h : Ll f g) (hg : ∀ n, 1 ≤ n → 0 ≤ g n) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → f n ≤ C * g n := by
  obtain ⟨γ, C, h0, h1⟩ := h
  refine ⟨|C| + 1, by have := abs_nonneg C; linarith, fun n hn => (h1 n hn).trans (mul_le_mul_of_nonneg_right ?_ (hg n hn))⟩
  have a1 : (n : ℝ) ^ (-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
  have a0 := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (-γ)
  calc C * (n : ℝ) ^ (-γ) ≤ |C| * (n : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_right (le_abs_self C) a0
    _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left a1 (abs_nonneg C)
    _ ≤ _ := by linarith

theorem up_const {C C' y : ℝ} (h : C ≤ C') (hy : 0 ≤ y) {z : ℝ} (hz : z ≤ C * y) : z ≤ C' * y := hz.trans (mul_le_mul_of_nonneg_right h hy)

/-- What does not depend on the side, for `E = S R`. -/
theorem fact_base {α : ℝ} (h0 : 0 < α) (h2 : α < 1 / 2) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ((sS α n * (sS α n * sR α n) : ℕ) : ℝ) ≤ C * n ∧ (sS α n : ℝ) ≤ C * (n : ℝ) ^ α := by
  obtain ⟨C₁, a1, b1⟩ := (((S_pow h0.le).mul ((S_pow h0.le).mul (R_pow h0.le h2.le))).congr (b := 1) (by ring) fun _ => rfl).up le_rfl
  obtain ⟨C₂, a2, b2⟩ := (S_pow h0.le).up le_rfl
  refine ⟨max C₁ C₂, le_max_of_le_left a1, fun n hn => ⟨?_, up_const (le_max_right _ _) (by positivity) (b2 n hn)⟩⟩
  have := up_const (le_max_left C₁ C₂) (by positivity) (b1 n hn)
  rw [Real.rpow_one] at this
  push_cast; exact this

theorem full_base {α : ℝ} {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) : n ≤ 4 * M * (sS α n * (sS α n * sR α n)) := by
  calc n ≤ sS α n ^ 2 * sR α n := n_le hn
    _ = 1 * (sS α n * (sS α n * sR α n)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- **LEFT.** -/
theorem facts_left {P : Plan} (hP : P.side = .left) (hO : P.Ok) (h1 : (P.α : ℝ) ≤ x) (h2 : (1 - 2 * (P.α : ℝ)) * (1 + 3 * P.s + 3 * (P.s : ℝ) ^ 2 / 100) ≤ x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ M n : ℕ, 1 ≤ M → 1 ≤ n → Fact P x C M n := by
  unfold Plan.Ok at hO; rw [hP] at hO
  obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩, p5⟩ := hO
  have q1 : (0 : ℝ) < P.α := by exact_mod_cast p1
  have q2 : (P.α : ℝ) ≤ 1 / 3 := by have : ((P.α : ℚ) : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := by exact_mod_cast p2
                                    push_cast at this; exact this
  have q3 : (0 : ℝ) < P.s := by exact_mod_cast p3
  have q4 : (P.s : ℝ) ≤ 1 / 10 := by have : ((P.s : ℚ) : ℝ) ≤ ((1 / 10 : ℚ) : ℝ) := by exact_mod_cast p4
                                     push_cast at this; exact this
  obtain ⟨C₁, a1, b1⟩ := fact_base q1 (show (P.α : ℝ) < 1 / 2 by linarith)
  obtain ⟨-, -, hE⟩ := left_powers q1 q2 q3 q4 p5
  obtain ⟨C₂, a2, b2⟩ := hE.up h2
  obtain ⟨C₃, a3, b3⟩ := (S_pow q1.le).up h1
  refine ⟨max C₁ (max C₂ C₃), le_max_of_le_left a1, fun M n hM hn => ?_⟩
  have n0 : (0 : ℝ) ≤ (n : ℝ) ^ x := by positivity
  have eE : P.E M n = sS P.α n * sR P.α n := by unfold Plan.E; rw [hP]
  have eJ : P.J n = sJ P.α P.s 0 n := by unfold Plan.J; rw [hP]
  have eq : P.q n = sS P.α n := by unfold Plan.q; rw [hP]
  have eEp : P.Ep n = sF P.α P.s n ^ 3 * sJ P.α P.s 0 n := by unfold Plan.Ep; rw [hP]
  have hS : (sS P.α n : ℝ) ≤ max C₁ (max C₂ C₃) * (n : ℝ) ^ x := up_const ((le_max_right _ _).trans (le_max_right _ _)) n0 (b3 n hn)
  refine ⟨one_le_S hn, by rw [eJ]; exact one_le_J hn 0, by rw [eE]; exact Nat.mul_pos (one_le_S hn) (one_le_R hn), by rw [eE]; exact le_rfl, by rw [eE]; exact full_base hM hn,
    by rw [eE]; exact up_const (le_max_left _ _) (by positivity) (b1 n hn).1, up_const (le_max_left _ _) (by positivity) (b1 n hn).2, by rw [eq]; exact hS, ?_, ?_⟩
  · refine le_trans ?_ hS
    exact_mod_cast Nat.div_le_self _ _
  · rw [eEp]; push_cast
    exact up_const ((le_max_left _ _).trans (le_max_right _ _)) n0 (b2 n hn)

/-- **RIGHT**, `1/3 < α < 1/2`. -/
theorem facts_right {P : Plan} (hP : P.side = .right) (hO : P.Ok) (h1 : (1 - (P.α : ℝ)) / 2 ≤ x) : ∃ C : ℝ, 1 ≤ C ∧ ∀ M n : ℕ, 1 ≤ M → 1 ≤ n → Fact P x C M n := by
  unfold Plan.Ok at hO; rw [hP] at hO
  obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩, p5⟩ := hO
  have q1 : 1 / 3 < (P.α : ℝ) := by have : ((1 / 3 : ℚ) : ℝ) < ((P.α : ℚ) : ℝ) := by exact_mod_cast p1
                                    push_cast at this; exact this
  have q2 : (P.α : ℝ) < 1 / 2 := by have : ((P.α : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast p2
                                    push_cast at this; exact this
  have q3 : (0 : ℝ) < P.s := by exact_mod_cast p3
  have q4 : (P.s : ℝ) ≤ 1 / 10 := by have : ((P.s : ℚ) : ℝ) ≤ ((1 / 10 : ℚ) : ℝ) := by exact_mod_cast p4
                                     push_cast at this; exact this
  obtain ⟨C₁, a1, b1⟩ := fact_base (show (0 : ℝ) < P.α by linarith) q2
  obtain ⟨-, r1, -, r2, r3, -, r4⟩ := right_powers q1 q2 q3 q4 p5
  obtain ⟨C₂, a2, b2⟩ := r2.up h1
  obtain ⟨C₃, a3, b3⟩ := r3.up h1
  obtain ⟨C₄, a4, b4⟩ := (r4.ceil (by linarith)).up h1
  obtain ⟨C₅, a5, b5⟩ := r1.le fun _ _ => Nat.cast_nonneg _
  refine ⟨max C₁ (max ((1 + C₅) * C₂) (max C₃ C₄)), le_max_of_le_left a1, fun M n hM hn => ?_⟩
  have n0 : (0 : ℝ) ≤ (n : ℝ) ^ x := by positivity
  have eE : P.E M n = sS P.α n * sR P.α n := by unfold Plan.E; rw [hP]
  have eJ : P.J n = sJs P.α n := by unfold Plan.J; rw [hP]
  have eq : P.q n = ⌈√((n : ℝ) / sS P.α n)⌉₊ := by unfold Plan.q; rw [hP]
  have eEp : P.Ep n = sJs P.α n + sF P.α P.s n ^ 3 * sJ P.α P.s 0 n := by unfold Plan.Ep; rw [hP]
  have hJ1 : 1 ≤ sJs P.α n := by exact_mod_cast (Js_pow q1 q2).pos hn
  refine ⟨one_le_S hn, by rw [eJ]; exact hJ1, by rw [eE]; exact Nat.mul_pos (one_le_S hn) (one_le_R hn), by rw [eE]; exact le_rfl, by rw [eE]; exact full_base hM hn,
    by rw [eE]; exact up_const (le_max_left _ _) (by positivity) (b1 n hn).1, up_const (le_max_left _ _) (by positivity) (b1 n hn).2, ?_, ?_, ?_⟩
  · rw [eq]; exact up_const ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) n0 (b4 n hn)
  · rw [eJ]
    exact Nat.cast_div_le.trans (up_const ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) n0 (b3 n hn))
  · rw [eEp]; push_cast
    refine up_const ((le_max_left _ _).trans (le_max_right _ _)) n0 ?_
    have c1 := b5 n hn
    have c2 := b2 n hn
    have r0 : (0 : ℝ) ≤ sR P.α n := Nat.cast_nonneg _
    calc _ ≤ ((sJs P.α n : ℝ) + C₅ * sJs P.α n) * sR P.α n := mul_le_mul_of_nonneg_right (by linarith) r0
      _ = (1 + C₅) * ((sJs P.α n : ℝ) * sR P.α n) := by ring
      _ ≤ (1 + C₅) * (C₂ * (n : ℝ) ^ x) := mul_le_mul_of_nonneg_left c2 (by linarith)
      _ = _ := by ring

/-- For `1/2 ≤ α` there is one record for each `S²`. -/
theorem R_wide {α : ℝ} (h : 1 / 2 ≤ α) {n : ℕ} (hn : 1 ≤ n) : sR α n = 1 := by
  refine le_antisymm (Nat.ceil_le.2 ?_) (one_le_R hn)
  have n0 := cast_pos' hn
  have s0 : (0 : ℝ) < sS α n := by exact_mod_cast one_le_S (α := α) hn
  rw [Nat.cast_one, div_le_one (by positivity)]
  calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (n : ℝ) ^ (α * 2) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    _ = ((n : ℝ) ^ α) ^ 2 := by rw [Real.rpow_mul n0.le]; norm_cast
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 2

/-- **RIGHT**, `1/2 ≤ α`. -/
theorem facts_wide {P : Plan} (hP : P.side = .wide) (hO : P.Ok) (h1 : (1 - (P.α : ℝ)) / 2 ≤ x) (h0 : 0 ≤ x) (c k : ℕ) (hc : 1 ≤ c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → Fact P x C (c * lg n ^ k) n := by
  unfold Plan.Ok at hO; rw [hP] at hO
  obtain ⟨p1, p2⟩ := hO
  have q1 : 1 / 2 ≤ (P.α : ℝ) := by have : ((1 / 2 : ℚ) : ℝ) ≤ ((P.α : ℚ) : ℝ) := by exact_mod_cast p1
                                    push_cast at this; exact this
  have q2 : (P.α : ℝ) ≤ 1 := by exact_mod_cast p2
  obtain ⟨n₀, hn₀, hw⟩ := wide_epoch q1 q2 c k hc
  have hS := S_pow (show (0 : ℝ) ≤ P.α by linarith)
  obtain ⟨C₁, a1, b1⟩ := hS.up le_rfl
  obtain ⟨C₂, a2, b2⟩ := ((sqrt_pow (Pw.id.div hS)).ceil (by linarith)).up h1
  refine ⟨max 3 (max C₁ C₂), le_max_of_le_left (by norm_num), n₀, hn₀, fun n hn => ?_⟩
  obtain ⟨w1, w2, w3⟩ := hw n hn
  have hn1 : 1 ≤ n := by omega
  have n0 : (0 : ℝ) ≤ (n : ℝ) ^ x := by positivity
  have n1 : (1 : ℝ) ≤ (n : ℝ) ^ x := Real.one_le_rpow (by exact_mod_cast hn1) h0
  have one : (1 : ℝ) ≤ max 3 (max C₁ C₂) * (n : ℝ) ^ x := by
    have : (1 : ℝ) ≤ max 3 (max C₁ C₂) := le_max_of_le_left (by norm_num)
    nlinarith
  have hS1 := one_le_S (α := (P.α : ℝ)) hn1
  have hR := R_wide q1 hn1
  have eE : P.E (c * lg n ^ k) n = min (sS P.α n / (c * lg n ^ k)) ⌈(n : ℝ) / sS P.α n⌉₊ := by unfold Plan.E; rw [hP]
  have eJ : P.J n = sS P.α n := by unfold Plan.J; rw [hP]
  have eq : P.q n = ⌈√((n : ℝ) / sS P.α n)⌉₊ := by unfold Plan.q; rw [hP]
  have eEp : P.Ep n = 1 := by unfold Plan.Ep; rw [hP]
  refine ⟨hS1, by rw [eJ]; exact hS1, by rw [eE]; exact w1, ?_, by rw [eE]; exact w2, ?_, up_const ((le_max_left _ _).trans (le_max_right _ _)) (by positivity) (b1 n hn1), ?_, ?_, ?_⟩
  · rw [eE, hR, mul_one]; exact (min_le_left _ _).trans (Nat.div_le_self _ _)
  · rw [eE]
    refine up_const (le_max_left _ _) (by positivity) (?_ : _ ≤ (3 : ℝ) * n)
    exact_mod_cast w3
  · rw [eq]; exact up_const ((le_max_right _ _).trans (le_max_right _ _)) n0 (b2 n hn1)
  · rw [eJ]
    have : P.S n / sS P.α n = 1 := Nat.div_self hS1
    rw [this, Nat.cast_one]; exact one
  · rw [eEp, hR, mul_one, Nat.cast_one]; exact one

end RangeLIS.Curve.Rates
