import RangeLIS.Curve.EPow
import RangeLIS.Curve.PHigh

/-!
# E1: the parameters, (23a), and `Scale` at every level

**Paper:** `lem:query`, `lem:assignments`.

| text | here |
|---|---|
| D1, "`S = ⌈n^α⌉`, `R = ⌈n/S²⌉`, `t = α/(1-2α)`.  Thus `n ≍ S² R`, `S ≍ R^t`" | `sS`, `sR`, `tee`; `S_pow`, `R_pow`: `S ≍ n^α`, `R ≍ n^(1-2α)` |
| E1, "`F = ⌈R^(s²/100)⌉`, `d = ⌈1/s⌉ - 2`, `J_i = ⌈R^(3s - i s²/4)⌉`" | `sF`, `sd`, `sJ` |
| (23a) | `Gaps`; **`gaps`** for `0 < s ≤ 1/10`, `3s + s²/100 < t` |
| "The same powers imply `F³ J_0 R ≪ n`" | `query_space` |
| the numbers of D4 at every level `i < d` | **`scale_level`**: `High4.Scale` for all sufficiently large `n`, for every cell with `p > S²` |
| CENTER, RIGHT, LEFT | `ESides.lean` |

The numbers are real powers rounded up, as in the text; `s` and `α` may be any reals here.  For rational ones the program `EParams` computes them by integer comparisons.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Rates

open DynLIS.CubeOuter (lg)

noncomputable def sS (α : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ α⌉₊

/-- `⌈n / S²⌉`. -/
noncomputable def sR (α : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) / (sS α n : ℝ) ^ 2⌉₊

/-- `t = α / (1 - 2α)`. -/
noncomputable def tee (α : ℝ) : ℝ := α / (1 - 2 * α)

noncomputable def sF (α s : ℝ) (n : ℕ) : ℕ := ⌈(sR α n : ℝ) ^ (s ^ 2 / 100)⌉₊
noncomputable def sd (s : ℝ) : ℕ := ⌈1 / s⌉₊ - 2
noncomputable def sJ (α s : ℝ) (i n : ℕ) : ℕ := ⌈(sR α n : ℝ) ^ (3 * s - i * s ^ 2 / 4)⌉₊

/-- **(23a)**, with `≪` as in the text; the last condition holds for every `n ≥ 1`. -/
structure Gaps (S R F : ℕ → ℕ) (J : ℕ → ℕ → ℕ) (d : ℕ) : Prop where
  big : Ll (fun _ => 1) fun n => F n
  last : Ll (fun n => (F n : ℝ) ^ 2) fun n => J d n
  step : ∀ i < d, Ll (fun n => (F n : ℝ) ^ 4 * J (i + 1) n) fun n => J i n
  first : Ll (fun n => (F n : ℝ) * J 0 n) fun n => S n
  root : ∀ n, 1 ≤ n → R n ≤ J d n ^ d

variable {α s : ℝ}

/-! ### The exponents -/

theorem S_pow (hα : 0 ≤ α) : Pw (fun n => sS α n) α := (Pw.self α).ceil hα

/-- `n / S² ≍ n^(1-2α)`, also before rounding. -/
theorem R_pow (hα : 0 ≤ α) (h2 : α ≤ 1 / 2) : Pw (fun n => sR α n) (1 - 2 * α) :=
  ((Pw.id.div ((S_pow hα).pow 2)).congr (by push_cast; ring) fun _ => rfl).ceil (by linarith)

theorem F_pow (hα : 0 ≤ α) (h2 : α ≤ 1 / 2) : Pw (fun n => sF α s n) ((1 - 2 * α) * (s ^ 2 / 100)) :=
  ((R_pow hα h2).rpow (by positivity)).ceil (mul_nonneg (by linarith) (by positivity))

/-- `i ≤ d < 1/s`: the exponents of the `J_i` are at least `11 s / 4`. -/
theorem sd_spec (hs : 0 < s) (hs' : s ≤ 1 / 10) : (sd s : ℝ) * s < 1 ∧ 1 - 2 * s ≤ sd s * s ∧ 8 ≤ sd s := by
  have h1 : (10 : ℝ) ≤ 1 / s := by rw [le_div_iff₀ hs]; linarith
  have h2 : 10 ≤ ⌈1 / s⌉₊ := by exact_mod_cast h1.trans (Nat.le_ceil (1 / s))
  have h3 := Nat.ceil_lt_add_one (show 0 ≤ 1 / s by positivity)
  have h4 := Nat.le_ceil (1 / s)
  have e : (sd s : ℝ) = ⌈1 / s⌉₊ - 2 := by unfold sd; rw [Nat.cast_sub (by omega)]; norm_num
  have h5 : 1 / s * s = 1 := by field_simp
  refine ⟨?_, ?_, by unfold sd; omega⟩
  · rw [e]; nlinarith
  · rw [e]; nlinarith

theorem J_exp (hs : 0 < s) (hs' : s ≤ 1 / 10) {i : ℕ} (hi : i ≤ sd s) : 11 / 4 * s ≤ 3 * s - i * s ^ 2 / 4 := by
  have h1 := (sd_spec hs hs').1
  have h2 : (i : ℝ) ≤ sd s := by exact_mod_cast hi
  have h3 : (i : ℝ) * s ≤ 1 := (mul_le_mul_of_nonneg_right h2 hs.le).trans h1.le
  nlinarith

theorem J_pow (hα : 0 ≤ α) (h2 : α ≤ 1 / 2) (hs : 0 < s) (hs' : s ≤ 1 / 10) {i : ℕ} (hi : i ≤ sd s) : Pw (fun n => sJ α s i n) ((1 - 2 * α) * (3 * s - i * s ^ 2 / 4)) := by
  have := J_exp hs hs' hi
  exact ((R_pow hα h2).rpow (by linarith)).ceil (mul_nonneg (by linarith) (by linarith))

theorem one_le_S {n : ℕ} (hn : 1 ≤ n) : 1 ≤ sS α n := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos (cast_pos' hn) _)

theorem one_le_R {n : ℕ} (hn : 1 ≤ n) : 1 ≤ sR α n := by
  have := one_le_S (α := α) hn
  have h1 := cast_pos' hn
  exact Nat.one_le_ceil_iff.2 (by positivity)

theorem one_le_F {n : ℕ} (hn : 1 ≤ n) : 1 ≤ sF α s n := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos (cast_pos' (one_le_R hn)) _)
theorem one_le_J {n : ℕ} (hn : 1 ≤ n) (i : ℕ) : 1 ≤ sJ α s i n := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos (cast_pos' (one_le_R hn)) _)

/-- `n ≤ S² R`. -/
theorem n_le {n : ℕ} (hn : 1 ≤ n) : n ≤ sS α n ^ 2 * sR α n := by
  have h0 := one_le_S (α := α) hn
  have h1 := Nat.le_ceil ((n : ℝ) / (sS α n : ℝ) ^ 2)
  have h2 : (0 : ℝ) < (sS α n : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ h2] at h1
  have : (n : ℝ) ≤ ((sS α n ^ 2 * sR α n : ℕ) : ℝ) := by push_cast; unfold sR; linarith
  exact_mod_cast this

theorem tee_eq (h2 : α < 1 / 2) : α = (1 - 2 * α) * tee α := by
  unfold tee; have h : 1 - 2 * α ≠ 0 := by linarith
  generalize 1 - 2 * α = ρ at h
  field_simp

/-! ### (23a) -/

/-- **(23a) for the powers of E1.** -/
theorem gaps (hα : 0 < α) (h2 : α < 1 / 2) (hs : 0 < s) (hs' : s ≤ 1 / 10) (ht : 3 * s + s ^ 2 / 100 < tee α) : Gaps (sS α) (sR α) (sF α s) (fun i => sJ α s i) (sd s) := by
  have hρ : 0 < 1 - 2 * α := by linarith
  have hF := F_pow (s := s) hα.le h2.le
  have hJ := fun {i} hi => J_pow (i := i) hα.le h2.le hs hs' hi
  refine ⟨Pw.one.ll hF (by positivity), ?_, fun i hi => ?_, ?_, fun n hn => ?_⟩
  · refine ((hF.pow 2).ll (hJ le_rfl) ?_)
    have := J_exp hs hs' le_rfl
    rw [mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hρ
    push_cast; nlinarith
  · refine (((hF.pow 4).mul (hJ hi)).ll (hJ hi.le) ?_)
    rw [mul_assoc, ← mul_add]
    refine mul_lt_mul_of_pos_left ?_ hρ
    push_cast; nlinarith
  · refine (hF.mul (hJ (Nat.zero_le _))).ll (S_pow hα.le) ?_
    rw [← mul_add]
    conv_rhs => rw [tee_eq h2]
    refine mul_lt_mul_of_pos_left ?_ hρ
    push_cast; linarith
  · -- `J_d^d ≥ R^((11/4)(1-2s)) ≥ R`
    have r1 : (1 : ℝ) ≤ sR α n := by exact_mod_cast one_le_R hn
    have h3 := J_exp hs hs' le_rfl
    obtain ⟨-, h4, -⟩ := sd_spec hs hs'
    have h5 : (1 : ℝ) ≤ (3 * s - (sd s : ℕ) * s ^ 2 / 4) * (sd s : ℕ) := by nlinarith [Nat.cast_nonneg (α := ℝ) (sd s)]
    have : (sR α n : ℝ) ≤ ((sJ α s (sd s) n ^ sd s : ℕ) : ℝ) := by
      push_cast
      calc (sR α n : ℝ) = (sR α n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (sR α n : ℝ) ^ ((3 * s - (sd s : ℕ) * s ^ 2 / 4) * (sd s : ℕ)) := Real.rpow_le_rpow_of_exponent_le r1 h5
        _ = ((sR α n : ℝ) ^ (3 * s - (sd s : ℕ) * s ^ 2 / 4)) ^ sd s := by rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
    exact_mod_cast this

/-- "The same powers imply `F³ J_0 R ≪ n`." -/
theorem query_space (hα : 0 < α) (h2 : α < 1 / 2) (hs : 0 < s) (hs' : s ≤ 1 / 10) (ht : 3 * s + s ^ 2 / 100 < tee α) :
    Ll (fun n => (sF α s n : ℝ) ^ 3 * sJ α s 0 n * sR α n) fun n => n := by
  have hρ : 0 < 1 - 2 * α := by linarith
  refine ((((F_pow hα.le h2.le).pow 3).mul (J_pow hα.le h2.le hs hs' (Nat.zero_le _))).mul (R_pow hα.le h2.le)).ll Pw.id ?_
  have e := tee_eq h2
  push_cast
  nlinarith [mul_lt_mul_of_pos_left ht hρ, mul_pos hρ (pow_pos hs 2), mul_pos hρ hs]

/-! ### `Scale` at every level -/

/-- All gaps at once, each wider than `c (lg n)^k`, for all sufficiently large `n`. -/
theorem Gaps.large {S R F : ℕ → ℕ} {J : ℕ → ℕ → ℕ} {d : ℕ} (h : Gaps S R F J d) (c k : ℕ) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n →
    c * lg n ^ k ≤ F n ∧ c * lg n ^ k * F n ^ 2 ≤ J d n ∧ (∀ i < d, c * lg n ^ k * (F n ^ 4 * J (i + 1) n) ≤ J i n) ∧ c * lg n ^ k * (F n * J 0 n) ≤ S n := by
  obtain ⟨n₁, -, h1⟩ := h.big.large (fun _ _ => zero_le_one) (fun _ _ => Nat.cast_nonneg _) c k
  obtain ⟨n₂, -, h2⟩ := h.last.large (fun _ _ => by positivity) (fun _ _ => Nat.cast_nonneg _) c k
  obtain ⟨n₃, -, h3⟩ := h.first.large (fun _ _ => by positivity) (fun _ _ => Nat.cast_nonneg _) c k
  have h4 : ∃ n₄ : ℕ, ∀ n, n₄ ≤ n → ∀ i < d, c * lg n ^ k * (F n ^ 4 * J (i + 1) n) ≤ J i n := by
    have : ∀ m ≤ d, ∃ n₄ : ℕ, ∀ n, n₄ ≤ n → ∀ i < m, c * lg n ^ k * (F n ^ 4 * J (i + 1) n) ≤ J i n := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨0, fun _ _ i hi => absurd hi (by omega)⟩
      | succ m ih =>
        intro hm
        obtain ⟨a, ha⟩ := ih (by omega)
        obtain ⟨b, -, hb⟩ := (h.step m (by omega)).large (fun _ _ => by positivity) (fun _ _ => Nat.cast_nonneg _) c k
        refine ⟨max a b, fun n hn i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact ha n (le_trans (le_max_left _ _) hn) i hi
        · exact_mod_cast hb n (le_trans (le_max_right _ _) hn)
    exact this d le_rfl
  obtain ⟨n₄, h4⟩ := h4
  refine ⟨max 1 (max (max n₁ n₂) (max n₃ n₄)), le_max_left _ _, fun n hn => ?_⟩
  have a1 := h1 n (by omega)
  have a2 := h2 n (by omega)
  have a3 := h3 n (by omega)
  rw [mul_one] at a1
  exact ⟨by exact_mod_cast a1, by exact_mod_cast a2, h4 n (by omega), by exact_mod_cast a3⟩

/-- (23) for one layer with `r` pivots: `r ≤ M m_C / Λ`, `m_C ≤ p`, `Λ ≥ V_i = ⌈S J_i y⌉`, so `r ≲ S / J_i`. -/
theorem pivots_le {S J p r M m Λ : ℕ} (hS : 1 ≤ S) (hp : 0 < p) (h : r * Λ ≤ M * m) (hm : m ≤ p) (hΛ : J * p ≤ Λ * S) : r * J ≤ M * S := by
  refine Nat.le_of_mul_le_mul_right ?_ hp
  calc r * J * p = r * (J * p) := by ring
    _ ≤ r * (Λ * S) := Nat.mul_le_mul_left _ hΛ
    _ = r * Λ * S := by ring
    _ ≤ M * p * S := Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_left _ hm))
    _ = _ := by ring

/-- **`Scale` of `PHigh` at every level `i < d`, for all sufficiently large `n`**: for every cell with `p > S²` records and `H = ⌈p / S²⌉`, and every layer with the numbers of pivots, groups and incidences of (23), D3 and P5. -/
theorem scale_level {S R F : ℕ → ℕ} {J : ℕ → ℕ → ℕ} {d : ℕ} (h : Gaps S R F J d) (h1 : ∀ n, 1 ≤ n → 1 ≤ F n ∧ ∀ i, 1 ≤ J i n) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → ∀ i < d,
    ∀ p r g I c₀ c₁ : ℕ, S n ^ 2 < p → r * J i n ≤ c₁ * S n → g ≤ c₀ * (1 + J i n) → I ≤ c₀ * (r * (1 + J i n + F n)) →
    High4.Scale (S n) (J i n) (J (i + 1) n) (F n) p r ((p + S n ^ 2 - 1) / S n ^ 2) g I c₀ c₁ := by
  obtain ⟨n₀, hn₀, h2⟩ := h.large 4 0
  refine ⟨n₀, hn₀, fun n hn i hi p r g I c₀ c₁ hp hr hg hI => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := h2 n hn
  obtain ⟨b1, b2⟩ := h1 n (by omega)
  rw [pow_zero, mul_one] at a1 a2 a4
  simp only [pow_zero, mul_one] at a3
  have f1 : 1 ≤ F n ^ 4 := Nat.one_le_pow _ _ (by omega)
  -- the `J` decrease
  have down : ∀ k, i + k ≤ d → J (i + k) n ≤ J i n := by
    intro k
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih =>
      intro hk
      have := a3 (i + k) (by omega)
      have := ih (by omega)
      have : J (i + k + 1) n ≤ F n ^ 4 * J (i + k + 1) n := Nat.le_mul_of_pos_left _ f1
      show J (i + k + 1) n ≤ _
      omega
  have up : ∀ k, k ≤ d → J k n ≤ J 0 n := by
    intro k
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih =>
      intro hk
      have := a3 k (by omega)
      have := ih (by omega)
      have : J (k + 1) n ≤ F n ^ 4 * J (k + 1) n := Nat.le_mul_of_pos_left _ f1
      omega
  have l1 := down (d - i) (by omega)
  rw [show i + (d - i) = d by omega] at l1
  have l2 := up i hi.le
  have l3 := a3 i hi
  have hS2 : 0 < S n ^ 2 := by
    have : J 0 n ≤ F n * J 0 n := Nat.le_mul_of_pos_left _ (by omega)
    have := b2 0
    exact Nat.pow_pos (by omega)
  refine ⟨⟨b1, b2 i, b2 (i + 1)⟩, ⟨by omega, by omega, ?_⟩, hp, ⟨?_, ?_⟩, hr, hg, hI⟩
  · have : J 0 n ≤ F n * J 0 n := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have := Nat.lt_div_mul_add (a := p + S n ^ 2 - 1) hS2
    omega
  · have := Nat.div_mul_le_self (p + S n ^ 2 - 1) (S n ^ 2)
    omega

end RangeLIS.Curve.Rates
