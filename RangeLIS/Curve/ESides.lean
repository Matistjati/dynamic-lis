import RangeLIS.Curve.EScales

/-!
# E1 (CENTER), E3 (RIGHT), E4 (LEFT): what the powers give; and D3, the depths

**Paper:** `lem:query`, `lem:assignments`, `lem:right`, `sec:left`, `lem:division`.

| text | here |
|---|---|
| CENTER, "`t = 1 + 10 s`, `α = (1+10s)/(3+20s) = 1/3 + 10s/(9+60s)`.  Then `F³ J_0 R ≪ S`" | `center` |
| E3, "`J_* = ⌈√(S/R)⌉`, `F³ J_0 ≪ J_*`, `J_* R ≍ S/J_* ≍ √(S R) ≍ √(n/S)`, `J_* ≪ S`" | `sJs`, `right_powers` |
| E3, `1/2 ≤ α ≤ 1`: "`E = min(⌊S/M⌋, ⌈n/S⌉)`.  This is at least one for sufficiently large `n`"; "`n/E ≲ S`, `S E = O(n)`" | `wide_epoch` |
| E4, "`S ≲ R`", "`F³ J_0 R ≲ n^((1-2α)(1+3s+3s²/100))`" | `left_powers` |
| D3, "Thus the number of large horizontal steps on any branch is at most `1 + ⌈log_F R⌉`.  After `d` high descents no large child remains" | `branch`, `branch_high`; "a constant": `branch_bounded` |
| E1, "the starting trees have depth at most `1 + ⌈100 log_R(n+1)/s²⌉`, a constant" | `depth_bounded` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Rates

open DynLIS.CubeOuter (lg)

variable {α s : ℝ}

/-! ### CENTER -/

/-- **CENTER**: with `t = 1 + 10 s` the exponent `α` is `1/3` plus an excess that tends to `0`, and the query price `F³ J_0 R` is `≪ S`. -/
theorem center (hs : 0 < s) (hs' : s ≤ 1 / 10) (hα : α = (1 + 10 * s) / (3 + 20 * s)) :
    (1 / 3 < α ∧ α < 1 / 2) ∧ tee α = 1 + 10 * s ∧ α = 1 / 3 + 10 * s / (9 + 60 * s) ∧ 3 * s + s ^ 2 / 100 < tee α ∧
      Ll (fun n => (sF α s n : ℝ) ^ 3 * sJ α s 0 n * sR α n) fun n => sS α n := by
  have h0 : (0 : ℝ) < 3 + 20 * s := by positivity
  have a1 : 1 / 3 < α := by rw [hα, div_lt_div_iff₀ (by norm_num) h0]; linarith
  have a2 : α < 1 / 2 := by rw [hα, div_lt_div_iff₀ h0 (by norm_num)]; linarith
  have e1 : 1 - 2 * α = 1 / (3 + 20 * s) := by rw [hα]; field_simp; ring
  have e2 : tee α = 1 + 10 * s := by unfold tee; rw [e1, hα]; field_simp
  have e3 : α = 1 / 3 + 10 * s / (9 + 60 * s) := by rw [hα]; field_simp; ring
  refine ⟨⟨a1, a2⟩, e2, e3, by rw [e2]; nlinarith, ?_⟩
  refine ((((F_pow (by linarith) a2.le).pow 3).mul (J_pow (by linarith) a2.le hs hs' (Nat.zero_le _))).mul (R_pow (by linarith) a2.le)).ll (S_pow (by linarith)) ?_
  have hρ : 0 < 1 - 2 * α := by linarith
  conv_rhs => rw [tee_eq a2, e2]
  push_cast
  nlinarith [mul_pos hρ hs, mul_pos hρ (pow_pos hs 2), mul_le_mul_of_nonneg_left hs' (mul_pos hρ hs).le]

/-! ### RIGHT -/

/-- `J_* = ⌈√(S/R)⌉`. -/
noncomputable def sJs (α : ℝ) (n : ℕ) : ℕ := ⌈√((sS α n : ℝ) / sR α n)⌉₊

theorem sqrt_pow {f : ℕ → ℝ} {a : ℝ} (h : Pw f a) : Pw (fun n => √(f n)) (a / 2) :=
  (h.rpow (e := 1 / 2) (by norm_num)).congr (by ring) fun n => (Real.sqrt_eq_rpow _).symm

theorem tee_gt (h1 : 1 / 3 < α) (h2 : α < 1 / 2) : 1 < tee α := by
  have hρ : 0 < 1 - 2 * α := by linarith
  unfold tee; rw [lt_div_iff₀ hρ]; linarith

theorem Js_pow (h1 : 1 / 3 < α) (h2 : α < 1 / 2) : Pw (fun n => sJs α n) ((3 * α - 1) / 2) :=
  ((sqrt_pow ((S_pow (by linarith)).div (R_pow (by linarith) h2.le))).congr (by ring) fun _ => rfl).ceil (by linarith)

/-- **E3**, the display: the exponent `(1-α)/2` of `√(n/S)` is that of `J_* R`, `S/J_*` and `√(S R)`; `F³ J_0 ≪ J_* ≪ S`. -/
theorem right_powers (h1 : 1 / 3 < α) (h2 : α < 1 / 2) (hs : 0 < s) (hs' : s ≤ 1 / 10) (ht : s ≤ (tee α - 1) / 10) :
    3 * s + s ^ 2 / 100 < tee α ∧ Ll (fun n => (sF α s n : ℝ) ^ 3 * sJ α s 0 n) (fun n => sJs α n) ∧ Ll (fun n => (sJs α n : ℝ)) (fun n => sS α n) ∧
      Pw (fun n => (sJs α n : ℝ) * sR α n) ((1 - α) / 2) ∧ Pw (fun n => (sS α n : ℝ) / sJs α n) ((1 - α) / 2) ∧
      Pw (fun n => √((sS α n : ℝ) * sR α n)) ((1 - α) / 2) ∧ Pw (fun n => √((n : ℝ) / sS α n)) ((1 - α) / 2) := by
  have hα : 0 ≤ α := by linarith
  have hρ : 0 < 1 - 2 * α := by linarith
  have e := tee_eq h2
  have hS := S_pow hα
  have hR := R_pow hα h2.le
  have hJ := Js_pow h1 h2
  have k1 : 3 * s + 3 * s ^ 2 / 100 < (tee α - 1) / 2 := by nlinarith
  refine ⟨by nlinarith, ?_, hJ.ll hS (by linarith), (hJ.mul hR).congr (by ring) fun _ => rfl, (hS.div hJ).congr (by ring) fun _ => rfl,
    (sqrt_pow (hS.mul hR)).congr (by ring) fun _ => rfl, (sqrt_pow (Pw.id.div hS)).congr rfl fun _ => rfl⟩
  refine (((F_pow hα h2.le).pow 3).mul (J_pow hα h2.le hs hs' (Nat.zero_le _))).ll hJ ?_
  have k2 := mul_lt_mul_of_pos_left k1 hρ
  push_cast
  nlinarith

/-- **E3 for `1/2 ≤ α ≤ 1`**: for `M = c (lg n)^k` the epoch `E = min(⌊S/M⌋, ⌈n/S⌉)` has at least one event for large `n`, `n ≤ (2 M + 1) S E` and `S E ≤ 2 n + 1`. -/
theorem wide_epoch (h1 : 1 / 2 ≤ α) (h2 : α ≤ 1) (c k : ℕ) (hc : 1 ≤ c) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → let M := c * lg n ^ k; let E := min (sS α n / M) ⌈(n : ℝ) / sS α n⌉₊
    1 ≤ E ∧ n ≤ 4 * M * (sS α n * E) ∧ sS α n * E ≤ 3 * n := by
  have hS := S_pow (α := α) (by linarith)
  obtain ⟨n₀, hn₀, h3⟩ := (Pw.one.ll hS (by linarith)).large (fun _ _ => zero_le_one) (fun _ _ => Nat.cast_nonneg _) c k
  refine ⟨n₀, hn₀, fun n hn => ?_⟩
  intro M E
  have hn1 : 1 ≤ n := by omega
  have n0 := cast_pos' hn1
  have hMS : M ≤ sS α n := by have := h3 n hn; rw [mul_one] at this; exact_mod_cast this
  have hM : 1 ≤ M := Nat.mul_pos hc (Nat.pow_pos (Nat.succ_pos _))
  have hS1 := one_le_S (α := α) hn1
  have s0 : (0 : ℝ) < sS α n := by exact_mod_cast hS1
  -- `n ≤ S²`, `S ≤ 2 n`
  have h4 : n ≤ sS α n ^ 2 := by
    have : (n : ℝ) ≤ ((sS α n ^ 2 : ℕ) : ℝ) := by
      push_cast
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (α * 2) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
        _ = ((n : ℝ) ^ α) ^ 2 := by rw [Real.rpow_mul n0.le]; norm_cast
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 2
    exact_mod_cast this
  have h5 : sS α n ≤ n := by
    refine Nat.ceil_le.2 ?_
    calc (n : ℝ) ^ α ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) h2
      _ = n := Real.rpow_one _
  set Q := ⌈(n : ℝ) / sS α n⌉₊ with hQ
  have q1 : n ≤ Q * sS α n := by
    have := Nat.le_ceil ((n : ℝ) / sS α n)
    rw [div_le_iff₀ s0] at this
    exact_mod_cast this
  have q2 : Q * sS α n < n + sS α n := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) / sS α n by positivity)
    have h6 : (Q : ℝ) * sS α n < ((n : ℝ) / sS α n + 1) * sS α n := mul_lt_mul_of_pos_right this s0
    rw [add_mul, div_mul_cancel₀ _ s0.ne', one_mul] at h6
    exact_mod_cast h6
  have hE1 : 1 ≤ sS α n / M := (Nat.one_le_div_iff (by omega)).2 hMS
  have hQ1 : 1 ≤ Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · rw [h] at q1; omega
    · exact h
  refine ⟨le_min hE1 hQ1, ?_, ?_⟩
  · rcases min_choice (sS α n / M) Q with h | h
    · have a1 : E = sS α n / M := h
      have a2 : sS α n < M * (sS α n / M + 1) := Nat.lt_mul_div_succ _ (by omega)
      rw [a1]
      have a3 : sS α n ≤ 2 * (M * (sS α n / M)) := by nlinarith
      calc n ≤ sS α n ^ 2 := h4
        _ = sS α n * sS α n := by ring
        _ ≤ sS α n * (2 * (M * (sS α n / M))) := Nat.mul_le_mul_left _ a3
        _ = 2 * M * (sS α n * (sS α n / M)) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · have a1 : E = Q := h
      rw [a1]
      calc n ≤ Q * sS α n := q1
        _ = 1 * (sS α n * Q) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · have a1 : E ≤ Q := min_le_right _ _
    calc _ ≤ sS α n * Q := Nat.mul_le_mul_left _ a1
      _ = Q * sS α n := mul_comm _ _
      _ ≤ _ := by omega

/-! ### LEFT -/

/-- **E4**: for `0 < α ≤ 1/3` and `s ≤ min(1/10, t/64)` all conditions of (23a) hold, `S ≲ R`, and (35) is `≲ F³ J_0 R ≍ n^((1-2α)(1+3s+3s²/100))`. -/
theorem left_powers (hα : 0 < α) (h3 : α ≤ 1 / 3) (hs : 0 < s) (hs' : s ≤ 1 / 10) (ht : s ≤ tee α / 64) :
    3 * s + s ^ 2 / 100 < tee α ∧ (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (sS α n : ℝ) ≤ C * sR α n) ∧
      Pw (fun n => (sF α s n : ℝ) ^ 3 * sJ α s 0 n * sR α n) ((1 - 2 * α) * (1 + 3 * s + 3 * s ^ 2 / 100)) :=
  ⟨by nlinarith, (S_pow hα.le).le (R_pow hα.le (by linarith)) (by linarith),
    (((F_pow hα.le (by linarith)).pow 3).mul (J_pow hα.le (by linarith) hs hs' (Nat.zero_le _))).mul (R_pow hα.le (by linarith)) |>.congr (by push_cast; ring) fun _ => rfl⟩

/-! ### D3: the depths -/

/-- "Each descent to another large crossing divides by at least `F`": after the steps `0 … m-1` from a root with at most `S² R` records, by the factors `f k`, to a crossing that is still large, the product of the factors is less than `R`.
The text says "the root has at most `n` distinct records".  This is so at its birth; later ones are retained, so in an epoch of `S R` events there are up to `n + S R ≤ 2 S² R`.  Use the lemma with `2 R` for `R`; `root_two` has the room. -/
theorem branch {S R m : ℕ} {p f : ℕ → ℕ} (hR : 1 ≤ R) (h0 : p 0 ≤ S ^ 2 * R) (hs : ∀ k < m, p (k + 1) * f k ≤ p k) (hm : S ^ 2 < p m) : ∏ k ∈ Finset.range m, f k < R := by
  have h1 : p m * ∏ k ∈ Finset.range m, f k ≤ p 0 := by
    clear hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ]
      calc _ = p (m + 1) * f m * ∏ k ∈ Finset.range m, f k := by ring
        _ ≤ p m * ∏ k ∈ Finset.range m, f k := Nat.mul_le_mul_right _ (hs m (by omega))
        _ ≤ _ := ih fun k hk => hs k (by omega)
  by_contra hc
  have h2 : S ^ 2 * R < p m * R := Nat.mul_lt_mul_of_pos_right hm hR
  have h3 : p m * R ≤ p m * ∏ k ∈ Finset.range m, f k := Nat.mul_le_mul_left _ (not_lt.1 hc)
  omega

/-- "After `d` high descents no large child remains": `J_d^d ≥ R`, and a high step divides by at least `J_d`. -/
theorem branch_high {S R m d j : ℕ} {p f : ℕ → ℕ} (hR : 1 ≤ R) (h0 : p 0 ≤ S ^ 2 * R) (hs : ∀ k < m, p (k + 1) * f k ≤ p k) (hm : S ^ 2 < p m) (hf : ∀ k < m, 1 ≤ f k) (hj : 1 ≤ j) (hd : R ≤ j ^ d) :
    ((Finset.range m).filter fun k => j ≤ f k).card < d := by
  have h1 := branch hR h0 hs hm
  have h2 : j ^ ((Finset.range m).filter fun k => j ≤ f k).card ≤ ∏ k ∈ Finset.range m, f k := by
    calc _ = ∏ k ∈ (Finset.range m).filter fun k => j ≤ f k, j := by rw [Finset.prod_const]
      _ ≤ ∏ k ∈ (Finset.range m).filter fun k => j ≤ f k, f k := Finset.prod_le_prod' fun k hk => (Finset.mem_filter.1 hk).2
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) fun k hk _ => hf k (Finset.mem_range.1 hk)
  by_contra hc
  have := Nat.pow_le_pow_right hj (not_lt.1 hc)
  omega

/-- `J_d^d ≥ R²`: the exponent `(11/4)(1-2s)` is more than `2`. -/
theorem root_two (hs : 0 < s) (hs' : s ≤ 1 / 10) {n : ℕ} (hn : 1 ≤ n) : sR α n ^ 2 ≤ sJ α s (sd s) n ^ sd s := by
  have r1 : (1 : ℝ) ≤ sR α n := by exact_mod_cast one_le_R hn
  have h3 := J_exp hs hs' le_rfl
  obtain ⟨-, h4, -⟩ := sd_spec hs hs'
  have h5 : ((2 : ℕ) : ℝ) ≤ (3 * s - (sd s : ℕ) * s ^ 2 / 4) * (sd s : ℕ) := by
    have := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) (sd s))
    push_cast; nlinarith
  have : ((sR α n ^ 2 : ℕ) : ℝ) ≤ ((sJ α s (sd s) n ^ sd s : ℕ) : ℝ) := by
    push_cast
    calc (sR α n : ℝ) ^ 2 = (sR α n : ℝ) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (sR α n : ℝ) ^ ((3 * s - (sd s : ℕ) * s ^ 2 / 4) * (sd s : ℕ)) := Real.rpow_le_rpow_of_exponent_le r1 h5
      _ = ((sR α n : ℝ) ^ (3 * s - (sd s : ℕ) * s ^ 2 / 4)) ^ sd s := by rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  exact_mod_cast this

/-- "The number of large horizontal steps on any branch" is less than `200/s²`, for every `n`: `F^m < 2 R` and `F ≥ R^(s²/100)`. -/
theorem branch_bounded (hs : 0 < s) {n m : ℕ} (hR : 2 ≤ sR α n) (h : sF α s n ^ m < 2 * sR α n) : (m : ℝ) < 200 / s ^ 2 := by
  have r1 : (1 : ℝ) ≤ sR α n := by exact_mod_cast (by omega : 1 ≤ sR α n)
  by_contra hc
  rw [not_lt, div_le_iff₀ (by positivity)] at hc
  have h1 : ((sR α n ^ 2 : ℕ) : ℝ) ≤ ((sF α s n ^ m : ℕ) : ℝ) := by
    push_cast
    calc (sR α n : ℝ) ^ 2 = (sR α n : ℝ) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (sR α n : ℝ) ^ (s ^ 2 / 100 * m) := Real.rpow_le_rpow_of_exponent_le r1 (by push_cast; linarith)
      _ = ((sR α n : ℝ) ^ (s ^ 2 / 100)) ^ m := by rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  have : sR α n ^ 2 ≤ sF α s n ^ m := by exact_mod_cast h1
  nlinarith

/-- "The starting trees have depth at most …, a constant": a tree with `F^m ≤ n + 1` has bounded depth `m`, for all sufficiently large `n`. -/
theorem depth_bounded (hα : 0 ≤ α) (h2 : α < 1 / 2) (hs : 0 < s) : ∃ D n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ m, sF α s n ^ m ≤ n + 1 → m ≤ D := by
  set e := (1 - 2 * α) * (s ^ 2 / 100) with he
  have e0 : 0 < e := mul_pos (by linarith) (by positivity)
  obtain ⟨n₀, -, h⟩ := ((Pw.self (e / 2)).ll (F_pow (s := s) hα h2.le) (by linarith)).large (fun _ _ => by positivity) (fun _ _ => Nat.cast_nonneg _) 1 0
  refine ⟨⌈4 / e⌉₊, max 2 n₀, fun n hn m hm => ?_⟩
  have n2 : 2 ≤ n := by omega
  have h1 := h n (by omega)
  rw [pow_zero, mul_one, one_mul] at h1
  have r1 : (1 : ℝ) < n := by exact_mod_cast n2
  have h3 : (n : ℝ) ^ (e / 2 * m) ≤ (n : ℝ) ^ (2 : ℝ) := by
    calc _ = ((n : ℝ) ^ (e / 2)) ^ m := by rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
      _ ≤ (sF α s n : ℝ) ^ m := pow_le_pow_left₀ (by positivity) h1 _
      _ ≤ n + 1 := by exact_mod_cast hm
      _ ≤ (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; have : (2 : ℝ) ≤ n := by exact_mod_cast n2
                                  nlinarith
  have h4 := (Real.rpow_le_rpow_left_iff r1).1 h3
  have h5 : (m : ℝ) ≤ 4 / e := by rw [le_div_iff₀ e0]; linarith
  exact_mod_cast h5.trans (Nat.le_ceil _)

end RangeLIS.Curve.Rates
