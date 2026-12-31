import RangeLIS.Curve.KAboveStatements

/-!
# Above one third: the numbers

**Paper:** `thm:above-third`.

`Sizes n S`: "`R ≤ 2n/S²` and `R ≤ S`", "`J_* R ≤ 3 √(n/S)`", "`S/J_* ≤ 2 √(n/S)`", for every `S ≤ √n` with `2 n ≤ S³`.
**`above_fits`**: with the numbers of eq:n-powers the conditions (23a) of the induction hold with any power of the logarithm as slack, for all `n ≥ n₀`, where `n₀` does not depend on `S`: `F`, `d`, `J_j` depend on `n` alone, and `S ≥ n^(1/3)`, `2 J_* ≥ n^(4e)`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Above

open DynLIS.CubeOuter (lg)
open RangeLIS.Curve.Ind (Par Stage)
open RangeLIS.Curve.Rates

/-! ### `R`, `J_*` and `√(n/S)` -/

theorem R_pos {n S : ℕ} (hn : 1 ≤ n) (hS : 1 ≤ S) : 1 ≤ aboveR n S := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have : (0 : ℝ) < S := by exact_mod_cast hS
  exact Nat.one_le_ceil_iff.2 (by positivity)

theorem R_grid {n S : ℕ} (hS : 1 ≤ S) : n ≤ S ^ 2 * aboveR n S := by
  have h1 := Nat.le_ceil ((n : ℝ) / (S : ℝ) ^ 2)
  have h2 : (0 : ℝ) < (S : ℝ) ^ 2 := by have : (0 : ℝ) < S := by exact_mod_cast hS
                                        positivity
  rw [div_le_iff₀ h2] at h1
  have : (n : ℝ) ≤ ((S ^ 2 * aboveR n S : ℕ) : ℝ) := by push_cast; unfold aboveR; linarith
  exact_mod_cast this

/-- "As `S² ≤ n`, we have `R ≤ 2n/S²`." -/
theorem R_twice {n S : ℕ} (hS : 1 ≤ S) (h : S ^ 2 ≤ n) : S ^ 2 * aboveR n S ≤ 2 * n := by
  have h2 : (0 : ℝ) < (S : ℝ) ^ 2 := by have : (0 : ℝ) < S := by exact_mod_cast hS
                                        positivity
  have h0 : ((S : ℝ)) ^ 2 ≤ n := by exact_mod_cast h
  have h1 : (aboveR n S : ℝ) ≤ (n : ℝ) / (S : ℝ) ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have : ((S ^ 2 * aboveR n S : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
    push_cast
    calc (S : ℝ) ^ 2 * aboveR n S ≤ (S : ℝ) ^ 2 * ((n : ℝ) / (S : ℝ) ^ 2 + 1) := mul_le_mul_of_nonneg_left h1 h2.le
      _ = n + (S : ℝ) ^ 2 := by field_simp
      _ ≤ _ := by linarith
  exact_mod_cast this

/-- **What the time bounds need of the numbers.** -/
structure Sizes (n S : ℕ) : Prop where
  S2 : 2 ≤ S
  R1 : 1 ≤ aboveR n S
  Js1 : 1 ≤ aboveJs n S
  q1 : 1 ≤ aboveQ n S
  grid : n ≤ S ^ 2 * aboveR n S
  twice : S ^ 2 * aboveR n S ≤ 2 * n
  epoch : S * aboveR n S ≤ n
  /-- `J_* R ≤ 3 √(n/S)` -/
  price : aboveJs n S * aboveR n S ≤ 3 * aboveQ n S
  /-- `S/J_* ≤ 2 √(n/S)` -/
  piv : S / aboveJs n S ≤ 2 * aboveQ n S

theorem sizes {n S : ℕ} (hS : 2 ≤ S) (h : S ^ 2 ≤ n) (h3 : 2 * n ≤ S ^ 3) : Sizes n S := by
  have hS1 : 1 ≤ S := by omega
  have hn : 1 ≤ n := (Nat.one_le_pow 2 S hS1).trans h
  have r1 := R_pos hn hS1
  have t := R_twice hS1 h
  have RS : aboveR n S ≤ S := by
    refine Nat.le_of_mul_le_mul_left (c := S ^ 2) (t.trans (h3.trans_eq (by ring))) (by positivity)
  have ep : S * aboveR n S ≤ n := by
    have : 2 * (S * aboveR n S) ≤ 2 * n := by
      calc 2 * (S * aboveR n S) ≤ S * (S * aboveR n S) := Nat.mul_le_mul_right _ hS
        _ = S ^ 2 * aboveR n S := by ring
        _ ≤ _ := t
    omega
  have s0 : (0 : ℝ) < S := by exact_mod_cast hS1
  have r0 : (0 : ℝ) < aboveR n S := by exact_mod_cast r1
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have q0 := Nat.le_ceil (√((n : ℝ) / S))
  -- `√(S R) ≤ (3/2) √(n/S)`
  have root : √((S : ℝ) * aboveR n S) ≤ 3 / 2 * √((n : ℝ) / S) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have t' : (S : ℝ) ^ 2 * aboveR n S ≤ 2 * n := by exact_mod_cast t
    have : (S : ℝ) * aboveR n S ≤ 2 * n / S := by rw [le_div_iff₀ s0]; linarith
    have : (0 : ℝ) ≤ n / S := by positivity
    calc (S : ℝ) * aboveR n S ≤ 2 * n / S := by assumption
      _ = 2 * (n / S) := by ring
      _ ≤ _ := by linarith
  have e : √((S : ℝ) / aboveR n S) * aboveR n S = √((S : ℝ) * aboveR n S) := by
    rw [show (S : ℝ) * aboveR n S = (S / aboveR n S) * (aboveR n S : ℝ) ^ 2 by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq r0.le]
  have e' : (S : ℝ) = √((S : ℝ) * aboveR n S) * √((S : ℝ) / aboveR n S) := by
    rw [← Real.sqrt_mul (by positivity), show (S : ℝ) * aboveR n S * (S / aboveR n S) = (S : ℝ) ^ 2 by field_simp, Real.sqrt_sq s0.le]
  have Rr : (aboveR n S : ℝ) ≤ √((S : ℝ) * aboveR n S) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (aboveR n S : ℝ) ≤ S := by exact_mod_cast RS
    nlinarith
  have j0 : √((S : ℝ) / aboveR n S) ≤ aboveJs n S := Nat.le_ceil _
  have j1 : (aboveJs n S : ℝ) ≤ √((S : ℝ) / aboveR n S) + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have jp : 0 < aboveJs n S := Nat.ceil_pos.2 (by positivity)
  refine ⟨hS, r1, jp, Nat.ceil_pos.2 (by positivity), R_grid hS1, t, ep, ?_, ?_⟩
  · have : ((aboveJs n S * aboveR n S : ℕ) : ℝ) ≤ ((3 * aboveQ n S : ℕ) : ℝ) := by
      push_cast
      calc (aboveJs n S : ℝ) * aboveR n S ≤ (√((S : ℝ) / aboveR n S) + 1) * aboveR n S := mul_le_mul_of_nonneg_right j1 r0.le
        _ = √((S : ℝ) * aboveR n S) + aboveR n S := by rw [add_mul, e, one_mul]
        _ ≤ 3 * √((n : ℝ) / S) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left q0 (by norm_num)
    exact_mod_cast this
  · refine Nat.div_le_of_le_mul ?_
    have : (S : ℝ) ≤ ((aboveJs n S * (2 * aboveQ n S) : ℕ) : ℝ) := by
      push_cast
      calc (S : ℝ) = √((S : ℝ) * aboveR n S) * √((S : ℝ) / aboveR n S) := e'
        _ ≤ (2 * aboveQ n S) * aboveJs n S := by
          refine mul_le_mul (root.trans ?_) j0 (Real.sqrt_nonneg _) (by positivity)
          have : √((n : ℝ) / S) ≤ aboveQ n S := q0
          have := Real.sqrt_nonneg ((n : ℝ) / S)
          linarith
        _ = _ := by ring
    exact_mod_cast this

/-! ### The conditions (23a), for all `S` at once -/

/-- `n^a ≤ m` for a natural number `m`: then `⌈n^a⌉ ≤ m`. -/
theorem up_le {a : ℝ} {n m : ℕ} (h : (n : ℝ) ^ a ≤ m) : up a n ≤ m := Nat.ceil_le.2 h

/-- "`J_*` has at least the exponent `4e`, up to a constant factor". -/
theorem Js_large {e : ℝ} {n S : ℕ} (hn : 1 ≤ n) (hS : 1 ≤ S) (h : S ^ 2 ≤ n) (hx : (n : ℝ) ^ (1 / 3 + 8 * e / 3) ≤ S) : up (4 * e) n ≤ 2 * aboveJs n S := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have s0 : (0 : ℝ) < S := by exact_mod_cast hS
  have r0 : (0 : ℝ) < aboveR n S := by exact_mod_cast R_pos hn hS
  have t' : (S : ℝ) ^ 2 * aboveR n S ≤ 2 * n := by exact_mod_cast R_twice hS h
  have c : (n : ℝ) * (n : ℝ) ^ (8 * e) ≤ (S : ℝ) ^ 3 := by
    calc (n : ℝ) * (n : ℝ) ^ (8 * e) = (n : ℝ) ^ (1 + 8 * e) := by rw [Real.rpow_add n0, Real.rpow_one]
      _ = ((n : ℝ) ^ (1 / 3 + 8 * e / 3)) ^ (3 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]; congr 1; push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hx 3
  refine up_le ?_
  push_cast
  have g : (n : ℝ) ^ (4 * e) ≤ 2 * √((S : ℝ) / aboveR n S) := by
    have : (n : ℝ) ^ (4 * e) / 2 ≤ √((S : ℝ) / aboveR n S) := by
      refine Real.le_sqrt_of_sq_le ?_
      have q : ((n : ℝ) ^ (4 * e)) ^ 2 = (n : ℝ) ^ (8 * e) := by rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]; congr 1; push_cast; ring
      rw [div_pow, q, le_div_iff₀ r0]
      have p0 : (0 : ℝ) ≤ (n : ℝ) ^ (8 * e) := by positivity
      refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (S : ℝ) ^ 2 by positivity)
      calc (S : ℝ) ^ 2 * ((n : ℝ) ^ (8 * e) / 2 ^ 2 * aboveR n S) = (S : ℝ) ^ 2 * aboveR n S * ((n : ℝ) ^ (8 * e) / 4) := by ring
        _ ≤ 2 * n * ((n : ℝ) ^ (8 * e) / 4) := mul_le_mul_of_nonneg_right t' (by positivity)
        _ = n * (n : ℝ) ^ (8 * e) / 2 := by ring
        _ ≤ n * (n : ℝ) ^ (8 * e) := by linarith [mul_nonneg n0.le p0]
        _ ≤ (S : ℝ) ^ 3 := c
        _ = _ := by ring
    linarith
  exact g.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))

/-- **What the induction needs**, and the sizes, uniformly in `S`. -/
structure Fits (e : ℝ) (b c n S : ℕ) : Prop where
  sizes : Sizes n S
  par : (abovePar e n S).Ok c
  stage : (Stage.right (abovePar e n S) (aboveJs n S) b).Ok (abovePar e n S) c
  deep : n < (abovePar e n S).F ^ b
  rank : 2 * n ≤ (abovePar e n S).S ^ 2 * (abovePar e n S).F ^ b
  /-- `F³ J_0 ≤ J_*` -/
  inner : (abovePar e n S).F ^ 3 * (abovePar e n S).J 0 ≤ aboveJs n S

theorem above_fits {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 16) {b : ℕ} (hb : 1 < b * (e ^ 2 / 100)) {c : ℕ} (hc : 2 ≤ c) (k : ℕ) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n S : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 / 3 + 8 * e / 3) ≤ S → S ^ 2 ≤ n → Fits e b (c * lg n ^ k) n S := by
  have hF := up_pow (e := e ^ 2 / 100) (by positivity)
  have ex : ∀ {i : ℕ}, i ≤ sd e → 11 / 4 * e ≤ 3 * e - i * e ^ 2 / 4 := fun hi => J_exp he (by linarith) hi
  have hJ : ∀ {i : ℕ}, i ≤ sd e → Pw (fun n => up (3 * e - i * e ^ 2 / 4) n) (3 * e - i * e ^ 2 / 4) := fun hi => up_pow (by have := ex hi; linarith)
  obtain ⟨-, d2, -⟩ := sd_spec he (by linarith)
  have dd := ex le_rfl
  obtain ⟨n₁, -, b1⟩ := Ll.nat (f := fun _ => 1) (g := up (e ^ 2 / 100)) (by simpa only [Nat.cast_one] using Pw.one.ll hF (by positivity)) c k
  obtain ⟨n₂, -, b2⟩ := Ll.nat (f := fun n => up (e ^ 2 / 100) n ^ 2) (g := up (3 * e - sd e * e ^ 2 / 4)) (by simpa only [Nat.cast_pow] using (hF.pow 2).ll (hJ le_rfl) (by push_cast; nlinarith)) c k
  have b3 : ∀ i : ℕ, ∃ n₀ : ℕ, i < sd e → ∀ n, n₀ ≤ n → c * lg n ^ k * (up (e ^ 2 / 100) n ^ 4 * up (3 * e - (i + 1 : ℕ) * e ^ 2 / 4) n) ≤ up (3 * e - i * e ^ 2 / 4) n := fun i => by
    by_cases hi : i < sd e
    · obtain ⟨m, -, h⟩ := Ll.nat (f := fun n => up (e ^ 2 / 100) n ^ 4 * up (3 * e - (i + 1 : ℕ) * e ^ 2 / 4) n) (g := up (3 * e - i * e ^ 2 / 4))
        (by simpa only [Nat.cast_mul, Nat.cast_pow] using ((hF.pow 4).mul (hJ hi)).ll (hJ hi.le) (by push_cast; nlinarith)) c k
      exact ⟨m, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose m₃ b3 using b3
  obtain ⟨n₄, -, b4⟩ := Ll.nat (f := fun n => up (e ^ 2 / 100) n * up (3 * e - (0 : ℕ) * e ^ 2 / 4) n) (g := up (1 / 3)) (by simpa only [Nat.cast_mul] using (hF.mul (hJ (Nat.zero_le _))).ll (up_pow (by norm_num)) (by push_cast; nlinarith)) c k
  obtain ⟨n₅, -, b5⟩ := deep_of (f := up (3 * e - sd e * e ^ 2 / 4)) (hJ le_rfl) (B := sd e) (by nlinarith [Nat.cast_nonneg (α := ℝ) (sd e)])
  obtain ⟨n₆, -, b6⟩ := deep_of hF hb
  obtain ⟨n₇, -, b7⟩ := Ll.nat (f := fun n => up (e ^ 2 / 100) n ^ 3 * up (3 * e - (0 : ℕ) * e ^ 2 / 4) n) (g := up (4 * e))
    (by simpa only [Nat.cast_mul, Nat.cast_pow] using ((hF.pow 3).mul (hJ (Nat.zero_le _))).ll (up_pow (by linarith)) (by push_cast; nlinarith)) (2 * c) k
  obtain ⟨n₈, -, b8⟩ := (Pw.one.ll (Pw.self (1 / 6)) (by norm_num)).large (fun _ _ => zero_le_one) (fun _ _ => by positivity) (2 * c) k
  obtain ⟨n₉, -, b9⟩ := (Pw.one.ll (Pw.self (8 * e)) (by linarith)).large (fun _ _ => zero_le_one) (fun _ _ => by positivity) 2 0
  refine ⟨max (max (max 9 n₁) (max n₂ ((Finset.range (sd e)).sup m₃))) (max (max (max n₄ n₅) (max n₆ n₇)) (max n₈ n₉)), by omega, fun n S hn hx h => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have b1 := b1 n (by omega)
  have b2 := b2 n (by omega)
  have b4 := b4 n (by omega)
  have b5 := b5 n (by omega)
  have b6 := b6 n (by omega)
  have b7 := b7 n (by omega)
  have b8 := b8 n (by omega)
  have b9 := b9 n (by omega)
  rw [mul_one] at b1 b8 b9
  rw [pow_zero, mul_one] at b9
  have third : (n : ℝ) ^ (1 / 3 : ℝ) ≤ S := (Real.rpow_le_rpow_of_exponent_le n1 (by linarith)).trans hx
  have hS2 : 2 ≤ S := by
    have h8 : (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have : (2 : ℝ) ≤ S := by
      refine le_trans ?_ third
      rw [h8]
      exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (by omega : 8 ≤ n)) (by norm_num)
    exact_mod_cast this
  have hS : 1 ≤ S := by omega
  have cube : 2 * n ≤ S ^ 3 := by
    have : ((2 * n : ℕ) : ℝ) ≤ ((S ^ 3 : ℕ) : ℝ) := by
      push_cast
      calc (2 : ℝ) * n ≤ (n : ℝ) ^ (8 * e) * n := mul_le_mul_of_nonneg_right b9 n0.le
        _ = (n : ℝ) ^ (1 + 8 * e) := by rw [Real.rpow_add n0, Real.rpow_one, mul_comm]
        _ = ((n : ℝ) ^ (1 / 3 + 8 * e / 3)) ^ (3 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]; congr 1; push_cast; ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hx 3
    exact_mod_cast this
  have z := sizes hS2 h cube
  have js := Js_large hn1 hS h hx
  have l1 : 1 ≤ lg n := Nat.le_add_left _ _
  have two : 2 ≤ c * lg n ^ k := hc.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos l1))
  have in1 : c * lg n ^ k * (up (e ^ 2 / 100) n ^ 3 * up (3 * e - (0 : ℕ) * e ^ 2 / 4) n) ≤ aboveJs n S := by
    have e1 : 2 * c * lg n ^ k * (up (e ^ 2 / 100) n ^ 3 * up (3 * e - (0 : ℕ) * e ^ 2 / 4) n) = 2 * (c * lg n ^ k * (up (e ^ 2 / 100) n ^ 3 * up (3 * e - (0 : ℕ) * e ^ 2 / 4) n)) := by ring
    have b7' := b7.trans js
    rw [e1] at b7'
    exact Nat.le_of_mul_le_mul_left b7' (by norm_num)
  have ok : (abovePar e n S).Ok (c * lg n ^ k) := by
    refine ⟨⟨hS, one_le_up hn1, fun i => one_le_up hn1, (Nat.le_self_pow (by norm_num) S).trans h⟩, b1, b2, fun i hi => b3 i hi n ?_, b4.trans (up_le third), ?_, z.grid, (min_le_left _ _).trans (Few.root_price hS)⟩
    · have : m₃ i ≤ (Finset.range (sd e)).sup m₃ := Finset.le_sup (Finset.mem_range.2 hi)
      omega
    · refine le_trans (Nat.mul_le_mul_left 2 (Nat.ceil_le.2 (div_le_self n0.le ?_))) b5
      exact one_le_pow₀ (by exact_mod_cast hS)
  refine ⟨z, ok, Ind.right_stage ok two in1 ?_ b, by show n < up (e ^ 2 / 100) n ^ b; omega, b6.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hS)), (Nat.le_mul_of_pos_left _ (by omega)).trans in1⟩
  -- `J_* ≤ 1 + √S`
  show c * lg n ^ k * aboveJs n S ≤ S
  have s1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have r1 : (1 : ℝ) ≤ aboveR n S := by exact_mod_cast z.R1
  have t1 : (aboveJs n S : ℝ) ≤ 2 * √S := by
    have a1 : (aboveJs n S : ℝ) ≤ √((S : ℝ) / aboveR n S) + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
    have a2 : √((S : ℝ) / aboveR n S) ≤ √S := Real.sqrt_le_sqrt (div_le_self (by linarith) r1)
    have a3 : 1 ≤ √(S : ℝ) := Real.one_le_sqrt.2 s1
    linarith
  have t2 : (n : ℝ) ^ (1 / 6 : ℝ) ≤ √S := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) third)
    rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]; norm_num
  have : ((c * lg n ^ k * aboveJs n S : ℕ) : ℝ) ≤ S := by
    push_cast
    calc (c : ℝ) * (lg n : ℝ) ^ k * aboveJs n S ≤ c * (lg n : ℝ) ^ k * (2 * √S) := mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = 2 * c * (lg n : ℝ) ^ k * √S := by ring
      _ ≤ √S * √S := mul_le_mul_of_nonneg_right (b8.trans t2) (Real.sqrt_nonneg _)
      _ = S := Real.mul_self_sqrt (by linarith)
  exact_mod_cast this

end RangeLIS.Curve.Above
