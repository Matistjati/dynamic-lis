import RangeLIS.PaperText.QFile
import RangeLIS.PaperText.EBelow

/-!
# The final theorem for free `S`

* `times_of`: the two accounts in the words of the text, with one bound for assignments and another one for queries.
* `size_real`: `R⁴ + ⌊√(n/S)⌋ ≤ 17 ((n/S²)⁴ + √(n/S))`.
* `power_fit`: for `3/7 ≤ α ≤ 1` and `n ≥ 2` the number `S = ⌈n^α⌉` satisfies `Fit n S`, and `power_real` has the powers of `n`.
* **`trade_text`, `trade_powers`, `thm_trade`**: `ThmTrade srv St` for every file with `FileQ srv St`.
-/

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Frame (TermOps EpochOps epochOps joinT)
open RangeLIS.BelowHalf.Account (bigC)
open RangeLIS.BelowHalf.Odds (tapes numBits numBits_le)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.E (Adversary arr length_arr policy policy_valid toEvent run_eq right_of_exact assignTimes lg_le_log error_le prob_up Done first_assigns updSteps_eq)

theorem times_of {U Q : ℕ} {L : List Done} (h : Within U Q (L.map toEvent)) :
    (∀ k : ℕ, ((assignTimes L).take k).sum ≤ k * U) ∧ ∀ e ∈ L, ∀ l r, e.op = .report l r → e.steps ≤ Q := by
  refine ⟨fun k => ?_, fun e he l r hl => h.2 _ (List.mem_map.2 ⟨toEvent e, List.mem_filter.2 ⟨List.mem_map_of_mem he, by simp only [toEvent, hl]; rfl⟩, rfl⟩)⟩
  obtain ⟨i, hi⟩ := first_assigns L k
  have b := h.1 i
  rw [← List.map_take, (updSteps_eq _).1, (updSteps_eq _).2, ← hi] at b
  exact b.trans (Nat.mul_le_mul_right _ (List.length_take_le ..))

/-! ### The numbers -/

theorem size_real {n S : ℕ} (h : Sized n S) : (sizeA n S : ℝ) ≤ 17 * (((n : ℝ) / (S : ℝ) ^ 2) ^ 4 + √((n : ℝ) / S)) := by
  have S0 : (0 : ℝ) < S := by exact_mod_cast (by have := h.S_two; omega : 0 < S)
  have q1 : (1 : ℝ) ≤ √((n : ℝ) / S) := by
    rw [Real.one_le_sqrt, one_le_div S0]; exact_mod_cast h.S_le
  have q2 : ((Nat.sqrt (n / S) : ℕ) : ℝ) ≤ √((n : ℝ) / S) := (Real.nat_sqrt_le_real_sqrt).trans (Real.sqrt_le_sqrt Nat.cast_div_le)
  set x : ℝ := (n : ℝ) / (S : ℝ) ^ 2 with hx
  have x0 : 0 ≤ x := by positivity
  have r1 : (sizeR n S : ℝ) ≤ x + 1 := by
    have t : (sizeR n S : ℝ) * (S : ℝ) ^ 2 ≤ n + (S : ℝ) ^ 2 := by exact_mod_cast h.tight
    have S2 : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
    rw [hx, div_add_one S2.ne', le_div_iff₀ S2]; exact t
  have r4 : (sizeR n S : ℝ) ^ 4 ≤ 16 * (x ^ 4 + 1) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) r1 4).trans ?_
    rcases le_total x 1 with c | c
    · have : (x + 1) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      have : 0 ≤ x ^ 4 := by positivity
      linarith
    · have : (x + 1) ^ 4 ≤ (2 * x) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      rw [mul_pow] at this
      linarith
  have e : (sizeA n S : ℝ) = (sizeR n S : ℝ) ^ 4 + ((Nat.sqrt (n / S) : ℕ) : ℝ) := by unfold sizeA; push_cast; ring
  have x4 : 0 ≤ x ^ 4 := by positivity
  rw [e]
  linarith

theorem power_fit {α : ℝ} (h1 : 3 / 7 ≤ α) (h2 : α ≤ 1) {n : ℕ} (hn : 2 ≤ n) : Fit n ⌈(n : ℝ) ^ α⌉₊ := by
  have n1 : (1 : ℝ) < n := by exact_mod_cast hn
  have up := Nat.le_ceil ((n : ℝ) ^ α)
  refine ⟨?_, ?_, ?_⟩
  · refine Nat.succ_le_of_lt (Nat.lt_ceil.2 ?_)
    rw [Nat.cast_one]; exact Real.one_lt_rpow n1 (by linarith)
  · refine Nat.ceil_le.2 ?_
    calc (n : ℝ) ^ α ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le n1.le h2
      _ = n := Real.rpow_one _
  · have : (n : ℝ) ^ 3 ≤ ((⌈(n : ℝ) ^ α⌉₊ : ℕ) : ℝ) ^ 7 := by
      calc (n : ℝ) ^ 3 = ((n : ℝ) ^ (3 / 7 : ℝ)) ^ 7 := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 7 : ℝ)), ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]; norm_num
        _ ≤ _ := pow_le_pow_left₀ (by positivity) ((Real.rpow_le_rpow_of_exponent_le n1.le h1).trans up) 7
    exact_mod_cast this

/-- The two bounds for `S = ⌈n^α⌉`, as powers of `n`. -/
theorem power_real {α : ℝ} (h1 : 3 / 7 ≤ α) {n : ℕ} (hn : 2 ≤ n) : let S := ⌈(n : ℝ) ^ α⌉₊
    (S : ℝ) ≤ 2 * (n : ℝ) ^ α ∧ ((n : ℝ) / (S : ℝ) ^ 2) ^ 4 + √((n : ℝ) / S) ≤ 2 * (n : ℝ) ^ max (4 - 8 * α) ((1 - α) / 2) := by
  intro S
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have n0 : (0 : ℝ) < n := by linarith
  have p1 : 1 ≤ (n : ℝ) ^ α := Real.one_le_rpow n1 (by linarith)
  have p0 : 0 < (n : ℝ) ^ α := by linarith
  have up : (n : ℝ) ^ α ≤ (S : ℝ) := Nat.le_ceil _
  have dn : (S : ℝ) < (n : ℝ) ^ α + 1 := Nat.ceil_lt_add_one p0.le
  refine ⟨by linarith, ?_⟩
  have a : ((n : ℝ) / (S : ℝ) ^ 2) ^ 4 ≤ (n : ℝ) ^ max (4 - 8 * α) ((1 - α) / 2) := by
    calc ((n : ℝ) / (S : ℝ) ^ 2) ^ 4 ≤ ((n : ℝ) / ((n : ℝ) ^ α) ^ 2) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left n0.le (by positivity) (pow_le_pow_left₀ p0.le up 2)) 4
      _ = (n : ℝ) ^ (4 - 8 * α) := by
          have e : (n : ℝ) / ((n : ℝ) ^ α) ^ 2 = (n : ℝ) ^ (1 - 2 * α) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ α), ← Real.rpow_mul n0.le, Real.rpow_sub n0, Real.rpow_one]
            congr 2; push_cast; ring
          rw [e, ← Real.rpow_natCast, ← Real.rpow_mul n0.le]
          congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le n1 (le_max_left _ _)
  have b : √((n : ℝ) / S) ≤ (n : ℝ) ^ max (4 - 8 * α) ((1 - α) / 2) := by
    calc √((n : ℝ) / S) ≤ √((n : ℝ) / (n : ℝ) ^ α) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left n0.le p0 up)
      _ = (n : ℝ) ^ ((1 - α) / 2) := by
          have e : (n : ℝ) / (n : ℝ) ^ α = (n : ℝ) ^ (1 - α) := by rw [Real.rpow_sub n0, Real.rpow_one]
          rw [e, Real.sqrt_eq_rpow, ← Real.rpow_mul n0.le]
          congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le n1 (le_max_right _ _)
  linarith

/-! ### One run -/

/-- **From the costs in natural numbers to the words of the theorem.** -/
theorem bounds_of {V : Service (List Bool)} {St : Stored} {B D : ℝ} {p a n Λ S T : ℕ} {U W : ℝ} (hn : 2 ≤ n) (Ba : B ≤ a)
    (costs : ∀ A : List ℤ, A.length = n → Costs V St Λ S T A)
    (right : ∀ A : List ℤ, A.length = n → ∀ π : Policy, π.Valid n → 1 - 1 / (64 * ((n : ℝ) + 2)) ^ (a + 1) ≤ prob (tapes (numBits a a n)) fun bits => ∀ s ≤ n ^ a, Exact A π s (V.play bits A π s))
    (hΛ : 34 * (Λ : ℝ) ≤ D * Real.logb 2 n ^ p) (hU : (S : ℝ) ≤ 34 * U) (hW : (T : ℝ) ≤ 34 * W) : Bounds V St B D p a n U W := by
  intro A adv valid run
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have U0 : 0 ≤ U := by have : (0 : ℝ) ≤ S := Nat.cast_nonneg _; linarith
  have W0 : 0 ≤ W := by have : (0 : ℝ) ≤ T := Nat.cast_nonneg _; linarith
  have Λ0 : (0 : ℝ) ≤ Λ := Nat.cast_nonneg _
  have len : (arr n A).length = n := length_arr
  obtain ⟨c1, c2⟩ := costs (arr n A) len
  have vp : (policy adv).Valid (arr n A).length := by rw [len]; exact policy_valid valid
  have same : ∀ w t, V.play w (arr n A) (policy adv) t = (run w t).map toEvent := fun w t => run_eq V adv t _ A []
  have lift : ∀ {x : ℕ} {X : ℝ}, 0 ≤ X → (x : ℝ) ≤ 34 * X → ((Λ * x : ℕ) : ℝ) ≤ D * X * Real.logb 2 n ^ p := fun {x X} X0 hx => by
    rw [Nat.cast_mul]
    calc (Λ : ℝ) * x ≤ Λ * (34 * X) := mul_le_mul_of_nonneg_left hx Λ0
      _ = 34 * Λ * X := by ring
      _ ≤ D * Real.logb 2 n ^ p * X := mul_le_mul_of_nonneg_right hΛ X0
      _ = _ := by ring
  have liftn : ((Λ * n : ℕ) : ℝ) ≤ D * n * Real.logb 2 n ^ p := lift (Nat.cast_nonneg _) (by linarith)
  refine ⟨fun t ht => ?_, fun w _ => ⟨?_, fun t => ?_⟩⟩
  · have ta : t ≤ n ^ a := by
      have : (t : ℝ) ≤ ((n ^ a : ℕ) : ℝ) := by
        push_cast; rw [← Real.rpow_natCast]; exact ht.trans (Real.rpow_le_rpow_of_exponent_le n1 Ba)
      exact_mod_cast this
    refine le_trans (sub_le_sub_left (error_le hn Ba) 1) ((right (arr n A) len (policy adv) (policy_valid valid)).trans (prob_up _ fun w ex => ?_))
    have := ex t ta
    unfold Exact at this
    rw [same] at this
    exact right_of_exact V valid t _ A [] this
  · have := c1 w
    rw [len] at this
    exact (Nat.cast_le.2 this).trans liftn
  · obtain ⟨b1, b2⟩ := c2 w (policy adv) vp t
    rw [same] at b1
    rw [len] at b2
    obtain ⟨t1, t2⟩ := times_of b1
    refine ⟨⟨_, liftn, b2⟩, fun x hx l r hl => (Nat.cast_le.2 (t2 x hx l r hl)).trans (lift W0 hW), fun t' => (Nat.cast_le.2 (t1 t')).trans ?_⟩
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (lift U0 hU) (Nat.cast_nonneg _)

/-! ### The theorem -/

/-- The constant of all `O(·)`. -/
noncomputable def bigD (K e a : ℕ) : ℝ := ((170 * bigC K e a a * 3 ^ (e + 2) + 128 * (2 * a + a + 12) * 9 : ℕ) : ℝ)

theorem bits_le (K e a : ℕ) {n : ℕ} (hn : 2 ≤ n) : (numBits a a n : ℝ) ≤ bigD K e a * Real.logb 2 n ^ 2 := by
  obtain ⟨l1, l2⟩ := lg_le_log hn
  calc ((numBits a a n : ℕ) : ℝ) ≤ ((128 * (2 * a + a + 12) * (Nat.log 2 (n + 2) + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_le.2 (numBits_le a a n)
    _ = 128 * (2 * a + a + 12) * ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
    _ ≤ 128 * (2 * a + a + 12) * (3 * Real.logb 2 n) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) l1 2) (by positivity)
    _ = ((128 * (2 * a + a + 12) * 9 : ℕ) : ℝ) * Real.logb 2 n ^ 2 := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_left _ _)) (by positivity)

theorem lam_le (K e a : ℕ) {n : ℕ} (hn : 2 ≤ n) : 34 * ((5 * lam K e a a n : ℕ) : ℝ) ≤ bigD K e a * Real.logb 2 n ^ (e + 2) := by
  obtain ⟨l1, l2⟩ := lg_le_log hn
  calc 34 * ((5 * lam K e a a n : ℕ) : ℝ) = 170 * bigC K e a a * ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ^ (e + 2) := by unfold lam PivotAlg.lg; push_cast; ring
    _ ≤ 170 * bigC K e a a * (3 * Real.logb 2 n) ^ (e + 2) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) l1 _) (by positivity)
    _ = ((170 * bigC K e a a * 3 ^ (e + 2) : ℕ) : ℝ) * Real.logb 2 n ^ (e + 2) := by rw [mul_pow]; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right _ _)) (by have : 0 ≤ Real.logb 2 n := by linarith
                                                                                   positivity)

variable {srv : Index (List Bool) → Service (List Bool)} {St : EpochOps → StoredQ}

/-- The theorem for one pair `n`, `S`. -/
theorem trade_one (hS : FileQ srv St) {a : ℕ} (P : Parts a a) {B : ℝ} (Ba : B ≤ a) {n S : ℕ} (fit : Fit n S) {U W : ℝ} (hU : (S : ℝ) ≤ 34 * U) (hW : (sizeA n S : ℝ) ≤ 34 * W) :
    let K := (P.K + 1) * 2 ^ 28; let e := P.e + 3
    Bounds (textQ srv P.leaf P.low P.high K e a a S) (St (epochQ P.leaf P.low P.high) K e a a S) B (bigD K e a) (e + 2) a n U W := by
  intro K e
  have n2 : 2 ≤ n := fit.two.trans fit.le
  have hK : 2 ^ 28 ≤ K := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine bounds_of n2 Ba (fun A hA => ?_) (fun A hA π hπ => ?_) (lam_le K e a n2) hU hW
  · subst hA; exact hS.costs _ K e a a S A hK fit
  · subst hA
    exact hS.right _ K e a a S A (indexQ_right (epoch_good (join_good P)) A (by omega) fit (limits_enough P.K P.e (sized fit))) π hπ

/-- **`ThmTrade`**: the theorem for the whole program, for every file with `FileQ` and all parts with their contracts. -/
theorem thm_trade (hS : FileQ srv St) : ThmTrade srv St := by
  intro leaf low high parts B hB
  obtain ⟨P, rfl, rfl, rfl⟩ := parts ⌈B⌉₊ ⌈B⌉₊
  have Ba : B ≤ (⌈B⌉₊ : ℕ) := Nat.le_ceil B
  set K := (P.K + 1) * 2 ^ 28 with hK
  refine ⟨⟨K, P.e + 3, P.e + 3 + 2, bigD K (P.e + 3) ⌈B⌉₊, fun n S fit => ?_⟩, ⟨K, P.e + 3, P.e + 3 + 2, bigD K (P.e + 3) ⌈B⌉₊, fun α h1 h2 n hn => ?_⟩⟩
  · have r := size_real (sized fit)
    refine ⟨bits_le _ _ _ (fit.two.trans fit.le), trade_one hS P Ba fit ?_ (r.trans ?_)⟩
    · have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
      linarith
    · have : (0 : ℝ) ≤ ((n : ℝ) / (S : ℝ) ^ 2) ^ 4 + √((n : ℝ) / S) := by positivity
      linarith
  · have fit := power_fit h1 h2 hn
    obtain ⟨p1, p2⟩ := power_real h1 hn
    have r := size_real (sized fit)
    refine ⟨bits_le _ _ _ hn, trade_one hS P Ba fit ?_ ?_⟩
    · have : (0 : ℝ) ≤ (n : ℝ) ^ α := by positivity
      linarith
    · linarith

/-- With the library's file, and with the file of the text. -/
theorem thm_trade_lib : ThmTrade service StoresQ := thm_trade libFileQ
theorem thm_trade_text : ThmTrade TextFile.serviceT StoresTQ := thm_trade textFileQ

end RangeLIS.PaperText.Below.Trade
