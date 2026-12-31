import RangeLIS.PaperText.XGrowInner
import RangeLIS.PaperText.XGrowMem

/-!
# Paper 2 for lists of any length

**`grow_trade`** (`GrowTrade`, cor:growth-below): `grow_all` for `listTrade`, with `ListTradePowers` for `2 B` and `2 ℓ` places.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.BelowHalf.Odds (tapes numBits mem_tapes)
open RangeLIS.Headline (prob)

/-- The logarithm that bounds all others: `log₂ (4ℓ)`. -/
noncomputable def bigLog (ℓ : ℕ) : ℝ := Real.logb 2 (4 * ℓ)

theorem bigLog_ge {ℓ : ℕ} (h : 1 ≤ ℓ) : 1 ≤ bigLog ℓ := by
  have : (1 : ℝ) ≤ ℓ := by exact_mod_cast h
  rw [bigLog, Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; linarith

theorem log_big {ℓ ℓ' : ℕ} (h : 1 ≤ ℓ') (h' : ℓ' ≤ 2 * ℓ) : 0 ≤ Real.logb 2 ((2 * ℓ' : ℕ) : ℝ) ∧ Real.logb 2 ((2 * ℓ' : ℕ) : ℝ) ≤ bigLog ℓ := by
  have h1 : (1 : ℝ) ≤ ℓ' := by exact_mod_cast h
  have h2 : (ℓ' : ℝ) ≤ 2 * ℓ := by exact_mod_cast h'
  push_cast
  exact ⟨Real.logb_nonneg (by norm_num) (by linarith), Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)⟩

/-- `ℓ ≤ 2 x` and `x ≥ 2`: "all logarithms grow by a constant factor". -/
theorem big_le {ℓ x : ℕ} (h1 : 1 ≤ ℓ) (hx : 2 ≤ x) (h : ℓ ≤ 2 * x) : bigLog ℓ ≤ 4 * Real.logb 2 x := by
  have l1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast h1
  have x2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have h' : (ℓ : ℝ) ≤ 2 * x := by exact_mod_cast h
  have p : 4 * (ℓ : ℝ) ≤ (x : ℝ) ^ 4 := by
    have : (2 : ℝ) ^ 3 ≤ (x : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) x2 3
    nlinarith
  calc bigLog ℓ ≤ Real.logb 2 ((x : ℝ) ^ 4) := Real.logb_le_logb_of_le (by norm_num) (by linarith) p
    _ = _ := by rw [Real.logb_pow]; norm_num

theorem one_logb {x : ℕ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  have : (2 : ℝ) ≤ x := by exact_mod_cast hx
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact this

/-- `ℓ ≤ 2 x`: "all powers grow by a constant factor". -/
theorem pow_double {ℓ x : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (h : ℓ ≤ 2 * x) : ((2 * ℓ : ℕ) : ℝ) ^ γ ≤ 4 * (x : ℝ) ^ γ := by
  have h' : ((2 * ℓ : ℕ) : ℝ) ≤ 4 * x := by exact_mod_cast (by omega : 2 * ℓ ≤ 4 * x)
  calc ((2 * ℓ : ℕ) : ℝ) ^ γ ≤ (4 * (x : ℝ)) ^ γ := Real.rpow_le_rpow (Nat.cast_nonneg _) h' h0
    _ = 4 ^ γ * (x : ℝ) ^ γ := Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    _ ≤ 4 * (x : ℝ) ^ γ := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h1).trans_eq (Real.rpow_one 4)) (by positivity)

/-- "The insertions and deletions since the last build pay for the next one." -/
theorem trade_pay {ℓ ℓ' cost β C : ℕ} {D : ℝ} (hD : 0 ≤ D) (h1 : 1 ≤ ℓ) (h1' : 1 ≤ ℓ') (h : ℓ' ≤ 2 * ℓ) (hc : cost ≤ 2000 * (2 * ℓ')) (hβ : (β : ℝ) ≤ D * Real.logb 2 ((2 * ℓ' : ℕ) : ℝ) ^ 2) :
    120 * (ℓ : ℝ) + (D * ((2 * ℓ' : ℕ) : ℝ) * Real.logb 2 ((2 * ℓ' : ℕ) : ℝ) ^ C + (ℓ' + cost + 2 * β + 4)) ≤ ((ℓ / 2 + 1 : ℕ) : ℝ) * ((17000 + 12 * D) * bigLog ℓ ^ (C + 2)) := by
  obtain ⟨g0, g1⟩ := log_big h1' h
  have L1 := bigLog_ge h1
  set L := bigLog ℓ
  set g := Real.logb 2 ((2 * ℓ' : ℕ) : ℝ)
  have l1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast h1
  have l2 : (ℓ' : ℝ) ≤ 2 * ℓ := by exact_mod_cast h
  have c2 : (cost : ℝ) ≤ 8000 * ℓ := by exact_mod_cast (by omega : cost ≤ 8000 * ℓ)
  have half : (ℓ : ℝ) ≤ 2 * ((ℓ / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ℓ ≤ 2 * (ℓ / 2 + 1))
  have p1 : g ^ C ≤ L ^ (C + 2) := (pow_le_pow_left₀ g0 g1 C).trans (pow_le_pow_right₀ L1 (by omega))
  have p2 : g ^ 2 ≤ L ^ (C + 2) := (pow_le_pow_left₀ g0 g1 2).trans (pow_le_pow_right₀ L1 (by omega))
  have p3 : 1 ≤ L ^ (C + 2) := one_le_pow₀ L1
  set Z := L ^ (C + 2)
  have e1 : D * ((2 * ℓ' : ℕ) : ℝ) * g ^ C ≤ D * (4 * ℓ) * Z := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left (by push_cast; linarith) hD) p1 (by positivity) (by positivity)
  have e2 : 2 * (β : ℝ) ≤ 2 * D * ℓ * Z := by
    have : D * g ^ 2 ≤ D * Z := mul_le_mul_of_nonneg_left p2 hD
    have : D * Z ≤ D * Z * ℓ := le_mul_of_one_le_right (by positivity) l1
    linarith
  have e3 : (ℓ : ℝ) ≤ ℓ * Z := le_mul_of_one_le_right (by linarith) p3
  calc _ ≤ (8200 + 6 * D) * (ℓ * Z) := by linarith
    _ ≤ (8500 + 6 * D) * (ℓ * Z) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (8500 + 6 * D) * (2 * ((ℓ / 2 + 1 : ℕ) : ℝ) * Z) := by gcongr
    _ = _ := by ring

theorem gamma_facts {α : ℝ} (h1 : 3 / 7 ≤ α) (h2 : α ≤ 1) : 0 ≤ max (4 - 8 * α) ((1 - α) / 2) ∧ max (4 - 8 * α) ((1 - α) / 2) ≤ 1 :=
  ⟨le_max_of_le_right (by linarith), max_le (by linarith) (by linarith)⟩

/-- The structures of paper 2 keep what `grow_all` asks for. -/
theorem trade_grows {B D : ℝ} {K e C : ℕ} (hD : 0 ≤ D) (hB : 1 ≤ B) {α : ℝ} (h1 : 3 / 7 ≤ α) (h2 : α ≤ 1) {n : ℕ} (hn : 2 ≤ n) (b : ℤ) (X : ℕ)
    (H : ∀ N : ℕ, 2 ≤ N → (numBits (⌈2 * B⌉₊ + 3) (⌈2 * B⌉₊ + 3) (2 * slotN N) : ℝ) ≤ D * Real.logb 2 N ^ 2 ∧
      ListBounds (listTrade K e (⌈2 * B⌉₊ + 3) (⌈2 * B⌉₊ + 3) ⌈(N : ℝ) ^ α⌉₊ N b) (ListStores K e (⌈2 * B⌉₊ + 3) (⌈2 * B⌉₊ + 3) ⌈(N : ℝ) ^ α⌉₊ N b) b (2 * B) D C (numBits (⌈2 * B⌉₊ + 3) (⌈2 * B⌉₊ + 3) (2 * slotN N)) N ((N : ℝ) ^ α) ((N : ℝ) ^ max (4 - 8 * α) ((1 - α) / 2))) :
    let c : ℝ := 4 ^ (C + 2) * (40000 + 32 * D); let γ := max (4 - 8 * α) ((1 - α) / 2)
    Grows (fun ℓ => botV (ofService (Below.Trade.tradeText K e (⌈2 * B⌉₊ + 3) (⌈2 * B⌉₊ + 3) (4 * ⌈((2 * ℓ : ℕ) : ℝ) ^ α⌉₊))) b) (fun ℓ => bitsT (⌈2 * B⌉₊ + 3) (2 * ℓ)) n (b < ·) (fun _ => true) X ⌊(n : ℝ) ^ B⌋₊ ⌊4 * D * Real.logb 2 X ^ 2⌋₊
      (((2 * n : ℕ) : ℝ) ^ (-(2 * B))) (fun ℓ => D * ((2 * ℓ : ℕ) : ℝ) * Real.logb 2 ((2 * ℓ : ℕ) : ℝ) ^ C) (fun ℓ => D * ((2 * ℓ : ℕ) : ℝ) ^ α * Real.logb 2 ((2 * ℓ : ℕ) : ℝ) ^ C) (fun ℓ => D * ((2 * ℓ : ℕ) : ℝ) ^ γ * Real.logb 2 ((2 * ℓ : ℕ) : ℝ) ^ C)
      (fun ℓ => (17000 + 12 * D) * bigLog ℓ ^ (C + 2)) (fun m => c * ((max n m : ℕ) : ℝ) ^ α * Real.logb 2 ((max n m : ℕ) : ℝ) ^ (C + 2)) (fun m => c * ((max n m : ℕ) : ℝ) ^ γ * Real.logb 2 ((max n m : ℕ) : ℝ) ^ (C + 2)) := by
  intro c γ
  obtain ⟨γ0, γ1⟩ := gamma_facts h1 h2
  -- one bound for updates and queries
  have up : ∀ (x : ℝ), 0 ≤ x → x ≤ 1 → ∀ ℓ m : ℕ, Near n ℓ m → D * ((2 * ℓ : ℕ) : ℝ) ^ x * Real.logb 2 ((2 * ℓ : ℕ) : ℝ) ^ C + 1 + (17000 + 12 * D) * bigLog ℓ ^ (C + 2) ≤ c * ((max n m : ℕ) : ℝ) ^ x * Real.logb 2 ((max n m : ℕ) : ℝ) ^ (C + 2) := fun x hx hx' ℓ m hm => by
    have l1 : 1 ≤ ℓ := by have := hm.1; omega
    have x2 : 2 ≤ max n m := le_max_of_le_left hn
    obtain ⟨g0, g1⟩ := log_big l1 (by omega : ℓ ≤ 2 * ℓ)
    have L1 := bigLog_ge l1
    have L2 := big_le l1 x2 hm.2
    have y1 := one_logb x2
    set y := Real.logb 2 ((max n m : ℕ) : ℝ)
    have w1 : (1 : ℝ) ≤ ((max n m : ℕ) : ℝ) ^ x := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ max n m)) hx
    have w2 := pow_double (γ := x) hx hx' hm.2
    set w := ((max n m : ℕ) : ℝ) ^ x
    have p1 : Real.logb 2 ((2 * ℓ : ℕ) : ℝ) ^ C ≤ bigLog ℓ ^ (C + 2) := (pow_le_pow_left₀ g0 g1 C).trans (pow_le_pow_right₀ L1 (by omega))
    have p2 : bigLog ℓ ^ (C + 2) ≤ 4 ^ (C + 2) * y ^ (C + 2) := (pow_le_pow_left₀ (by linarith) L2 _).trans_eq (mul_pow _ _ _)
    have p3 : 1 ≤ bigLog ℓ ^ (C + 2) := one_le_pow₀ L1
    set Z := bigLog ℓ ^ (C + 2)
    have e1 : D * ((2 * ℓ : ℕ) : ℝ) ^ x * Real.logb 2 ((2 * ℓ : ℕ) : ℝ) ^ C ≤ D * (4 * w) * Z := mul_le_mul (mul_le_mul_of_nonneg_left w2 hD) p1 (by positivity) (by positivity)
    have e2 : Z ≤ w * Z := le_mul_of_one_le_left (by linarith) w1
    calc _ ≤ D * (4 * w) * Z + (17001 + 12 * D) * Z := by linarith
      _ ≤ D * (4 * w) * Z + (17001 + 12 * D) * (w * Z) := by gcongr
      _ = (17001 + 16 * D) * w * Z := by ring
      _ ≤ (40000 + 32 * D) * w * Z := by gcongr <;> norm_num
      _ ≤ (40000 + 32 * D) * w * (4 ^ (C + 2) * y ^ (C + 2)) := by gcongr
      _ = _ := by simp only [c]; ring
  have R0 : ∀ ℓ : ℕ, n ≤ ℓ → 0 ≤ (17000 + 12 * D) * bigLog ℓ ^ (C + 2) := fun ℓ hℓ => by
    have := bigLog_ge (by omega : 1 ≤ ℓ)
    positivity
  have bits : ∀ ℓ : ℕ, n ≤ ℓ → (bitsT (⌈2 * B⌉₊ + 3) (2 * ℓ)).val = numBits (⌈2 * B⌉₊ + 3) (⌈2 * B⌉₊ + 3) (2 * slotN (2 * ℓ)) ∧ (bitsT (⌈2 * B⌉₊ + 3) (2 * ℓ)).cost ≤ 2000 * (2 * ℓ) := fun ℓ hℓ => bitsT_spec _ (by omega)
  refine ⟨by omega, fun ℓ h _ => ?_, fun ℓ h hX => ?_, fun _ _ => rfl, fun ℓ => ?_, fun ℓ ℓ' h h' hh => ?_, fun ℓ m hm => up α (by linarith) h2 ℓ m hm, fun ℓ m hm => le_trans ?_ (up γ γ0 γ1 ℓ m hm)⟩
  · have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have nl : ((2 * n : ℕ) : ℝ) ≤ ((2 * ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * n ≤ 2 * ℓ)
    have nl' : (n : ℝ) ≤ ((2 * ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * ℓ)
    have T : ((⌊(n : ℝ) ^ B⌋₊ : ℕ) : ℝ) ≤ ((2 * ℓ : ℕ) : ℝ) ^ (2 * B) := by
      refine (Nat.floor_le (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le n1 (by linarith : B ≤ 2 * B)).trans ?_)
      exact Real.rpow_le_rpow (by linarith) nl' (by linarith)
    have I := inner_of_bounds (H (2 * ℓ) (by omega)).2 T
    rw [(bits ℓ h).1]
    refine ⟨fun xs hx hv qs hq hl => le_trans ?_ (I.right xs hx hv qs hq hl), I.start, I.asks, I.rest, I.sum⟩
    have : ((2 * ℓ : ℕ) : ℝ) ^ (-(2 * B)) ≤ ((2 * n : ℕ) : ℝ) ^ (-(2 * B)) := Real.rpow_le_rpow_of_nonpos (by push_cast; linarith) nl (by linarith)
    linarith
  · rw [(bits ℓ h).1]
    refine Nat.le_floor ((H (2 * ℓ) (by omega)).1.trans ?_)
    have X2 : (2 : ℝ) ≤ X := by exact_mod_cast (by omega : 2 ≤ X)
    have lX : ((2 * ℓ : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by
      have : (ℓ : ℝ) ≤ X := by exact_mod_cast hX
      push_cast; nlinarith
    have g1 : Real.logb 2 ((2 * ℓ : ℕ) : ℝ) ≤ 2 * Real.logb 2 X := by
      calc _ ≤ Real.logb 2 ((X : ℝ) ^ 2) := Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < 2 * ℓ)) lX
        _ = _ := by rw [Real.logb_pow]; norm_num
    calc _ ≤ D * (2 * Real.logb 2 X) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_big (by omega) (by omega : ℓ ≤ 2 * ℓ)).1 g1 2) hD
      _ = _ := by ring
  · have : 0 ≤ bigLog ℓ := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | h
      · simp [bigLog]
      · linarith [bigLog_ge h]
    positivity
  · exact trade_pay hD (by omega) (by omega) hh (bits ℓ' h').2 (by rw [(bits ℓ' h').1]; exact (H (2 * ℓ') (by omega)).1)
  · have := R0 ℓ hm.1
    linarith

theorem ListBounds.abs {V : Dyn (List Bool) Arr Edit} {mem : Mem (List Bool) Arr Edit} {b : ℤ} {B D : ℝ} {C bits n : ℕ} {U Q : ℝ} (h : ListBounds V mem b B D C bits n U Q) (L0 : 0 ≤ Real.logb 2 (n : ℝ)) (hU : 0 ≤ U) (hQ : 0 ≤ Q) :
    ListBounds V mem b B |D| C bits n U Q := by
  have big : ∀ x : ℝ, 0 ≤ x → D * x * Real.logb 2 n ^ C ≤ |D| * x * Real.logb 2 n ^ C := fun x hx => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self D) hx) (by positivity)
  intro xs hx hv adv hadv
  obtain ⟨h1, h2⟩ := h xs hx hv adv hadv
  refine ⟨h1, fun w hw => ⟨(h2 w hw).1.trans (big _ (Nat.cast_nonneg n)), fun t => ?_⟩⟩
  obtain ⟨⟨M, m1, m2⟩, h3, h4⟩ := (h2 w hw).2 t
  exact ⟨⟨M, m1.trans (big _ (Nat.cast_nonneg n)), m2⟩, fun x hx' l r hl => (h3 x hx' l r hl).trans (big _ hQ), fun k => (h4 k).trans (mul_le_mul_of_nonneg_left (big _ hU) (Nat.cast_nonneg k))⟩

/-- The first build. -/
theorem trade_start {n cost β C : ℕ} {D : ℝ} (hD : 0 ≤ D) (hn : 2 ≤ n) (hc : cost ≤ 2000 * (2 * n)) (hβ : (β : ℝ) ≤ D * Real.logb 2 ((2 * n : ℕ) : ℝ) ^ 2) :
    D * ((2 * n : ℕ) : ℝ) * Real.logb 2 ((2 * n : ℕ) : ℝ) ^ C + (n + cost + 2 * β + 4) ≤ 4 ^ (C + 2) * (40000 + 32 * D) * n * Real.logb 2 n ^ (C + 2) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨g0, g1⟩ := log_big (by omega : 1 ≤ n) (by omega : n ≤ 2 * n)
  have L1 := bigLog_ge (by omega : 1 ≤ n)
  have L2 := big_le (by omega : 1 ≤ n) hn (by omega : n ≤ 2 * n)
  have p1 : Real.logb 2 ((2 * n : ℕ) : ℝ) ^ C ≤ bigLog n ^ (C + 2) := (pow_le_pow_left₀ g0 g1 C).trans (pow_le_pow_right₀ L1 (by omega))
  have p2 : Real.logb 2 ((2 * n : ℕ) : ℝ) ^ 2 ≤ bigLog n ^ (C + 2) := (pow_le_pow_left₀ g0 g1 2).trans (pow_le_pow_right₀ L1 (by omega))
  have p3 : 1 ≤ bigLog n ^ (C + 2) := one_le_pow₀ L1
  have p4 : bigLog n ^ (C + 2) ≤ 4 ^ (C + 2) * Real.logb 2 n ^ (C + 2) := (pow_le_pow_left₀ (by linarith) L2 _).trans_eq (mul_pow _ _ _)
  have c2 : (cost : ℝ) ≤ 4000 * n := by exact_mod_cast (by omega : cost ≤ 4000 * n)
  set Z := bigLog n ^ (C + 2)
  have e1 : D * ((2 * n : ℕ) : ℝ) * Real.logb 2 ((2 * n : ℕ) : ℝ) ^ C ≤ D * (2 * n) * Z := mul_le_mul (mul_le_mul_of_nonneg_left (by push_cast; exact le_rfl) hD) p1 (by positivity) (by positivity)
  have e2 : 2 * (β : ℝ) ≤ 2 * D * n * Z := by
    have : D * Real.logb 2 ((2 * n : ℕ) : ℝ) ^ 2 ≤ D * Z := mul_le_mul_of_nonneg_left p2 hD
    have : D * Z ≤ D * Z * n := le_mul_of_one_le_right (by positivity) n1
    linarith
  have e3 : (n : ℝ) ≤ n * Z := le_mul_of_one_le_right (by linarith) p3
  calc _ ≤ (4005 + 4 * D) * (n * Z) := by linarith
    _ ≤ (40000 + 32 * D) * (n * Z) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (40000 + 32 * D) * (n * (4 ^ (C + 2) * Real.logb 2 n ^ (C + 2))) := by gcongr
    _ = _ := by ring

/-- The memory of one structure, for fixed requests. -/
theorem mem_fixed {V : Dyn (List Bool) Arr Edit} {mem : Mem (List Bool) Arr Edit} {b : ℤ} {B D : ℝ} {C β N : ℕ} {U Q : ℝ} (h : ListBounds V mem b B D C β N U Q) {u : List Bool} (hu : u ∈ tapes β) {ys : Arr} (hy : ys.length ≤ N) (hv : Vals (b < ·) ys) {rs : List (Op Edit)} (hrs : ∀ q ∈ rs, ListOk (b < ·) q) :
    ∃ M : ℕ, (M : ℝ) ≤ D * N * Real.logb 2 N ^ C ∧ mem u ys rs M := by
  have ok : ∀ seen : List (Option ℕ), ListOk (b < ·) (rs.getD seen.length (.ask 0 0)) := fun seen => by
    rcases Nat.lt_or_ge seen.length rs.length with c | c
    · rw [List.getD_eq_getElem _ _ c]; exact hrs _ (List.getElem_mem c)
    · rw [List.getD_eq_default _ _ c]; trivial
  have := (((h ys hy hv _ ok).2 u hu).2 rs.length).1
  beta_reduce at this
  rwa [play_fixed V (listW N) rs rs _ _ [] rfl, ops_of] at this

/-- "Each bound for the space grows by at most a constant factor." -/
theorem trade_space {n ℓ m C : ℕ} {D : ℝ} (hD : 0 ≤ D) (hn : 2 ≤ n) (h : Near n ℓ m) :
    D * ((2 * ℓ : ℕ) : ℝ) * Real.logb 2 ((2 * ℓ : ℕ) : ℝ) ^ C + 3 + ((ℓ / 2 + 1 : ℕ) : ℝ) * ((17000 + 12 * D) * bigLog ℓ ^ (C + 2)) ≤ 4 ^ (C + 2) * (40000 + 32 * D) * ((max n m : ℕ) : ℝ) ^ (1 : ℝ) * Real.logb 2 ((max n m : ℕ) : ℝ) ^ (C + 2) := by
  have l1 : 1 ≤ ℓ := by have := h.1; omega
  have x2 : 2 ≤ max n m := le_max_of_le_left hn
  obtain ⟨g0, g1⟩ := log_big l1 (by omega : ℓ ≤ 2 * ℓ)
  have L1 := bigLog_ge l1
  have L2 := big_le l1 x2 h.2
  have w1 : (1 : ℝ) ≤ ((max n m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ max n m)
  have w2 : ((2 * ℓ : ℕ) : ℝ) ≤ 4 * ((max n m : ℕ) : ℝ) := by exact_mod_cast (by have := h.2; omega : 2 * ℓ ≤ 4 * max n m)
  have w3 : ((ℓ / 2 + 1 : ℕ) : ℝ) ≤ 2 * ((max n m : ℕ) : ℝ) := by exact_mod_cast (by have := h.2; omega : ℓ / 2 + 1 ≤ 2 * max n m)
  rw [Real.rpow_one]
  set w := ((max n m : ℕ) : ℝ)
  set y := Real.logb 2 w
  have p1 : Real.logb 2 ((2 * ℓ : ℕ) : ℝ) ^ C ≤ bigLog ℓ ^ (C + 2) := (pow_le_pow_left₀ g0 g1 C).trans (pow_le_pow_right₀ L1 (by omega))
  have p2 : bigLog ℓ ^ (C + 2) ≤ 4 ^ (C + 2) * y ^ (C + 2) := (pow_le_pow_left₀ (by linarith) L2 _).trans_eq (mul_pow _ _ _)
  have p3 : 1 ≤ bigLog ℓ ^ (C + 2) := one_le_pow₀ L1
  set Z := bigLog ℓ ^ (C + 2)
  have e1 : D * ((2 * ℓ : ℕ) : ℝ) * Real.logb 2 ((2 * ℓ : ℕ) : ℝ) ^ C ≤ D * (4 * w) * Z := mul_le_mul (mul_le_mul_of_nonneg_left w2 hD) p1 (by positivity) (by positivity)
  have e2 : 1 ≤ w * Z := one_le_mul_of_one_le_of_one_le w1 p3
  have e3 : ((ℓ / 2 + 1 : ℕ) : ℝ) * ((17000 + 12 * D) * Z) ≤ 2 * w * ((17000 + 12 * D) * Z) := mul_le_mul_of_nonneg_right w3 (by positivity)
  calc _ ≤ (34003 + 28 * D) * (w * Z) := by linarith
    _ ≤ (40000 + 32 * D) * (w * Z) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (40000 + 32 * D) * (w * (4 ^ (C + 2) * y ^ (C + 2))) := by gcongr
    _ = _ := by ring

/-- **cor:growth-below.** -/
theorem grow_trade {B : ℝ} (hB : 1 ≤ B) : GrowTrade B := by
  obtain ⟨K, e, C, D₀, T⟩ := list_powers (B := 2 * B) (by linarith)
  set D := |D₀|
  have hD : 0 ≤ D := abs_nonneg _
  set c : ℝ := 4 ^ (C + 2) * (40000 + 32 * D)
  have c4 : 1 ≤ (4 : ℝ) ^ (C + 2) := one_le_pow₀ (by norm_num)
  have cc : 40000 + 32 * D ≤ c := le_mul_of_one_le_left (by linarith) c4
  refine ⟨K, e, C + 2, c, ?_⟩
  intro a α h1 h2 n hn b Sz V xs hx hv adv hadv t M hM run bound
  -- one name for the program: con-leche and con-ron need more than 20 GB to compare two names of it inside a run
  have eV : V = growV (fun ℓ => botV (ofService (Below.Trade.tradeText K e (⌈2 * B⌉₊ + 3) (⌈2 * B⌉₊ + 3) (4 * ⌈((2 * ℓ : ℕ) : ℝ) ^ α⌉₊))) b) (fun ℓ => bitsT (⌈2 * B⌉₊ + 3) (2 * ℓ)) n := rfl
  clear_value V
  subst eV
  -- the same theorem with `|D₀|`
  have H : ∀ N : ℕ, 2 ≤ N → (numBits (⌈2 * B⌉₊ + 3) (⌈2 * B⌉₊ + 3) (2 * slotN N) : ℝ) ≤ D * Real.logb 2 N ^ 2 ∧
      ListBounds (listTrade K e (⌈2 * B⌉₊ + 3) (⌈2 * B⌉₊ + 3) ⌈(N : ℝ) ^ α⌉₊ N b) (ListStores K e (⌈2 * B⌉₊ + 3) (⌈2 * B⌉₊ + 3) ⌈(N : ℝ) ^ α⌉₊ N b) b (2 * B) D C (numBits (⌈2 * B⌉₊ + 3) (⌈2 * B⌉₊ + 3) (2 * slotN N)) N ((N : ℝ) ^ α) ((N : ℝ) ^ max (4 - 8 * α) ((1 - α) / 2)) := fun N hN => by
    obtain ⟨g1, g2⟩ := T α h1 h2 N hN
    have L0 : 0 ≤ Real.logb 2 (N : ℝ) := by linarith [one_logb hN]
    exact ⟨g1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)), ListBounds.abs (g2 b) L0 (by positivity) (by positivity)⟩
  have G := trade_grows (K := K) (e := e) hD hB h1 h2 hn b (n + t + 1) H
  have mx : max n xs.length = n := max_eq_left hx
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have δ0 : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (-(2 * B)) := by positivity
  have hM' : (t + 2) * ⌊4 * D * Real.logb 2 ((n + t + 1 : ℕ) : ℝ) ^ 2⌋₊ ≤ M := by
    have f := Nat.floor_le (a := 4 * D * Real.logb 2 ((n + t + 1 : ℕ) : ℝ) ^ 2) (by positivity)
    have g : Real.logb 2 ((n + t + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 ((n + t : ℕ) : ℝ) := by
      have x2 : (2 : ℝ) ≤ ((n + t : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + t)
      calc _ ≤ Real.logb 2 (((n + t : ℕ) : ℝ) ^ 2) := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by rw [Nat.cast_succ]; nlinarith)
        _ = _ := by rw [Real.logb_pow]; norm_num
    have g0 : 0 ≤ Real.logb 2 ((n + t + 1 : ℕ) : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n + t + 1))
    have g2 := pow_le_pow_left₀ g0 g 2
    have L0 : 0 ≤ Real.logb 2 ((n + t : ℕ) : ℝ) ^ 2 := by positivity
    have c32 : 32 * D ≤ c := by linarith
    have : ((t + 2 : ℕ) : ℝ) * ((⌊4 * D * Real.logb 2 ((n + t + 1 : ℕ) : ℝ) ^ 2⌋₊ : ℕ) : ℝ) ≤ M := by
      refine le_trans ?_ hM
      have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      calc _ ≤ (2 * ((t : ℝ) + 1)) * (4 * D * (2 * Real.logb 2 ((n + t : ℕ) : ℝ)) ^ 2) := by
            refine mul_le_mul (by rw [Nat.cast_add, Nat.cast_ofNat]; linarith) (f.trans (by gcongr)) (Nat.cast_nonneg _) (by positivity)
        _ = ((t : ℝ) + 1) * (32 * D * Real.logb 2 ((n + t : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ _ := by gcongr
    exact_mod_cast this
  obtain ⟨r1, r2⟩ := grow_all G δ0 hv hadv (t := t) (m := M) (by rw [mx]; omega) (le_trans (Nat.mul_le_mul_right _ (by omega)) hM')
  rw [mx] at r2
  refine ⟨fun ht => le_trans ?_ (r1 (Nat.le_floor ht)), fun w hw => ⟨(r2 w hw).1.trans ?_, (r2 w hw).2, ?_⟩⟩
  · -- `(n^B + 1) (2n)^(-2B) ≤ n^(-B)`
    have n0 : (0 : ℝ) < n := by linarith
    have e1 : ((2 * n : ℕ) : ℝ) ^ (-(2 * B)) ≤ 1 / 2 * ((n : ℝ) ^ (-B) * (n : ℝ) ^ (-B)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) n0.le, ← Real.rpow_add n0, show -B + -B = -(2 * B) by ring]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (2 : ℝ) ^ (-(2 * B)) ≤ 2 ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
    have e2 : (n : ℝ) ^ B * (n : ℝ) ^ (-B) = 1 := by rw [← Real.rpow_add n0, add_neg_cancel, Real.rpow_zero]
    have e3 : (1 : ℝ) ≤ (n : ℝ) ^ B := Real.one_le_rpow (by linarith) (by linarith)
    have e4 : 0 ≤ (n : ℝ) ^ (-B) := by positivity
    have : ((t : ℝ) + 1) * ((2 * n : ℕ) : ℝ) ^ (-(2 * B)) ≤ (n : ℝ) ^ (-B) := by
      calc _ ≤ (2 * (n : ℝ) ^ B) * (1 / 2 * ((n : ℝ) ^ (-B) * (n : ℝ) ^ (-B))) := mul_le_mul (by linarith) e1 δ0 (by positivity)
        _ = ((n : ℝ) ^ B * (n : ℝ) ^ (-B)) * (n : ℝ) ^ (-B) := by ring
        _ = _ := by rw [e2, one_mul]
    linarith
  · -- the first build
    have p := trade_start (cost := (bitsT (⌈2 * B⌉₊ + 3) (2 * n)).cost) (β := (bitsT (⌈2 * B⌉₊ + 3) (2 * n)).val) (C := C) hD hn (bitsT_spec _ (by omega)).2 (by rw [(bitsT_spec _ (by omega)).1]; exact (H (2 * n) (by omega)).1)
    exact p
  · -- the memory
    intro qs
    have len : qs.length = t := by simp only [qs, List.length_map]; exact length_play _ _ adv t _ xs []
    obtain ⟨ℓ, Z, m1, m2, m3⟩ := grow_mem (PM := fun ℓ => D * ((2 * ℓ : ℕ) : ℝ) * Real.logb 2 ((2 * ℓ : ℕ) : ℝ) ^ C) (mem := fun ℓ => ListStores K e a a ⌈((2 * ℓ : ℕ) : ℝ) ^ α⌉₊ (2 * ℓ) b) G
      (fun ℓ hℓ _ u hu ys hy hvy rs hrs => by
        rw [(bitsT_spec _ (by omega)).1] at hu
        exact mem_fixed (H (2 * ℓ) (by omega)).2 hu hy hvy hrs) t qs len.le w xs hv (play_ok _ freeW adv hadv t _ xs []) (by rw [len, mx]) (by rw [len, mem_tapes.1 hw]; exact hM')
    refine ⟨Z, m2.trans ?_, m3⟩
    exact trade_space hD hn m1

end RangeLIS.PaperText.XGap
