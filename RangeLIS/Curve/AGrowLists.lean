import RangeLIS.Curve.AGrowBase

/-!
# Lists for the whole curve, part 3: at most `n` places

**Paper:** `cor:lists`, `cor:growth`.

"We use the structure for `2X` in place of `n`. … As `2X ≤ 24n`, its bounds grow only by a constant factor. The first `t` updates are `Õ(t)` assignments."
**`lists_facts`**: from bounds for all `N` with the exponents `1 + ε`, `a`, `q` to lists of at most `n` places with `1 + ε`, `a + η`, `q`, on fixed requests.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (tapes)
open RangeLIS.PaperText.Below.Trade (Stored)
open RangeLIS.Curve.Top (CurveBounds tapeBits listOf listMem)

/-! ### Powers and logarithms -/

/-- "Every power of the logarithm is less than every power of `n`." -/
theorem log_pow_le {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℝ, 1 ≤ x → Real.logb 2 x ^ k ≤ c * x ^ η := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(1 / (η / k) / Real.log 2) ^ k, by positivity, fun x hx => ?_⟩
  have h1 := Real.log_le_rpow_div (by linarith : 0 ≤ x) (div_pos hη k0)
  have h2 : Real.logb 2 x ≤ 1 / (η / k) / Real.log 2 * x ^ (η / k) := by
    rw [Real.logb, div_le_iff₀ l2]
    refine h1.trans (le_of_eq ?_)
    field_simp
  calc _ ≤ (1 / (η / k) / Real.log 2 * x ^ (η / k)) ^ k := pow_le_pow_left₀ (Real.logb_nonneg (by norm_num) hx) h2 k
    _ = _ := by rw [mul_pow, ← Real.rpow_natCast (x ^ (η / k)) k, ← Real.rpow_mul (by linarith), div_mul_cancel₀ _ k0.ne']

/-- `N ≤ s n`: a power up to 2 grows by at most `s²`. -/
theorem pow_scale {s x n N : ℝ} (hs : 1 ≤ s) (hx : 0 ≤ x) (hx' : x ≤ 2) (hN : 0 ≤ N) (h : N ≤ s * n) (hn : 0 ≤ n) : N ^ x ≤ s ^ 2 * n ^ x := by
  calc _ ≤ (s * n) ^ x := Real.rpow_le_rpow hN h hx
    _ = s ^ x * n ^ x := Real.mul_rpow (by linarith) hn
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hs hx').trans_eq (Real.rpow_two s)) (by positivity)

section sizes
variable {n : ℕ} (hn : 2 ≤ n)
include hn

theorem slots_facts : 2 ≤ 2 * slotN n ∧ (n : ℝ) ≤ ((2 * slotN n : ℕ) : ℝ) ∧ ((2 * slotN n : ℕ) : ℝ) ≤ 24 * n ∧ 4 * n ≤ 2 * slotN n := by
  have h1 := slotN_ge n
  have h2 := slotN_le' (by omega : 1 ≤ n)
  exact ⟨by omega, by exact_mod_cast (by omega : n ≤ 2 * slotN n), by exact_mod_cast (by omega : 2 * slotN n ≤ 24 * n), by omega⟩

theorem log_slots : 0 ≤ Real.logb 2 ((2 * slotN n : ℕ) : ℝ) ∧ Real.logb 2 ((2 * slotN n : ℕ) : ℝ) ≤ 6 * Real.logb 2 n := by
  obtain ⟨-, h1, h2, -⟩ := slots_facts hn
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨Real.logb_nonneg (by norm_num) (by linarith), ?_⟩
  have l := one_logb hn
  calc _ ≤ Real.logb 2 (24 * n) := Real.logb_le_logb_of_le (by norm_num) (by linarith) h2
    _ = Real.logb 2 24 + Real.logb 2 n := Real.logb_mul (by norm_num) (by positivity)
    _ ≤ 5 + Real.logb 2 n := by
        have : Real.logb 2 24 ≤ 5 := by
          rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
        linarith
    _ ≤ _ := by linarith

/-- "`t ≤ n^B` operations on the list" are few enough assignments and queries; and the probability. -/
theorem odds_slots {B : ℝ} (hB : 1 ≤ B) : ((⌊(n : ℝ) ^ B⌋₊ * (5 * lg n ^ 2 + 1) : ℕ) : ℝ) ≤ ((2 * slotN n : ℕ) : ℝ) ^ (B + 3) ∧ ((2 * slotN n : ℕ) : ℝ) ^ (-(B + 3)) ≤ (n : ℝ) ^ (-B) := by
  obtain ⟨-, e2, -, e1⟩ := slots_facts hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have N0 : (0 : ℝ) < ((2 * slotN n : ℕ) : ℝ) := by linarith
  constructor
  · have h1 : ((⌊(n : ℝ) ^ B⌋₊ : ℕ) : ℝ) ≤ ((2 * slotN n : ℕ) : ℝ) ^ B := (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by linarith) e2 (by linarith))
    have h2 : 5 * lg n ^ 2 + 1 ≤ (2 * slotN n) ^ 3 := by
      have l1 : lg n ≤ 2 * n := (lg_le n).trans (by omega)
      calc 5 * lg n ^ 2 + 1 ≤ 5 * (2 * n) ^ 2 + 1 := by gcongr
        _ ≤ (4 * n) ^ 3 := by nlinarith [Nat.mul_le_mul hn (Nat.le_refl (n * n)), Nat.mul_le_mul hn hn]
        _ ≤ _ := Nat.pow_le_pow_left e1 3
    rw [Real.rpow_add N0, Nat.cast_mul]
    refine mul_le_mul h1 ?_ (Nat.cast_nonneg _) (by positivity)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast h2
  · calc _ ≤ ((2 * slotN n : ℕ) : ℝ) ^ (-B) := Real.rpow_le_rpow_of_exponent_le (n1.trans e2) (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by linarith) e2 (by linarith)

end sizes

/-! ### Lists of at most `n` places -/

/-- What is proved on fixed requests: the answers, the bounds for one operation, the sum for all updates, and the memory. -/
structure Facts (V : Dyn (List Bool) Arr Edit) (mem : Mem (List Bool) Arr Edit) (z : ℤ) (nb T n : ℕ) (δ X U Q : ℝ) : Prop where
  fixed : Fixed V (listW n) (fun xs => xs.length ≤ n ∧ Vals (z < ·) xs) (ListOk (z < ·)) (tapes nb) T δ X (X + U) Q
  extra : Extra V (listW n) (fun xs => xs.length ≤ n ∧ Vals (z < ·) xs) (ListOk (z < ·)) (tapes nb) X U
  space : ∀ w ∈ tapes nb, ∀ xs : Arr, xs.length ≤ n → Vals (z < ·) xs → ∀ qs, (∀ q ∈ qs, ListOk (z < ·) q) → ∃ M : ℕ, (M : ℝ) ≤ X ∧ mem w xs qs M

theorem Extra.mono {τ α ε : Type} {V : Dyn τ α ε} {W : World α ε} {Init : α → Prop} {Ok : Op ε → Prop} {tapes : Finset τ} {X U X' U' : ℝ} (h : Extra V W Init Ok tapes X U) (hX : X ≤ X') (hU : U ≤ U') : Extra V W Init Ok tapes X' U' :=
  fun ω hω a ha qs hq => (h ω hω a ha qs hq).trans (add_le_add hX (mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)))

/-- One `n`, before the numbers. -/
theorem lists_one {S : ℕ → Service (List Bool)} {St : ℕ → Stored} {nb n T : ℕ} {B D δ X U Q : ℝ} (z : ℤ) (hn : 1 ≤ n) (hX : 0 ≤ D * X) (hU : 0 ≤ D * U) (hQ : 0 ≤ D * Q)
    (h : CurveBounds (S (2 * slotN n)) (St (2 * slotN n)) B D nb (2 * slotN n) X U Q) (hT : ((T * (5 * lg n ^ 2 + 1) : ℕ) : ℝ) ≤ ((2 * slotN n : ℕ) : ℝ) ^ B) (hδ : ((2 * slotN n : ℕ) : ℝ) ^ (-B) ≤ δ) {X' U' Q' : ℝ}
    (x1 : D * X + 300 * n ≤ X') (x2 : 5 * lg n ^ 2 * (D * U + 21) ≤ U') (x3 : D * Q + 2 * lg n + 5 ≤ Q') : Facts (listOf S n z) (listMem St n z) z nb T n δ X' U' Q' := by
  have hN : 1 ≤ 2 * slotN n := by have := slotN_ge n; omega
  have h3 : (slotN n : ℝ) ≤ 12 * n := by exact_mod_cast slotN_le' hn
  have h4 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨f1, f2⟩ := fixed_of_curve hN hX h hT
  have g1 := gap_fixed (botV (ofService (S (2 * slotN n))) z) hn (by linarith) (by linarith) (bot_fixed (ofService (S (2 * slotN n))) z f1)
  have g2 := (gap_extra hn (by linarith) (bot_extra (b := z) f2)).mono (X' := X') (U' := U') (by linarith) ((le_of_eq (by ring)).trans x2)
  have X0 : 0 ≤ X' := by linarith
  refine ⟨⟨fun xs hx qs hq hl => le_trans (by linarith) (g1.right xs hx qs hq hl), fun w hw xs hx => (g1.start w hw xs hx).trans (by linarith), g2.coarse X0, fun w hw xs hx qs hq e he l r hl => (g1.asks w hw xs hx qs hq e he l r hl).trans (by linarith)⟩, g2, fun w hw xs hx hv qs hq => ?_⟩
  obtain ⟨M, m1, m2⟩ := mem_list (ok := (z < ·)) (mem := memB z (memS (St (2 * slotN n)))) (ω := w) (Z := D * X) hn hx hv hq fun rs hrs => by
    have g := (startG_spec hn hx).1
    exact mem_of_curve hN h hw (A := twice z (cellsOf (startG n xs).val)) (qs := rs.map (downB z)) (by rw [length_twice, g.length_cells]) fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact downB_ok z (hrs p hp)
  exact ⟨M, m1.trans (by linarith), m2⟩

/-- **For all `n`**, with one constant. -/
theorem lists_facts {S : ℕ → Service (List Bool)} {St : ℕ → Stored} {b : ℕ} {B D a ε q η : ℝ} (hB : 1 ≤ B) (hD : 0 ≤ D) (ha : 0 ≤ a) (ha' : a ≤ 2) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hη : 0 < η) (hq : η ≤ q) (hq' : q ≤ 2)
    (H : ∀ N : ℕ, 2 ≤ N → (tapeBits b N : ℝ) ≤ D * Real.logb 2 N ^ 6 ∧ CurveBounds (S N) (St N) (B + 3) D (tapeBits b N) N ((N : ℝ) ^ (1 + ε)) ((N : ℝ) ^ a) ((N : ℝ) ^ q)) :
    ∃ D' : ℝ, 0 ≤ D' ∧ ∀ n : ℕ, 2 ≤ n → (tapeBits b (2 * slotN n) : ℝ) ≤ D' * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
      Facts (listOf S n z) (listMem St n z) z (tapeBits b (2 * slotN n)) ⌊(n : ℝ) ^ B⌋₊ n ((n : ℝ) ^ (-B)) (D' * (n : ℝ) ^ (1 + ε)) (D' * (n : ℝ) ^ (a + η)) (D' * (n : ℝ) ^ q) := by
  obtain ⟨c, c0, hc⟩ := log_pow_le (k := 2) (by norm_num) hη
  refine ⟨46656 * D + 300 + 45 * c * (576 * D + 21) + 18 * c, by positivity, fun n hn => ?_⟩
  set D' := 46656 * D + 300 + 45 * c * (576 * D + 21) + 18 * c
  have cD : 0 ≤ c * (576 * D + 21) := by positivity
  obtain ⟨N2, -, N24, -⟩ := slots_facts hn
  obtain ⟨T1, T2⟩ := H _ N2
  obtain ⟨l1, l2⟩ := log_slots hn
  obtain ⟨o1, o2⟩ := odds_slots hn hB
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have N0 : (0 : ℝ) ≤ ((2 * slotN n : ℕ) : ℝ) := Nat.cast_nonneg _
  have L0 : 0 ≤ Real.logb 2 (n : ℝ) ^ 6 := by positivity
  constructor
  · calc _ ≤ D * (6 * Real.logb 2 n) ^ 6 := T1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l1 l2 6) hD)
      _ = 46656 * D * Real.logb 2 n ^ 6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simp only [D']; linarith) L0
  intro z
  have sc := fun (x : ℝ) (h0 : 0 ≤ x) (h2 : x ≤ 2) => mul_le_mul_of_nonneg_left (pow_scale (s := 24) (by norm_num) h0 h2 N0 N24 (by linarith)) hD
  have one := fun (x : ℝ) (h0 : 0 ≤ x) => Real.one_le_rpow n1 h0
  have xn : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by simpa using Real.rpow_le_rpow_of_exponent_le n1 (by linarith : (1 : ℝ) ≤ 1 + ε)
  have lgs : (lg n : ℝ) ^ 2 ≤ 9 * c * (n : ℝ) ^ η := by
    have h1 : (lg n : ℝ) ≤ 3 * Real.logb 2 n := (PaperText.E.lg_le_log hn).1
    calc _ ≤ (3 * Real.logb 2 (n : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      _ = 9 * Real.logb 2 (n : ℝ) ^ 2 := by ring
      _ ≤ _ := by linarith [hc n n1]
  refine lists_one z (by omega) (by positivity) (by positivity) (by positivity) T2 o1 o2 ?_ ?_ ?_
  · have := sc (1 + ε) (by linarith) (by linarith)
    have : (576 * D + 300) * (n : ℝ) ^ (1 + ε) ≤ D' * (n : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_right (by simp only [D']; linarith) (by positivity)
    linarith
  · have h1 := sc a ha ha'
    have h2 := one a ha
    have h3 : D * ((2 * slotN n : ℕ) : ℝ) ^ a + 21 ≤ (576 * D + 21) * (n : ℝ) ^ a := by linarith
    calc 5 * (lg n : ℝ) ^ 2 * (D * ((2 * slotN n : ℕ) : ℝ) ^ a + 21) ≤ 5 * (9 * c * (n : ℝ) ^ η) * ((576 * D + 21) * (n : ℝ) ^ a) := mul_le_mul (by linarith) h3 (by positivity) (by positivity)
      _ = 45 * c * (576 * D + 21) * (n : ℝ) ^ (a + η) := by rw [Real.rpow_add (by linarith)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simp only [D']; linarith) (by positivity)
  · have h1 := sc q (by linarith) hq'
    have h2 := one q (by linarith)
    have h3 : (n : ℝ) ^ η ≤ (n : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_le n1 hq
    have h4 : (lg n : ℝ) ≤ (lg n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ lg n := by exact_mod_cast two_le_lg n
      nlinarith
    have h5 : 9 * c * (n : ℝ) ^ η ≤ 9 * c * (n : ℝ) ^ q := mul_le_mul_of_nonneg_left h3 (by positivity)
    have : (576 * D + 5 + 18 * c) * (n : ℝ) ^ q ≤ D' * (n : ℝ) ^ q := mul_le_mul_of_nonneg_right (by simp only [D']; linarith) (by positivity)
    linarith

end RangeLIS.PaperText.XGap
