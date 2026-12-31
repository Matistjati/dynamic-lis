import RangeLIS.Short.ShortSharp
import RangeLIS.Short.PlanNums

/-!
# Short proof, composition 3: **thm:below**

**Paper:** `thm:below`.

"Let `B ≥ 1` and `0 < c ≤ 1/16`.  There is a number `κ` … for all integers `n ≥ 2` and `S` with `n^(3c) ≤ S ≤ √n`.  There is a randomised structure … all answers are right with probability at least `1 - n^(-B)`.  For every outcome of the random bits, preprocessing time and space are `O(n log^κ n)`, a query takes `O((√(n/S) + n^(4c) n/S²) log^κ n)` time, and for every `t` the first `t` assignments take `O(t S log^κ n)` time together. One can take `κ = κ_B/c`."

* `belowSized`: the program, given `S`; `BelowText`: the statement, in the words of `AboveText`; **`below_of : OuterClaims O → BelowText O`**.

`SharpBounds … U` says "for every `t` the first `t` assignments take `O(t U)` time together" as the text does, without the time of the preprocessing (`Prompt`).

**Difference.**  The powers of `n` are given to the program.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open DynLIS.CubeOuter (lg)
open RangeLIS.PaperText.E (arr)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve
open RangeLIS.Curve.Ind (Truth)
open RangeLIS.Curve.Top
open RangeLIS.Curve.Above

/-- The limits: an epoch has `S R` events; budgets `C S lg^k`, `C n lg^k`, `C (⌈√(n/S)⌉ + g⁴ R) lg^k`. -/
noncomputable def belowCaps (C k g n S : ℕ) : Caps := ⟨S * aboveR n S, C * (S * lg n ^ k), C * (n * lg n ^ k), C * (askN g n S * lg n ^ k)⟩

/-- **The program** for the slack `c`, with the exponent `b` of the sample, the constants `C`, `k` of the limits, and `n₀`. -/
noncomputable def belowSized (O : Nums → Outer) (c : ℝ) (b C k n₀ n S : ℕ) : Sized :=
  if n < n₀ then smallText n
  else ⟨frameService (O ⟨S, gOf c n, hOf c⟩).maker b (belowCaps C k (gOf c n) n S), Moments (O ⟨S, gOf c n, hOf c⟩).maker b (belowCaps C k (gOf c n) n S) n⟩

/-- **thm:below.**  `κ_B` depends on `B` only; `κ ≤ κ_B / c`. -/
def BelowText (O : Nums → Outer) : Prop := ∀ B : ℝ, 1 ≤ B → ∃ (b κB : ℕ), ∀ c : ℝ, 0 < c → c ≤ 1 / 16 → ∃ (κ C k n₀ : ℕ) (D : ℝ), (κ : ℝ) ≤ κB / c ∧ 0 ≤ D ∧
  ∀ n S : ℕ, 2 ≤ n → (n : ℝ) ^ (3 * c) ≤ S → S ^ 2 ≤ n → let L := Real.logb 2 n ^ κ
    (tapeBits b n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      SharpBounds (belowSized O c b C k n₀ n S).S (belowSized O c b C k n₀ n S).stored B D (tapeBits b n) n (n * L) (S * L) ((√((n : ℝ) / S) + (n : ℝ) ^ (4 * c) * ((n : ℝ) / (S : ℝ) ^ 2)) * L)

theorem L_bits (n : ℕ) : Curve.Text.L n = bits n := by unfold Curve.Text.L bits; rfl

/-- As `to_log`, with a factor `32`. -/
theorem to_log' {n κ m D Y : ℕ} (hn : 2 ≤ n) {y : ℝ} (h : m ≤ D * (Y * lg n ^ κ)) (hy : (Y : ℝ) ≤ 32 * y) : (m : ℝ) ≤ (32 * D * 3 ^ κ : ℝ) * (y * Real.logb 2 n ^ κ) := by
  have h' : (Y : ℝ) ≤ 2 * (16 * y) := hy.trans_eq (by ring)
  have e : (2 * D * 3 ^ κ : ℝ) * (16 * y * Real.logb 2 n ^ κ) = (32 * D * 3 ^ κ : ℝ) * (y * Real.logb 2 n ^ κ) := by
    generalize Real.logb 2 (n : ℝ) ^ κ = u
    generalize (3 : ℝ) ^ κ = v
    ring
  exact e ▸ to_log hn h h'

set_option maxHeartbeats 1000000 in
-- one long proof with many hypotheses
theorem below_of {O : Nums → Outer} (H : OuterClaims O) : BelowText O := by
  intro B hB
  obtain ⟨b, hb⟩ : ∃ b, b = ⌈B⌉₊ + 3 := ⟨_, rfl⟩
  obtain ⟨κ₀, hO⟩ := H b
  refine ⟨b, 4 * κ₀ + 8, fun c hc hc' => ?_⟩
  obtain ⟨n₁, sizes⟩ := sizes_below hc
  obtain ⟨j, hj⟩ : ∃ j, j = κ₀ * (hOf c + 1) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 7 ^ j := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 64 * (40 * T + 260) := ⟨_, rfl⟩
  have g0 : (0 : ℝ) ≤ 7 * drawC b * 3 ^ 6 := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)
  have D0 : (0 : ℝ) ≤ 32 * bigD b (64 * C) * 3 ^ (j + 8) := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _)
  have s0 : 0 ≤ scratchK (max n₁ 96) := Nat.cast_nonneg _
  refine ⟨j + 8, C, j + 2, max n₁ 96, 32 * bigD b (64 * C) * 3 ^ (j + 8) + scratchK (max n₁ 96) + 7 * drawC b * 3 ^ 6, ?_, by linarith, fun n S hn hS hS2 => ?_⟩
  · -- the exponent of the logarithm
    have hh : (hOf c : ℝ) ≤ 2 / c + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have c1 : 1 ≤ 1 / c := (one_le_div hc).2 (by linarith)
    have e : ((j + 8 : ℕ) : ℝ) = κ₀ * (hOf c + 1) + 8 := by rw [hj]; push_cast; ring
    have k0 : (0 : ℝ) ≤ κ₀ := Nat.cast_nonneg _
    have e2 : ((4 * κ₀ + 8 : ℕ) : ℝ) / c = κ₀ * (4 * (1 / c)) + 8 * (1 / c) := by push_cast; ring
    rw [e, e2]
    have : (hOf c : ℝ) + 1 ≤ 4 * (1 / c) := by have : 2 / c = 2 * (1 / c) := by ring
                                               linarith
    exact add_le_add (mul_le_mul_of_nonneg_left this k0) (by linarith)
  intro Lo
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have L1 : 1 ≤ Real.logb 2 n := (PaperText.E.lg_le_log hn).2
  have L6 : (0 : ℝ) ≤ Real.logb 2 n ^ 6 := by positivity
  have k1 : (1 : ℝ) ≤ Lo := one_le_pow₀ L1
  have s1 : (1 : ℝ) ≤ S := (Real.one_le_rpow n1 (by linarith)).trans hS
  have S1 : 1 ≤ S := by exact_mod_cast s1
  have Sn : S ≤ n := (Nat.le_self_pow two_ne_zero S).trans hS2
  have r1 := root_one S1 Sn
  have q0 : (0 : ℝ) ≤ (n : ℝ) ^ (4 * c) * ((n : ℝ) / (S : ℝ) ^ 2) := by positivity
  refine ⟨(tape_len hn).trans (mul_le_mul_of_nonneg_right (by linarith) L6), ?_⟩
  by_cases small : n < max n₁ 96
  · have t1 : belowSized O c b C (j + 2) (max n₁ 96) n S = smallText n := ite_eq_left small
    rw [t1]
    exact (sharp_scratch (by omega) small B (one_le_mul_of_one_le_of_one_le n1 k1) (one_le_mul_of_one_le_of_one_le s1 k1) (one_le_mul_of_one_le_of_one_le (by linarith) k1)).more (by linarith) (by positivity) (by positivity) (by positivity)
  have hn' : n₁ ≤ n ∧ 96 ≤ n := by rw [not_lt] at small; exact max_le_iff.1 small
  obtain ⟨cap, hcap⟩ : ∃ cap, cap = belowCaps C (j + 2) (gOf c n) n S := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = O ⟨S, gOf c n, hOf c⟩ := ⟨_, rfl⟩
  have t1 : belowSized O c b C (j + 2) (max n₁ 96) n S = ⟨frameService A.maker b cap, Moments A.maker b cap n⟩ := by rw [hcap, hA]; exact ite_eq_right small
  rw [t1]
  refine SharpBounds.more (D := 32 * bigD b (64 * C) * 3 ^ (j + 8)) ?_ (by linarith) (by positivity) (by positivity) (by positivity)
  have z := sizes n S hn'.1 hS hS2
  have good := hO n S _ _ hn z
  rw [← hA, ← hj] at good
  -- powers of the logarithm
  have l1 := lg_one n
  have p : ∀ {i j : ℕ}, i ≤ j → lg n ^ i ≤ lg n ^ j := fun h => Nat.pow_le_pow_right l1 h
  have kT : Curve.Text.L n ^ j ≤ T * lg n ^ j := by rw [hT, ← Nat.mul_pow]; exact Nat.pow_le_pow_left (show Curve.Text.L n ≤ 7 * lg n from (L_bits n).trans_le (Rates.bits_le n)) j
  have cE : cap.E = S * aboveR n S := by rw [hcap]; rfl
  have cV : cap.V = C * (n * lg n ^ (j + 2)) := by rw [hcap]; rfl
  have cU : cap.U = C * (S * lg n ^ (j + 2)) := by rw [hcap]; rfl
  have cQ : cap.Q = C * (askN (gOf c n) n S * lg n ^ (j + 2)) := by rw [hcap]; rfl
  have e2 : lg n ^ (j + 2) = lg n ^ j * lg n ^ 2 := pow_add _ _ _
  have l2 : 1 ≤ lg n ^ 2 := Nat.pow_pos l1
  have lj : 1 ≤ lg n ^ j := Nat.pow_pos l1
  have kT2 : Curve.Text.L n ^ j ≤ T * lg n ^ (j + 2) := kT.trans (Nat.mul_le_mul_left _ (p (by omega)))
  have S2S : S * aboveR n S * S ≤ 2 * n := by
    have h := R_le S1 hS2
    have s0 : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
    have : ((S * aboveR n S * S : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
      push_cast
      calc (S : ℝ) * aboveR n S * S = aboveR n S * (S : ℝ) ^ 2 := by ring
        _ ≤ 2 * ((n : ℝ) / (S : ℝ) ^ 2) * (S : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h s0.le
        _ = _ := by field_simp
    exact_mod_cast this
  have S2 : 2 ≤ S := by
    have h1 := z.bins
    have h2 : 16 ^ 2 ≤ gOf c n ^ 2 := Nat.pow_le_pow_left z.g16 2
    have h3 : 1 ≤ Curve.Sample.bins n := Nat.pos_of_ne_zero fun e => by
      have : 0 < bits n := lt_of_lt_of_le (by norm_num : 0 < 6) ((Curve.Text.six_le n).trans_eq (L_bits n))
      have : 0 < Curve.Sample.bins n := Nat.mul_pos (by norm_num) (Nat.pow_pos this)
      omega
    nlinarith
  have En : S * aboveR n S ≤ n := by nlinarith
  have ready : ∀ (W : Truth) (N : ℕ), W.Ok b → W.n = n → (N + 1) * cap.E ≤ W.es.length → Ready A.maker cap W b N (20 * lg n ^ 2) := fun W N hW hWn hN => by
    rw [cE] at hN
    refine outer_ready good S1 (by omega) hW hWn hN cE ?_ ?_ ?_ S2S
    · rw [cV]
      calc _ ≤ (3 * (T * lg n ^ (j + 2)) + 260 * lg n ^ (j + 2)) * n := Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ kT2) (Nat.mul_le_mul_left _ (p (by omega))))
        _ = (3 * T + 260) * (n * lg n ^ (j + 2)) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by rw [hC]; omega)
    · rw [cU]
      calc _ ≤ (40 * (T * lg n ^ j) + 260 * lg n ^ j) * lg n ^ 2 * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ kT) (Nat.le_mul_of_pos_right _ lj)))
        _ = (40 * T + 260) * (S * lg n ^ (j + 2)) := by rw [e2]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by rw [hC]; omega)
    · rw [cQ]
      calc _ ≤ T * lg n ^ (j + 2) * askN (gOf c n) n S := Nat.mul_le_mul_right _ kT2
        _ = T * (askN (gOf c n) n S * lg n ^ (j + 2)) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by rw [hC]; omega)
  have later : ∀ (W : Truth) (N : ℕ), W.Ok b → W.n = n → (N + 1) * cap.E ≤ W.es.length → Ready A.maker cap W b N (20 * lg n ^ 2) ∧ Later A.maker cap W N (20 * lg n ^ 2) := fun W N hW hWn hN => by
    refine ⟨ready W N hW hWn hN, ?_⟩
    rw [cE] at hN
    refine outer_later good S1 (by omega) hW hWn hN cE ?_
    rw [cU]
    calc _ ≤ (40 * (T * lg n ^ j) + 260 * lg n ^ j) * lg n ^ 2 * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ kT) (Nat.le_mul_of_pos_right _ lj)))
      _ = (40 * T + 260) * (S * lg n ^ (j + 2)) := by rw [e2]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by rw [hC]; omega)
  -- in units of `lg^(j+8)`
  obtain ⟨u, hu⟩ : ∃ u, u = lg n ^ (j + 8) := ⟨_, rfl⟩
  have u1 : 1 ≤ u := by rw [hu]; exact Nat.pow_pos l1
  have up : ∀ y i : ℕ, i ≤ j + 8 → y * lg n ^ i ≤ y * u := fun y i h => by rw [hu]; exact Nat.mul_le_mul_left _ (p h)
  have dr : Sample.draws b n * (bits n + 3) + bits n ≤ (10 * drawC b + 7) * (n * u) :=
    (draws_nat b n).trans (Nat.mul_le_mul_left _ ((by rw [hu]; exact p (by omega) : lg n ^ 6 ≤ u).trans (Nat.le_mul_of_pos_left _ (by omega))))
  have V' : cap.V ≤ C * (n * u) := by rw [cV]; exact Nat.mul_le_mul_left _ (up n _ (by omega))
  have U' : cap.U ≤ C * (S * u) := by rw [cU]; exact Nat.mul_le_mul_left _ (up S _ (by omega))
  have Q' : cap.Q ≤ C * (askN (gOf c n) n S * u) := by rw [cQ]; exact Nat.mul_le_mul_left _ (up _ _ (by omega))
  have nu1 : n * lg n ≤ n * u := by have := up n 1 (by omega); rwa [pow_one] at this
  have nu2 : n * lg n ^ 2 ≤ n * u := up n 2 (by omega)
  have ak := askN_le hc S1 hS2
  have sq : √((n : ℝ) / S) ≤ n := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    calc (n : ℝ) / S ≤ n := div_le_self (by linarith) s1
      _ ≤ _ := by nlinarith
  have an : askN (gOf c n) n S ≤ 64 * n := by
    have := second_le hc (by omega : 1 ≤ n) hS
    have : (askN (gOf c n) n S : ℝ) ≤ ((64 * n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have V'' : cap.V ≤ 64 * C * (n * u) := V'.trans (Nat.mul_le_mul_right _ (by omega))
  have U'' : cap.U ≤ 64 * C * (S * u) := U'.trans (Nat.mul_le_mul_right _ (by omega))
  have Q'' : cap.Q ≤ 64 * C * (n * u) := Q'.trans ((Nat.mul_le_mul_left C (Nat.mul_le_mul_right u an)).trans_eq (by ring))
  have Q3 : cap.Q ≤ 64 * C * (askN (gOf c n) n S * u) := Q'.trans (Nat.mul_le_mul_right _ (by omega))
  have nn : (n : ℝ) ≤ 32 * n := by linarith
  have hn2 : 1 ≤ n := by omega
  have prompt : Prompt (frameService A.maker b cap) (32 * bigD b (64 * C) * 3 ^ (j + 8)) (tapeBits b n) n (S * Lo) := fun B₀ adv valid w _ t m => by
    have h : ((m * S : ℕ) : ℝ) ≤ 32 * ((m : ℝ) * S) := by push_cast; have : (0 : ℝ) ≤ (m : ℝ) * S := by positivity
                                                          linarith
    have b1 : lg n ^ 2 ≤ S * u := (by rw [hu]; exact p (by omega) : lg n ^ 2 ≤ u).trans (Nat.le_mul_of_pos_left _ S1)
    have key : ((PaperText.E.assignTimes (PaperText.E.play (frameService A.maker b cap) adv t ((frameService A.maker b cap).start w (arr n B₀)).val B₀ [])).take m).sum ≤ bigD b (64 * C) * (m * S * lg n ^ (j + 8)) := by
      rw [← hu, Nat.mul_assoc m S u]
      exact (assign_frame hn2 B₀ valid w t m).trans (sum_prompt (Nat.mul_pos S1 u1) b1 U'')
    exact (to_log' hn key h).trans_eq (by ring)
  refine ⟨?_, prompt⟩
  intro B₀ adv valid
  refine ⟨fun t ht => ?_, fun w hw => ⟨?_, fun t => ⟨⟨_, ?_, moments_frame hn2 B₀ valid w t⟩, fun x hx l r e => ?_, fun m => ?_⟩⟩⟩
  · refine le_trans (sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le n1 (neg_le_neg ?_)) 1)
      ((good_poor hn2 (by rw [cE]; exact Nat.mul_pos S1 (R_pos S1 hn2)) B₀ later valid (enough hB (by omega) hb.ge (by rw [cE]; exact En) ht B₀)).trans (prob_more _ fun _ h => h.1))
    exact (Nat.le_ceil B).trans (by exact_mod_cast (by omega : ⌈B⌉₊ ≤ b))
  · refine to_log' (Y := n) hn ((start_frame hn2 B₀ w).trans ?_) nn
    rw [← hu]
    exact sum_start' (Nat.mul_pos (by omega) u1) nu1 dr V''
  · refine to_log' (Y := n) hn ?_ nn
    rw [← hu]
    exact sum_space nu2 dr V'' Q''
  · refine to_log' (Y := askN (gOf c n) n S) hn ((ask_frame B₀ valid w t x hx l r e).trans ?_) ak
    have a1 : 1 ≤ askN (gOf c n) n S := Nat.le_add_right_of_le (Nat.one_le_ceil_iff.2 (by linarith))
    rw [← hu]
    exact sum_ask (Nat.mul_pos a1 u1) Q3
  · have a0 : (0 : ℝ) ≤ 32 * bigD b (64 * C) * 3 ^ (j + 8) := D0
    exact (prompt B₀ adv valid w hw t m).trans (mul_le_mul_of_nonneg_left (by have : (0 : ℝ) ≤ (n : ℝ) * Lo := by positivity
                                                                              linarith) a0)

end RangeLIS.Short
