import RangeLIS.Curve.KAboveTime

/-!
# Above one third only powers of the logarithm are lost: the theorem

**Paper:** `thm:above-third`.

* **`above_right`**: `CurveBounds` for all large `n` and `n^(1/3+8e/3) ≤ S ≤ √n`, from the parts of one step.
* `trade_bounds`: the bounds of paper 2 (`TradeText`) for `S > √n` in the same form.
* **`above_text_of : ThmAbove`**: both together, with `scratch` for small `n`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Above

open DynLIS.CubeOuter (lg)
open RangeLIS.PaperText.E (arr)
open RangeLIS.BelowHalf.Odds (numBits)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.PaperText.Below.Trade (tradeText TradeStores Fit)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Top

/-- The constant of the time bounds, for the logarithm `lg`. -/
def bigD (b C : ℕ) : ℕ := 10 * drawC b + 2000 + 8 * C

/-- `m ≤ D lg^κ Y` in natural numbers gives the bound with `log₂ n`. -/
theorem to_log {n κ m D Y : ℕ} (hn : 2 ≤ n) {y : ℝ} (h : m ≤ D * (Y * lg n ^ κ)) (hy : (Y : ℝ) ≤ 2 * y) : (m : ℝ) ≤ (2 * D * 3 ^ κ : ℝ) * (y * Real.logb 2 n ^ κ) := by
  have h2 : (lg n : ℝ) ≤ 3 * Real.logb 2 n := (PaperText.E.lg_le_log hn).1
  have l0 : 0 ≤ Real.logb 2 n := by linarith [(PaperText.E.lg_le_log hn).2]
  have y0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
  calc (m : ℝ) ≤ ((D * (Y * lg n ^ κ) : ℕ) : ℝ) := Nat.cast_le.2 h
    _ = D * (Y * (lg n : ℝ) ^ κ) := by push_cast; ring
    _ ≤ D * (2 * y * (3 * Real.logb 2 n) ^ κ) := mul_le_mul_of_nonneg_left (mul_le_mul hy (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 κ) (by positivity) (y0.trans hy)) (Nat.cast_nonneg _)
    _ = _ := by rw [mul_pow]; ring

/-! Sums of the accounts; `v` is a number in units of the logarithm. -/

theorem sum_start {d T v g X V : ℕ} (h1 : g ≤ v) (h2 : X ≤ (10 * d + 7) * v) (h3 : V ≤ T * v) : 232 * g + X + 3 * V ≤ (10 * d + 2000 + 8 * T) * v := by
  have e1 : (10 * d + 2000 + 8 * T) * v = 10 * (d * v) + 2000 * v + 8 * (T * v) := by ring
  have e2 : (10 * d + 7) * v = 10 * (d * v) + 7 * v := by ring
  omega

theorem sum_space {d T v g X V Q : ℕ} (h1 : g ≤ v) (h2 : X ≤ (10 * d + 7) * v) (h3 : V ≤ T * v) (h4 : Q ≤ T * v) : 1717 * g + X + 7 * V + Q ≤ (10 * d + 2000 + 8 * T) * v := by
  have e1 : (10 * d + 2000 + 8 * T) * v = 10 * (d * v) + 2000 * v + 8 * (T * v) := by ring
  have e2 : (10 * d + 7) * v = 10 * (d * v) + 7 * v := by ring
  omega

theorem sum_ask {d T v Q : ℕ} (h1 : 1 ≤ v) (h4 : Q ≤ T * v) : Q + 3 ≤ (10 * d + 2000 + 8 * T) * v := by
  have e1 : (10 * d + 2000 + 8 * T) * v = 10 * (d * v) + 2000 * v + 8 * (T * v) := by ring
  omega

theorem sum_assign {d T v v' g U V m : ℕ} (h1 : 1 ≤ v') (h2 : g ≤ v') (h3 : V ≤ T * v) (h4 : U ≤ T * v') : 3 * V + m * (1300 * g + 3 * U + 1) ≤ (10 * d + 2000 + 8 * T) * (v + m * v') := by
  have e1 : (10 * d + 2000 + 8 * T) * (v + m * v') = 10 * (d * v) + 2000 * v + 8 * (T * v) + (10 * (d * (m * v')) + 2000 * (m * v') + 8 * (T * (m * v'))) := by ring
  have a1 : m * (1300 * g + 3 * U + 1) ≤ m * (1301 * v' + 3 * (T * v')) := Nat.mul_le_mul_left _ (by omega)
  have e2 : m * (1301 * v' + 3 * (T * v')) = 1301 * (m * v') + 3 * (T * (m * v')) := by ring
  omega

theorem root_one {n S : ℕ} (hS : 1 ≤ S) (h : S ≤ n) : (1 : ℝ) ≤ √((n : ℝ) / S) := by
  have s0 : (0 : ℝ) < S := by exact_mod_cast hS
  exact Real.one_le_sqrt.2 ((one_le_div s0).2 (by exact_mod_cast h))

theorem Q_le {n S : ℕ} (hS : 1 ≤ S) (h : S ≤ n) : (aboveQ n S : ℝ) ≤ 2 * √((n : ℝ) / S) ∧ aboveQ n S ≤ n := by
  have r := root_one hS h
  have c : (aboveQ n S : ℝ) ≤ √((n : ℝ) / S) + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hS.trans h
  refine ⟨by linarith, Nat.ceil_le.2 (Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩)⟩
  calc (n : ℝ) / S ≤ n := div_le_self (by linarith) (by exact_mod_cast hS)
    _ ≤ _ := by nlinarith

variable {Φ : ℕ → Step} {Ψ : ∀ b, Sense (Φ b)}

/-- **The range `n^(1/3+8e/3) ≤ S ≤ √n`.** -/
theorem above_right {e : ℝ} {b : ℕ} {B : ℝ} (Q : Ind.Parts b (Φ b) (Ψ b)) (he : 0 < e) (he' : e ≤ 1 / 16) (hb : 1 < b * (e ^ 2 / 100)) (hB : 1 ≤ B) (hbB : ⌈B⌉₊ + 3 ≤ b) :
    ∃ (C k κ : ℕ) (D : ℝ) (n₀ : ℕ), 0 ≤ D ∧ ∀ N : Nums, N.e = e → N.b = b → N.C = C → N.k = k → ∀ n S : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 / 3 + 8 * e / 3) ≤ S → S ^ 2 ≤ n →
      CurveBounds (rightText Φ N n S).S (rightText Φ N n S).stored B D (tapeBits b n) n (n * Real.logb 2 n ^ κ) (S * Real.logb 2 n ^ κ) (√((n : ℝ) / S) * Real.logb 2 n ^ κ) := by
  obtain ⟨T, k, n₀, hT, -, run⟩ := above_run (Φ := Φ) (Ψ := Ψ) (N := ⟨e, b, 0, 0, 0, 0, 0, 0⟩) Q he he' hb
  refine ⟨T + 260, k + 2, k + 6, 2 * bigD b (T + 260) * 3 ^ (k + 6), max n₀ 96, by positivity, fun N h1 h2 h3 h4 n S hn hx hS => ?_⟩
  obtain ⟨e', b', C', k', n', K, x, a⟩ := N
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  obtain ⟨z, run⟩ := run n S (by omega) hx hS
  have hn1 : 1 ≤ n := by omega
  have l1 := lg_one n
  have S1 : 1 ≤ S := by have := z.S2; omega
  have Sn : S ≤ n := (Nat.le_self_pow (by norm_num) S).trans hS
  obtain ⟨q1, q2⟩ := Q_le S1 Sn
  -- powers of the logarithm
  have p : ∀ {i j : ℕ}, i ≤ j → lg n ^ i ≤ lg n ^ j := fun h => Nat.pow_le_pow_right l1 h
  have lim : ∀ y : ℕ, (T * lg n ^ k + 260 * lg n ^ 2) * y ≤ (T + 260) * (y * lg n ^ (k + 2)) := fun y => by
    calc _ ≤ (T * lg n ^ (k + 2) + 260 * lg n ^ (k + 2)) * y := Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ (p (by omega))) (Nat.mul_le_mul_left _ (p (by omega))))
      _ = _ := by ring
  obtain ⟨cap, hcap⟩ : ∃ cap, cap = aboveCaps (T + 260) (k + 2) n S := ⟨_, rfl⟩
  have cE : cap.E = S * aboveR n S := by rw [hcap]; rfl
  have cV : cap.V = (T + 260) * (n * lg n ^ (k + 2)) := by rw [hcap]; rfl
  have cU : cap.U = (T + 260) * (S * lg n ^ (k + 2)) := by rw [hcap]; rfl
  have cQ : cap.Q = (T + 260) * (aboveQ n S * lg n ^ (k + 2)) := by rw [hcap]; rfl
  -- in units of `lg^(k+6)`
  obtain ⟨u, hu⟩ : ∃ u, u = lg n ^ (k + 6) := ⟨_, rfl⟩
  have u1 : 1 ≤ u := by rw [hu]; exact Nat.pow_pos l1
  have up : ∀ y i : ℕ, i ≤ k + 6 → y * lg n ^ i ≤ y * u := fun y i h => by rw [hu]; exact Nat.mul_le_mul_left _ (p h)
  have dr : Sample.draws b' n * (bits n + 3) + bits n ≤ (10 * drawC b' + 7) * (n * u) :=
    (draws_nat b' n).trans (Nat.mul_le_mul_left _ ((by rw [hu]; exact p (by omega) : lg n ^ 6 ≤ u).trans (Nat.le_mul_of_pos_left _ hn1)))
  have V' : cap.V ≤ (T + 260) * (n * u) := by rw [cV]; exact Nat.mul_le_mul_left _ (up n _ (by omega))
  have U' : cap.U ≤ (T + 260) * (S * u) := by rw [cU]; exact Nat.mul_le_mul_left _ (up S _ (by omega))
  have Q' : cap.Q ≤ (T + 260) * (aboveQ n S * u) := by rw [cQ]; exact Nat.mul_le_mul_left _ (up _ _ (by omega))
  have nu1 : n * lg n ≤ n * u := by have := up n 1 (by omega); rwa [pow_one] at this
  have nu2 : n * lg n ^ 2 ≤ n * u := up n 2 (by omega)
  have srv : (rightText Φ ⟨e', b', T + 260, k + 2, n', K, x, a⟩ n S).S = curveService (aboveMaker Φ ⟨e', b', T + 260, k + 2, n', K, x, a⟩ n S) b' cap := by rw [hcap]; rfl
  have sto : (rightText Φ ⟨e', b', T + 260, k + 2, n', K, x, a⟩ n S).stored = Sized.stored ⟨curveService (aboveMaker Φ ⟨e', b', T + 260, k + 2, n', K, x, a⟩ n S) b' cap, Moments (aboveMaker Φ ⟨e', b', T + 260, k + 2, n', K, x, a⟩ n S) b' cap n⟩ := by rw [hcap]; rfl
  rw [srv, sto]
  have ready : ∀ (W : Truth) (M : ℕ), W.Ok b' → W.n = n → (M + 1) * cap.E ≤ W.es.length → Ready (aboveMaker Φ ⟨e', b', T + 260, k + 2, n', K, x, a⟩ n S) cap W b' M (20 * lg n ^ 2) := fun W M hW hWn hM => by
    rw [cE] at hM
    refine above_ready (Ψ := Ψ) (N := ⟨e', b', T + 260, k + 2, n', K, x, a⟩) (T := T * lg n ^ k) z hn1 hW hWn hM (run W M hW hWn hM) cE (by rw [cV]; exact lim n) (by rw [cU]; exact lim S) ?_
    rw [cQ]; exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (lim _)
  intro A adv valid
  refine ⟨fun t ht => ?_, fun w _ => ⟨?_, fun t => ⟨⟨_, ?_, moments_any hn1 A valid w t⟩, fun x hx l r e => ?_, fun m => ?_⟩⟩⟩
  · refine le_trans (sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (neg_le_neg ?_)) 1)
      (prob_any hn1 A ready valid (enough hB (by omega) hbB (by rw [cE]; exact z.epoch) ht A))
    exact (Nat.le_ceil B).trans (by exact_mod_cast (by omega : ⌈B⌉₊ ≤ b'))
  · refine to_log (Y := n) (by omega) ((start_any hn1 A w).trans ?_) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    rw [← hu]
    exact sum_start nu1 dr V'
  · refine to_log (Y := n) (by omega) ?_ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have Q'' : cap.Q ≤ (T + 260) * (n * u) := Q'.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ q2))
    rw [← hu]
    exact sum_space nu2 dr V' Q''
  · refine to_log (Y := aboveQ n S) (by omega) ((query_any hn1 A valid w t x hx l r e).trans ?_) q1
    have : 1 ≤ aboveQ n S * u := Nat.mul_pos z.q1 u1
    rw [← hu]
    exact sum_ask this Q'
  · have h : ((n + m * S : ℕ) : ℝ) ≤ 2 * ((n : ℝ) + m * S) := by push_cast; have : (0 : ℝ) ≤ (n : ℝ) + m * S := by positivity
                                                                 linarith
    have key : ((RangeLIS.PaperText.E.assignTimes (PaperText.E.play (curveService (aboveMaker Φ ⟨e', b', T + 260, k + 2, n', K, x, a⟩ n S) b' cap) adv t ((curveService (aboveMaker Φ ⟨e', b', T + 260, k + 2, n', K, x, a⟩ n S) b' cap).start w (arr n A)).val A [])).take m).sum ≤ bigD b' (T + 260) * ((n + m * S) * lg n ^ (k + 6)) := by
      refine (assign_any hn1 A valid w t m).trans ?_
      have b1 : lg n ^ 2 ≤ S * u := (by rw [hu]; exact p (by omega) : lg n ^ 2 ≤ u).trans (Nat.le_mul_of_pos_left _ S1)
      have e1 : (n + m * S) * u = n * u + m * (S * u) := by ring
      rw [← hu, e1]
      exact sum_assign (Nat.mul_pos S1 u1) b1 V' U'
    exact (to_log (by omega) key h).trans_eq (by ring)

/-- **The range `S > √n`**: paper 2. -/
theorem trade_bounds {B : ℝ} (hB : 1 ≤ B) : ∃ (K x a κ : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ n S : ℕ, 2 ≤ n → n < S ^ 2 → S ≤ n → (numBits a a n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
    ∀ κ', κ ≤ κ' → CurveBounds (tradeText K x a a S) (TradeStores K x a a S) B D (numBits a a n) n (n * Real.logb 2 n ^ κ') (S * Real.logb 2 n ^ κ') (√((n : ℝ) / S) * Real.logb 2 n ^ κ') := by
  obtain ⟨K, x, κ, D, h⟩ := (PaperText.Below.Trade.trade_all hB).1
  refine ⟨K, x, ⌈B⌉₊, κ, 2 * |D|, by positivity, fun n S hn hS Sn => ?_⟩
  have S2 : 2 ≤ S := by
    by_contra c
    have : S ≤ 1 := by omega
    have := Nat.pow_le_pow_left this 2
    omega
  have pow : n ^ 3 ≤ S ^ 7 := by
    calc n ^ 3 ≤ (S ^ 2) ^ 3 := Nat.pow_le_pow_left hS.le 3
      _ = S ^ 6 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨h1, h2⟩ := h n S ⟨S2, Sn, pow⟩
  have L1 : 1 ≤ Real.logb 2 n := (PaperText.E.lg_le_log hn).2
  have D1 : D ≤ 2 * |D| := by linarith [le_abs_self D, abs_nonneg D]
  have D0 : 0 ≤ |D| := abs_nonneg D
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have s0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  refine ⟨h1.trans (mul_le_mul D1 (pow_le_pow_right₀ L1 (by norm_num)) (by positivity) (by positivity)), fun κ' hκ A adv valid => ?_⟩
  obtain ⟨g1, g2⟩ := h2 A adv valid
  obtain ⟨L, hL⟩ : ∃ L, L = Real.logb 2 n ^ κ := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L', L' = Real.logb 2 n ^ κ' := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have LL : L ≤ L' := by rw [hL, hL']; exact pow_le_pow_right₀ L1 hκ
  have Dn : D * n * L ≤ 2 * |D| * (n * L') := by
    calc D * n * L = D * (n * L) := by ring
      _ ≤ 2 * |D| * (n * L') := mul_le_mul D1 (mul_le_mul_of_nonneg_left LL n0) (by positivity) (by positivity)
  rw [← hL] at g2
  rw [← hL']
  refine ⟨g1, fun w hw => ?_⟩
  obtain ⟨c1, c2⟩ := g2 w hw
  refine ⟨c1.trans Dn, fun t => ?_⟩
  obtain ⟨⟨M, m1, m2⟩, q, as⟩ := c2 t
  refine ⟨⟨M, m1.trans Dn, m2⟩, fun y hy l r e => (q y hy l r e).trans ?_, fun m => (as m).trans ?_⟩
  · have r1 := root_one (by omega : 1 ≤ S) Sn
    have f1 : ((n : ℝ) / (S : ℝ) ^ 2) ^ 4 ≤ 1 := by
      refine pow_le_one₀ (by positivity) ((div_le_one (by have : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
                                                          positivity)).2 ?_)
      exact_mod_cast hS.le
    have f0 : (0 : ℝ) ≤ ((n : ℝ) / (S : ℝ) ^ 2) ^ 4 + √((n : ℝ) / S) := by positivity
    calc D * (((n : ℝ) / (S : ℝ) ^ 2) ^ 4 + √((n : ℝ) / S)) * L ≤ |D| * (2 * √((n : ℝ) / S)) * L' :=
          mul_le_mul (mul_le_mul (le_abs_self D) (by linarith) f0 D0) LL L0 (by positivity)
      _ = _ := by ring
  · have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc (m : ℝ) * (D * S * L) = D * (m * S * L) := by ring
      _ ≤ 2 * |D| * (m * S * L') := mul_le_mul D1 (mul_le_mul_of_nonneg_left LL (by positivity)) (by positivity) (by positivity)
      _ ≤ 2 * |D| * (n * L' + m * (S * L')) := mul_le_mul_of_nonneg_left (by have : 0 ≤ (n : ℝ) * L' := mul_nonneg n0 (L0.trans LL)
                                                                             linarith) (by positivity)

/-- More logarithms, a greater constant. -/
theorem more_logs {S : BelowHalf.Service (List Bool)} {St : PaperText.Below.Trade.Stored} {B D D' x u v L L' : ℝ} {nb n : ℕ} (h : CurveBounds S St B D nb n (x * L) (u * L) (v * L)) (hD : 0 ≤ D) (hD' : D ≤ D') (hL : 0 ≤ L) (hL' : L ≤ L')
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) : CurveBounds S St B D' nb n (x * L') (u * L') (v * L') := fun A adv valid => by
  obtain ⟨h1, h2⟩ := h A adv valid
  have g : ∀ y : ℝ, 0 ≤ y → D * (y * L) ≤ D' * (y * L') := fun y hy => mul_le_mul hD' (mul_le_mul_of_nonneg_left hL' hy) (mul_nonneg hy hL) (hD.trans hD')
  refine ⟨h1, fun w hw => ?_⟩
  obtain ⟨s1, s2⟩ := h2 w hw
  refine ⟨s1.trans (g x hx), fun t => ?_⟩
  obtain ⟨⟨M, m1, m2⟩, q, a⟩ := s2 t
  refine ⟨⟨M, m1.trans (g x hx), m2⟩, fun y hy l r e => (q y hy l r e).trans (g v hv), fun m => (a m).trans ?_⟩
  have := g (x + m * u) (by positivity)
  calc D * (x * L + m * (u * L)) = D * ((x + m * u) * L) := by ring
    _ ≤ _ := this
    _ = _ := by ring

/-- **Above one third only powers of the logarithm are lost** (thm:above-third), from the parts of the step. -/
theorem above_text_of : ThmAbove := by
  intro Φ Ψ b₀ hP ε B hε hB
  obtain ⟨e, he⟩ : ∃ e, e = 3 / 8 * min ε (1 / 6) := ⟨_, rfl⟩
  have m0 : 0 < min ε (1 / 6 : ℝ) := lt_min hε (by norm_num)
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ 1 / 16 := by have := min_le_right ε (1 / 6 : ℝ); rw [he]; linarith
  have e2 : 8 * e / 3 ≤ ε := by have := min_le_left ε (1 / 6 : ℝ); rw [he]; linarith
  obtain ⟨b, hb⟩ : ∃ b, b = max (max b₀ (⌈B⌉₊ + 3)) (⌈100 / e ^ 2⌉₊ + 1) := ⟨_, rfl⟩
  have hbe : 1 < b * (e ^ 2 / 100) := by
    have c1 : 100 / e ^ 2 ≤ ⌈100 / e ^ 2⌉₊ := Nat.le_ceil _
    have c2 : ((⌈100 / e ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast (by omega : ⌈100 / e ^ 2⌉₊ + 1 ≤ b)
    push_cast at c2
    rw [← div_lt_iff₀ (by positivity), one_div_div]; linarith
  obtain ⟨C, k, κ₁, D₁, n₀, d1, right⟩ := above_right (Φ := Φ) (Ψ := Ψ) (hP b (by omega)) e0 e1 hbe hB (by omega)
  obtain ⟨K, x, a, κ₂, D₂, d2, wide⟩ := trade_bounds hB
  have s0 : 0 ≤ scratchK n₀ := Nat.cast_nonneg _
  have g0 : (0 : ℝ) ≤ 7 * drawC b * 3 ^ 6 := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)
  refine ⟨⟨e, b, C, k, n₀, K, x, a⟩, max κ₁ κ₂, D₁ + D₂ + scratchK n₀ + 7 * drawC b * 3 ^ 6, fun n S hn hx hS => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have L1 : 1 ≤ Real.logb 2 n := (PaperText.E.lg_le_log hn).2
  have L6 : (0 : ℝ) ≤ Real.logb 2 n ^ 6 := by positivity
  have S1 : 1 ≤ S := by
    have : (1 : ℝ) ≤ S := (Real.one_le_rpow n1 (by linarith)).trans hx
    exact_mod_cast this
  have x' : (n : ℝ) ^ (1 / 3 + 8 * e / 3) ≤ S := (Real.rpow_le_rpow_of_exponent_le n1 (by linarith)).trans hx
  have r1 := root_one S1 hS
  have s1 : (1 : ℝ) ≤ S := by exact_mod_cast S1
  have k1 : (1 : ℝ) ≤ Real.logb 2 n ^ max κ₁ κ₂ := one_le_pow₀ L1
  intro L
  refine ⟨?_, ?_⟩
  · unfold aboveBits
    split_ifs with h
    · exact (tape_len hn).trans (mul_le_mul_of_nonneg_right (by linarith) L6)
    · exact (wide n S hn (by omega) hS).1.trans (mul_le_mul_of_nonneg_right (by linarith) L6)
  · by_cases small : n < n₀
    · have t1 : aboveText Φ ⟨e, b, C, k, n₀, K, x, a⟩ n S = scratch := if_pos small
      have t2 : AboveStores Φ ⟨e, b, C, k, n₀, K, x, a⟩ n S = (smallText n).stored := if_pos small
      rw [t1, t2]
      exact (scratch_bounds (by omega) small B (one_le_mul_of_one_le_of_one_le n1 k1) (one_le_mul_of_one_le_of_one_le s1 k1) (one_le_mul_of_one_le_of_one_le r1 k1)).more (by linarith) (by positivity) (by positivity) (by positivity)
    · by_cases h : S ^ 2 ≤ n
      · have t1 : aboveText Φ ⟨e, b, C, k, n₀, K, x, a⟩ n S = (rightText Φ ⟨e, b, C, k, n₀, K, x, a⟩ n S).S := (if_neg small).trans (if_pos h)
        have t2 : AboveStores Φ ⟨e, b, C, k, n₀, K, x, a⟩ n S = (rightText Φ ⟨e, b, C, k, n₀, K, x, a⟩ n S).stored := (if_neg small).trans (if_pos h)
        have t3 : aboveBits ⟨e, b, C, k, n₀, K, x, a⟩ n S = tapeBits b n := if_pos h
        rw [t1, t2, t3]
        exact more_logs (right ⟨e, b, C, k, n₀, K, x, a⟩ rfl rfl rfl rfl n S (by omega) x' h) d1 (by linarith) (by positivity) (pow_le_pow_right₀ L1 (le_max_left _ _)) (by linarith) (by linarith) (by linarith)
      · have t1 : aboveText Φ ⟨e, b, C, k, n₀, K, x, a⟩ n S = tradeText K x a a S := (if_neg small).trans (if_neg h)
        have t2 : AboveStores Φ ⟨e, b, C, k, n₀, K, x, a⟩ n S = TradeStores K x a a S := (if_neg small).trans (if_neg h)
        have t3 : aboveBits ⟨e, b, C, k, n₀, K, x, a⟩ n S = numBits a a n := if_neg h
        rw [t1, t2, t3]
        exact ((wide n S hn (by omega) hS).2 _ (le_max_right _ _)).more (by linarith) (by positivity) (by positivity) (by positivity)

end RangeLIS.Curve.Above
