import RangeLIS.Curve.ETopReady
import RangeLIS.Curve.ETopTimes
import RangeLIS.Curve.ETopSmall

/-!
# The theorem of the paper for the whole curve

**Paper:** a statement of the longer text (`thm:main`), `sec:epochs`.  `curve_text_of` belongs to a statement of the longer text (`thm:main`).

`right_prob`: all answers of `t ≤ n^B` operations are right with probability at least `1 - n^(-B)`.  `curve_large`: the theorem for all large `n`.  **`curve_text_of`**: `CurveText`, for every `n ≥ 2`, from the parts of one step of the induction.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open DynLIS.CubeOuter (lg)
open RangeLIS.Gap (slotN)
open RangeLIS.BelowHalf.Odds (tapes)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.E (Adversary AllRight arr)
open RangeLIS.PaperText.Below (bits Omega Pr Pr_mono num)
open RangeLIS.PaperText.Below.Whole (world advOf file_facts)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Rates (Plan curve)

variable {P : Plan} {Φ : Step} {Ψ : Sense Φ} {b n c k : ℕ} {C L a ε : ℝ}

/-- What `rates_full` says at `n`, for two events accounts of `lem:file`. -/
def RatesAt (P : Plan) {Φ : Step} (Ψ : Sense Φ) (b n c k : ℕ) (C a ε : ℝ) : Prop :=
  ∀ (o : Maker) (z : Spec o) (W : Truth) (N : ℕ) (events file : ℕ → ℕ), W.Ok b → W.n = n → let E := P.E (c * lg n ^ k) n; (N + 1) * E ≤ W.es.length →
    (∀ m, ∑ i ∈ Finset.range m, file i ≤ 20 * lg n ^ 2 * m ∧ ∑ i ∈ Finset.range m, events i ≤ 20 * lg n ^ 2 * m) → let R := P.run Ψ b n z W E N events file
    (∀ m : ℕ, (((R.epoch 0).build + R.assign m : ℕ) : ℝ) ≤ C * ((n : ℝ) ^ (1 + ε) + m * (n : ℝ) ^ a)) ∧
    (∀ t < (N + 1) * E, ∀ x j, 0 ≤ x → x ≤ j → j ≤ (n : ℤ) → (R.ask t x j).val = (rootPlace W 0).score W t x j ∧ ((R.ask t x j).cost : ℝ) ≤ C * (n : ℝ) ^ (curve a + ε)) ∧
    ∀ i, (((R.epoch i).build + ∑ t ∈ Finset.range R.E, (R.epoch i).event t : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (1 + ε)

/-- **All answers are right with probability at least `1 - n^(-b)`**, for `t` operations with `4 X (t + E) ≤ n^b`. -/
theorem right_prob (hC : 0 < C) (hL : 0 < L) (hε : 0 < ε) (hn : 1 ≤ n) (e1 : 1 ≤ P.E (c * lg n ^ k) n) (e3 : (n : ℝ) * lg n ^ 2 ≤ L * (n : ℝ) ^ a * P.E (c * lg n ^ k) n)
    (H : RatesAt P Ψ b n c k C a ε) (A : ℕ → ℤ) {adv : Adversary} (valid : ∀ seen, (adv seen).In n) {t : ℕ} (ht : 4 * slotN n * (t + P.E (c * lg n ^ k) n) ≤ n ^ b) :
    let S := curveService (rootMaker Φ (P.par n) noMaker (P.stage n b)) b (capsOf P c k (C + 260 * L + 13) a ε n)
    1 - (n : ℝ) ^ (-(b : ℝ)) ≤ prob (tapes (tapeBits b n)) fun w => AllRight (PaperText.E.play S adv t (S.start w (arr n A)).val A []) := by
  intro S
  obtain ⟨E, qE⟩ : ∃ E, E = P.E (c * lg n ^ k) n := ⟨_, rfl⟩
  rw [← qE] at ht
  have x1 : n ≤ slotN n := (file_facts hn A).1.1
  have ht' : t + E ≤ n ^ b := (Nat.le_mul_of_pos_left _ (by omega)).trans ht
  have dense := Sample.file_dense b n hn A (pad hn adv valid t) (t + E) ht'
  let q : List ℕ → Prop := fun l => ∃ χ : Omega (Sample.draws b n) (bits n), l = List.ofFn (num χ) ∧
    Sample.AllDense (Sample.bins n) (bits n) (slotN n) n ((world n A).pts (world n A).init) ((world n A).events (pad hn adv valid t) (t + E)) (num χ)
  refine dense.trans ((Pr_mono fun χ hχ => ?_).trans ((prob_words b n q).symm.le.trans (prob_more _ fun w hw => ?_)))
  · exact ⟨χ, rfl, hχ⟩
  · obtain ⟨χ, hw, hd⟩ := hw
    have hE : (capsOf P c k (C + 260 * L + 13) a ε n).E = E := qE.symm
    have ok := truth_ok hn A valid (t := t) (E := E) (b := b) (χ := χ) ht hd
    obtain ⟨N, qN⟩ : ∃ N, N = ((world n A).events (advOf adv valid) t).length / E := ⟨_, rfl⟩
    have full : (N + 1) * E ≤ (truthOf hn A valid t E b χ).es.length := by
      have := pad_length hn A valid t E
      have h := Nat.div_mul_le_self ((world n A).events (advOf adv valid) t).length E
      rw [← qN] at h
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right h E).trans this
    have r := H noMaker noSpec (truthOf hn A valid t E b χ) N (fun _ => 20 * lg n ^ 2) (fun _ => 0) ok rfl (by rw [← qE]; exact full) fun m => by
      constructor
      · rw [Finset.sum_const_zero]; exact Nat.zero_le _
      · rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
    have R := ready_of (Ψ := Ψ) hC hL hε hn e1 e3 ok rfl (by rw [← qE]; exact full) r
    subst qE
    exact play_right hn A valid R (by rw [hE]; exact qN.symm.le) t 0 (Nat.zero_add t) (sim_start hn A valid R.room hw)

/-- The numbers of operations of the theorem. -/
theorem enough {B : ℝ} (hB : 1 ≤ B) {n b t E : ℕ} (hn : 96 ≤ n) (hb : ⌈B⌉₊ + 3 ≤ b) (hE : E ≤ n) (ht : (t : ℝ) ≤ (n : ℝ) ^ B) (A : ℕ → ℤ) : 4 * slotN n * (t + E) ≤ n ^ b := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have t1 : t ≤ n ^ ⌈B⌉₊ := by
    have : (t : ℝ) ≤ ((n ^ ⌈B⌉₊ : ℕ) : ℝ) := by
      push_cast; rw [← Real.rpow_natCast]; exact ht.trans (Real.rpow_le_rpow_of_exponent_le n1 (Nat.le_ceil B))
    exact_mod_cast this
  have b1 : 1 ≤ ⌈B⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have n2 : n ≤ n ^ ⌈B⌉₊ := Nat.le_self_pow (by omega) n
  have x := (file_facts (by omega : 1 ≤ n) A).1.2.1
  calc 4 * slotN n * (t + E) ≤ 4 * (12 * n) * (n ^ ⌈B⌉₊ + n ^ ⌈B⌉₊) := Nat.mul_le_mul (Nat.mul_le_mul_left _ x) (Nat.add_le_add t1 (hE.trans n2))
    _ = 96 * (n * n ^ ⌈B⌉₊) := by ring
    _ ≤ n * (n * n ^ ⌈B⌉₊) := Nat.mul_le_mul_right _ hn
    _ = n ^ (⌈B⌉₊ + 2) := by ring
    _ ≤ n ^ b := Nat.pow_le_pow_right (by omega) (by omega)

theorem tape_len {b n : ℕ} (hn : 2 ≤ n) : (tapeBits b n : ℝ) ≤ (7 * drawC b * 3 ^ 6 : ℝ) * Real.logb 2 n ^ 6 := by
  have h1 : tapeBits b n ≤ 7 * drawC b * lg n ^ 6 := (tapeBits_le b n).trans_eq (by unfold drawC; ring)
  have h2 : (lg n : ℝ) ≤ 3 * Real.logb 2 n := (PaperText.E.lg_le_log hn).1
  have d0 : (0 : ℝ) ≤ 7 * (drawC b : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  calc (tapeBits b n : ℝ) ≤ ((7 * drawC b * lg n ^ 6 : ℕ) : ℝ) := Nat.cast_le.2 h1
    _ = 7 * (drawC b : ℝ) * (lg n : ℝ) ^ 6 := by push_cast; ring
    _ ≤ 7 * (drawC b : ℝ) * (3 * Real.logb 2 n) ^ 6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 6) d0
    _ = _ := by ring

theorem curve_nonneg {a : ℝ} (ha : a ≤ 1) : 0 ≤ curve a := (by linarith : (0 : ℝ) ≤ (1 - a) / 2).trans (le_max_right _ _)

/-- A greater constant. -/
theorem CurveBounds.more {S : BelowHalf.Service (List Bool)} {St : PaperText.Below.Trade.Stored} {B D D' X U V : ℝ} {nb n : ℕ} (h : CurveBounds S St B D nb n X U V) (hD : D ≤ D') (hX : 0 ≤ X) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    CurveBounds S St B D' nb n X U V := fun A adv valid => by
  obtain ⟨h1, h2⟩ := h A adv valid
  refine ⟨h1, fun w hw => ?_⟩
  obtain ⟨s1, s2⟩ := h2 w hw
  refine ⟨s1.trans (mul_le_mul_of_nonneg_right hD hX), fun t => ?_⟩
  obtain ⟨⟨M, m1, m2⟩, q, a⟩ := s2 t
  exact ⟨⟨M, m1.trans (mul_le_mul_of_nonneg_right hD hX), m2⟩, fun x hx l r e => (q x hx l r e).trans (mul_le_mul_of_nonneg_right hD hV), fun m => (a m).trans (mul_le_mul_of_nonneg_right hD (by positivity))⟩

/-- **The theorem for all large `n`**, from the parts of the step. -/
theorem curve_large (Φ : ℕ → Step) (Ψ : ∀ b, Sense (Φ b)) (b₀ : ℕ) (hP : ∀ b, b₀ ≤ b → Ind.Parts b (Φ b) (Ψ b)) {a ε B : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 < ε) (hB : 1 ≤ B) :
    ∃ (P : Plan) (b c k : ℕ) (C D : ℝ) (n₀ : ℕ), 0 ≤ D ∧ ∀ n, n₀ ≤ n → let A := rootMaker (Φ b) (P.par n) noMaker (P.stage n b)
      CurveBounds (curveText Φ P b c k C a ε n) (Sized.stored ⟨curveText Φ P b c k C a ε n, Moments A b (capsOf P c k C a ε n) n⟩) B D (tapeBits b n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (curve a + ε)) := by
  obtain ⟨P, B₀, -, h⟩ := Rates.rates_full ha ha' hε
  obtain ⟨b, hb⟩ : ∃ b, b = max (max B₀ b₀) (⌈B⌉₊ + 3) := ⟨_, rfl⟩
  obtain ⟨C, L, c, k, n₀, hC, -, hL, h⟩ := h b (by omega) (hP b (by omega)) 20 2 2
  obtain ⟨K₁, K₁0, l1⟩ := Rates.lg_small 6 hε
  obtain ⟨K₂, K₂0, l2⟩ := Rates.lg_small 2 ha
  have hC' : 0 < C + 260 * L + 13 := by positivity
  have big0 : 0 ≤ bigK b (C + 260 * L + 13) (K₁ + K₂) := by
    unfold bigK
    have : (0 : ℝ) ≤ 10 * (drawC b : ℝ) + 1700 := add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)
    have := mul_nonneg (by positivity : 0 ≤ K₁ + K₂) this
    linarith
  refine ⟨P, b, c, k, C + 260 * L + 13, bigK b (C + 260 * L + 13) (K₁ + K₂), max n₀ 96, big0, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have F : Few a ε (K₁ + K₂) n := ⟨hn1, by positivity, (l1 n hn1).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), (l2 n hn1).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  obtain ⟨⟨e1, e2, e3⟩, r⟩ := h n (by omega)
  refine fun A adv valid => ⟨fun t ht => ?_, fun w _ => ⟨start_time F hε hC' A w, fun t => ⟨moments F hε hC' A ha valid w t, fun x hx l r e => ?_, fun m => assign_time F hε hC' A ha valid w t m⟩⟩⟩
  · refine le_trans (sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (neg_le_neg ?_)) 1)
      (right_prob (Ψ := Ψ b) hC hL hε hn1 e1 e3 r A valid (enough hB (by omega) (by omega) e2 ht A))
    exact (Nat.le_ceil B).trans (by exact_mod_cast (by omega : ⌈B⌉₊ ≤ b))
  · obtain ⟨s1, -, -⟩ := start_keeps (rootMaker (Φ b) (P.par n) noMaker (P.stage n b)) b (capsOf P c k (C + 260 * L + 13) a ε n) w (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size (PaperText.Below.TextFile.buildT (arr n A)).val.own
    exact query_time F hε hC' (curve_nonneg ha') ((times_every (B := b) valid t ((curveText Φ P b c k (C + 260 * L + 13) a ε n).start w (arr n A)).val A [] s1).1 x hx l r e)

/-- **The theorem for the whole curve**, for every `n ≥ 2`. -/
theorem curve_text_of (Φ : ℕ → Step) (Ψ : ∀ b, Sense (Φ b)) (b₀ : ℕ) (hP : ∀ b, b₀ ≤ b → Ind.Parts b (Φ b) (Ψ b)) : CurveText Φ := by
  intro a ε B ha ha' hε hB
  obtain ⟨P, b, c, k, C, D, n₀, D0, h⟩ := curve_large Φ Ψ b₀ hP ha ha' hε hB
  have g0 : (0 : ℝ) ≤ 7 * drawC b * 3 ^ 6 := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)
  have s0 : 0 ≤ scratchK n₀ := Nat.cast_nonneg _
  refine ⟨P, b, c, k, C, D + scratchK n₀ + 7 * drawC b * 3 ^ 6, n₀, fun n hn => ⟨(tape_len hn).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), ?_⟩⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have c0 := curve_nonneg ha'
  have x1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 + ε) := Real.one_le_rpow n1 (by linarith)
  have x2 : (1 : ℝ) ≤ (n : ℝ) ^ a := Real.one_le_rpow n1 ha.le
  have x3 : (1 : ℝ) ≤ (n : ℝ) ^ (curve a + ε) := Real.one_le_rpow n1 (by linarith)
  by_cases hs : n < n₀
  · have e : wholeText Φ P b c k C a ε n₀ n = ⟨scratch, fun σ M => σ.size + 1 ≤ M ∧ ∀ l r, r < n → σ.size + (scratch.ask σ l r).cost ≤ M⟩ := if_pos hs
    rw [e]
    exact (scratch_bounds (by omega) hs B x1 x2 x3).more (by linarith) (by linarith) (by linarith) (by linarith)
  · have e : wholeText Φ P b c k C a ε n₀ n = ⟨curveText Φ P b c k C a ε n, Moments (rootMaker (Φ b) (P.par n) noMaker (P.stage n b)) b (capsOf P c k C a ε n) n⟩ := if_neg hs
    rw [e]
    exact (h n (by omega)).more (by linarith) (by linarith) (by linarith) (by linarith)

/-- **The point `(1/3, 1/3)`.** -/
theorem curve_third_of {Φ : ℕ → Step} (h : CurveText Φ) : CurveThird Φ := by
  intro ε B hε hB
  have e : curve (1 / 3) = 1 / 3 := by unfold curve; norm_num
  have := h (1 / 3) ε B (by norm_num) (by norm_num) hε hB
  rw [e] at this; exact this

end RangeLIS.Curve.Top
