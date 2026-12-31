import RangeLIS.Curve.KAboveReady
import RangeLIS.Curve.ETopMain

/-!
# Above one third: time, space and probability of the frame, for any limits

**Paper:** `thm:above-third`.

`ETopTimes.lean` and `right_prob` (`ETopMain.lean`) speak of the limits `capsOf` (powers of `n`).  Here the same for every `cap`, in natural numbers: **`start_any`**, **`assign_any`**, **`moments_any`** (on every tape), and **`prob_any`** (from `Ready` for all histories).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Above

open Steps
open DynLIS.CubeOuter (lg)
open RangeLIS.Gap (slotN)
open RangeLIS.BelowHalf.Odds (tapes)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.E (Op Adversary policy assignTimes AllRight arr)
open RangeLIS.PaperText.Below (bits Omega Pr Pr_mono num)
open RangeLIS.PaperText.Below.Whole (world advOf file_facts)
open RangeLIS.PaperText.Below.TextFile (FileT FileInvT fileRunT fileCostT eventsT file_run_T file_cost_T file_phases_T file_cells_T file_once_T)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Top

variable {M : Maker} {b n : ℕ} {cap : Caps}

theorem draws_nat (b n : ℕ) : Sample.draws b n * (bits n + 3) + bits n ≤ (10 * drawC b + 7) * lg n ^ 6 := by
  have hb := Rates.bits_le n
  have hl := lg_one n
  have hd : Sample.draws b n ≤ drawC b * lg n ^ 5 := draws_le b n
  have l6 : lg n ≤ lg n ^ 6 := Nat.le_self_pow (by norm_num) _
  calc _ ≤ drawC b * lg n ^ 5 * (10 * lg n) + 7 * lg n ^ 6 := Nat.add_le_add (Nat.mul_le_mul hd (by omega)) (by omega)
    _ = _ := by generalize drawC b = q; ring

section
variable (hn : 1 ≤ n) (A : ℕ → ℤ)
include hn

theorem parts_any : (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size = n ∧ (PaperText.Below.TextFile.buildT (arr n A)).val.own.size = slotN n ∧ slotN n ≤ 12 * n := by
  obtain ⟨-, -, -, h1, h2, -, -⟩ := (PaperText.Below.TextFile.buildT_spec (arr n A)).1.stands
  rw [PaperText.E.length_arr] at h2
  exact ⟨by rw [h1, List.size_toArray, PaperText.E.length_arr], h2, (file_facts hn A).1.2.1⟩

/-- **Preprocessing.** -/
theorem start_any (w : List Bool) : ((curveService M b cap).start w (arr n A)).cost ≤ 232 * (n * lg n) + (Sample.draws b n * (bits n + 3) + bits n) + 3 * cap.V := by
  obtain ⟨k1, k2, k3⟩ := parts_any hn A
  have h1 := (PaperText.Below.TextFile.buildT_spec (arr n A)).2
  rw [PaperText.E.length_arr] at h1
  have h2 := (start_keeps M b cap w n (PaperText.Below.TextFile.buildT (arr n A)).val.own).2.2
  rw [k2] at h2
  have e : ((curveService M b cap).start w (arr n A)).cost = (PaperText.Below.TextFile.buildT (arr n A)).cost + ((startT M b cap w n (PaperText.Below.TextFile.buildT (arr n A)).val.own).cost + 0) := by
    show _ + ((startT M b _ w (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size _).cost + 0) = _
    rw [k1]
  have : 100 * (n + 1) * lg n ≤ 200 * (n * lg n) := by
    calc 100 * (n + 1) * lg n ≤ 100 * (2 * n) * lg n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have h1' : (PaperText.Below.TextFile.buildT (arr n A)).cost ≤ 100 * (n + 1) * lg n := h1
  have nl : n ≤ n * lg n := Nat.le_mul_of_pos_right _ (lg_one n)
  omega

/-- **The first `m` assignments.** -/
theorem assign_any {adv : Adversary} (valid : ∀ seen, (adv seen).In n) (w : List Bool) (t m : ℕ) :
    ((assignTimes (PaperText.E.play (curveService M b cap) adv t ((curveService M b cap).start w (arr n A)).val A [])).take m).sum ≤ 3 * cap.V + m * (1300 * lg n ^ 2 + 3 * cap.U + 1) := by
  obtain ⟨s1, s2, -⟩ := start_keeps M b cap w (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size (PaperText.Below.TextFile.buildT (arr n A)).val.own
  obtain ⟨as, h1, h2, h3⟩ := (times_every (B := b) valid t ((curveService M b cap).start w (arr n A)).val A [] s1).2 m
  have h2' : ∀ x ∈ as, x.1 < (arr n A).length := by rw [PaperText.E.length_arr]; exact h2
  have c1 := file_cost_T (arr n A) as h2'
  have c2 := file_phases_T (arr n A) as h2'
  rw [PaperText.E.length_arr] at c1 c2
  have c1' : fileCostT ((curveService M b cap).start w (arr n A)).val.1 as ≤ as.length * (1200 * lg n ^ 2) := c1
  have c2' : (eventsT ((curveService M b cap).start w (arr n A)).val.1 as).length ≤ as.length * (20 * lg n ^ 2) := c2
  have s2' : ((curveService M b cap).start w (arr n A)).val.2.credit ≤ cap.V := s2
  have e : as.length * (1300 * lg n ^ 2 + 3 * cap.U + 1) = as.length * (1200 * lg n ^ 2) + 5 * (as.length * (20 * lg n ^ 2)) + as.length * (3 * cap.U + 1) := by ring
  have g := Nat.mul_le_mul_right (1300 * lg n ^ 2 + 3 * cap.U + 1) h1
  omega

/-- **A query.** -/
theorem query_any {adv : Adversary} (valid : ∀ seen, (adv seen).In n) (w : List Bool) (t : ℕ) :
    ∀ x ∈ PaperText.E.play (curveService M b cap) adv t ((curveService M b cap).start w (arr n A)).val A [], ∀ l r, x.op = .report l r → x.steps ≤ cap.Q + 3 := by
  obtain ⟨s1, -, -⟩ := start_keeps M b cap w (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size (PaperText.Below.TextFile.buildT (arr n A)).val.own
  exact (times_every (B := b) valid t ((curveService M b cap).start w (arr n A)).val A [] s1).1

/-- **Space** after any number of operations, and at every moment of the next one. -/
theorem moments_any {adv : Adversary} (valid : ∀ seen, (adv seen).In n) (w : List Bool) (t : ℕ) :
    Moments M b cap n ((curveService M b cap).reach (policy adv) t ((curveService M b cap).start w (arr n A)).val []).1 (1717 * (n * lg n ^ 2) + (Sample.draws b n * (bits n + 3) + bits n) + 7 * cap.V + cap.Q) := by
  obtain ⟨k1, k2, k3⟩ := parts_any hn A
  obtain ⟨s1, -, -⟩ := start_keeps M b cap w (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size (PaperText.Below.TextFile.buildT (arr n A)).val.own
  obtain ⟨as, h2, h3, h4⟩ := reach_every (B := b) valid t ((curveService M b cap).start w (arr n A)).val [] s1
  have h2' : ∀ x ∈ as, x.1 < (arr n A).length := by rw [PaperText.E.length_arr]; exact h2
  have inv := (file_run_T (arr n A) as h2').1
  have len : (BelowHalf.arrayRun (arr n A) as).length = n := by rw [BelowHalf.length_arrayRun, PaperText.E.length_arr]
  have f := file_cells_T inv
  rw [len] at f
  have nl : n ≤ n * lg n ^ 2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (lg_one n))
  have once : ∀ p v, p < n → (PaperText.Below.TextFile.assignT (fileRunT ((curveService M b cap).start w (arr n A)).val.1 as) p v).cost ≤ 1640 * (n * lg n ^ 2) := fun p v hp => by
    have := file_once_T inv (p := p) (by rw [len]; exact hp) v
    rw [len, Nat.mul_assoc] at this; exact this
  -- the words of any state with this file
  have words : ∀ G : Frame M, Keeps cap (PaperText.Below.TextFile.buildT (arr n A)).val.own.size (Sample.draws b (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size) G →
      stateWords (A := M) (fileRunT ((curveService M b cap).start w (arr n A)).val.1 as, G) ≤ 70 * n + (Sample.draws b n * (bits n + 3) + bits n) + cap.V := fun G hG => by
    unfold stateWords
    rw [hG.size, hG.rand, k1, k2]
    have f' : (fileRunT ((curveService M b cap).start w (arr n A)).val.1 as).cells ≤ 29 * (n + 1) := f
    have u := hG.used
    have d : Sample.draws b n * 3 ≤ Sample.draws b n * (bits n + 3) := Nat.mul_le_mul_left _ (by omega)
    dsimp only
    omega
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ((curveService M b cap).reach (policy adv) t ((curveService M b cap).start w (arr n A)).val []).1 := ⟨_, rfl⟩
  rw [← hσ] at h3 h4 ⊢
  obtain ⟨G, Fr⟩ := σ
  dsimp only at h3 h4
  subst h3
  refine ⟨fun l r => ?_, fun p v hp => ?_, fun p v hp zs z _ => ?_⟩
  · have w1 := words Fr h4
    have q1 := ask_every (B := b) (σ := (fileRunT ((curveService M b cap).start w (arr n A)).val.1 as, Fr)) h4 l r
    omega
  · have w1 := words Fr h4
    have o1 := once p v hp
    dsimp only
    omega
  · have kp : Keeps cap (PaperText.Below.TextFile.buildT (arr n A)).val.own.size (Sample.draws b (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size) Fr.pay := ⟨h4.caps, h4.size, h4.rand, h4.used⟩
    have g := (pushes_keeps zs kp).1
    have w1 := words _ g
    have o1 := once p v hp
    have p1 := push_once g z
    dsimp only
    omega

/-- **All answers are right with probability at least `1 - n^(-b)`**, for `t` operations with `4 X (t + E) ≤ n^b`, if no history with the dense sample reaches a limit. -/
theorem prob_any (H : ∀ (W : Truth) (N : ℕ), W.Ok b → W.n = n → (N + 1) * cap.E ≤ W.es.length → Ready M cap W b N (20 * lg n ^ 2)) {adv : Adversary} (valid : ∀ seen, (adv seen).In n) {t : ℕ} (ht : 4 * slotN n * (t + cap.E) ≤ n ^ b) :
    1 - (n : ℝ) ^ (-(b : ℝ)) ≤ prob (tapes (tapeBits b n)) fun w => AllRight (PaperText.E.play (curveService M b cap) adv t ((curveService M b cap).start w (arr n A)).val A []) := by
  have x1 : n ≤ slotN n := (file_facts hn A).1.1
  have ht' : t + cap.E ≤ n ^ b := (Nat.le_mul_of_pos_left _ (by omega)).trans ht
  have dense := Sample.file_dense b n hn A (pad hn adv valid t) (t + cap.E) ht'
  let q : List ℕ → Prop := fun l => ∃ χ : Omega (Sample.draws b n) (bits n), l = List.ofFn (num χ) ∧
    Sample.AllDense (Sample.bins n) (bits n) (slotN n) n ((world n A).pts (world n A).init) ((world n A).events (pad hn adv valid t) (t + cap.E)) (num χ)
  refine dense.trans ((Pr_mono fun χ hχ => ?_).trans ((prob_words b n q).symm.le.trans (prob_more _ fun w hw => ?_)))
  · exact ⟨χ, rfl, hχ⟩
  · obtain ⟨χ, hw, hd⟩ := hw
    have ok := truth_ok hn A valid (t := t) (E := cap.E) (b := b) (χ := χ) ht hd
    obtain ⟨N, qN⟩ : ∃ N, N = ((world n A).events (advOf adv valid) t).length / cap.E := ⟨_, rfl⟩
    have full : (N + 1) * cap.E ≤ (truthOf hn A valid t cap.E b χ).es.length := by
      have := pad_length hn A valid t cap.E
      have h := Nat.div_mul_le_self ((world n A).events (advOf adv valid) t).length cap.E
      rw [← qN] at h
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right h cap.E).trans this
    have R := H _ N ok rfl full
    exact play_right hn A valid R qN.symm.le t 0 (Nat.zero_add t) (sim_start hn A valid R.room hw)

end

end RangeLIS.Curve.Above
