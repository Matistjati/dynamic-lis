import RangeLIS.Curve.ETopEvery
import RangeLIS.Curve.ETopStatements

/-!
# The whole structure, part 9: time and space on every tape, in powers of `n`

**Paper:** a statement of the longer text (`thm:main`), `sec:epochs`.

`Few`: "the logarithms are small": `lg⁶ n ≤ K n^ε`, `lg² n ≤ K n^a`.  `start_time`, `space`, `moments`, `query_time`, `assign_time`: the bounds of `CurveBounds` with the constant `bigK`, for any program of a group.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open Steps
open DynLIS.CubeOuter (lg)
open RangeLIS.Gap (slotN)
open RangeLIS.PaperText.E (Op Adversary policy assignTimes arr)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.PaperText.Below.TextFile (FileT FileInvT fileRunT fileCostT eventsT file_run_T file_cost_T file_phases_T file_cells_T file_once_T)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Rates (curve)

/-- The factor of `lg⁵ n` in the number of random integers. -/
def drawC (b : ℕ) : ℕ := 16 * (3 * b + 20) * 7 ^ 5

/-- The constant of the bounds. -/
noncomputable def bigK (b : ℕ) (C K : ℝ) : ℝ := K * (10 * drawC b + 1700) + 8 * C + 100

structure Few (a ε K : ℝ) (n : ℕ) : Prop where
  n1 : 1 ≤ n
  K0 : 0 ≤ K
  six : (lg n : ℝ) ^ 6 ≤ K * (n : ℝ) ^ ε
  two : (lg n : ℝ) ^ 2 ≤ K * (n : ℝ) ^ a

variable {M : Maker} {P : Rates.Plan} {b c k n : ℕ} {C a ε K : ℝ}

theorem lg_one (n : ℕ) : 1 ≤ lg n := Nat.le_add_left _ _

theorem ceil_le {x : ℝ} (h : 0 ≤ x) : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one h).le

/-- `X = n^(1+ε)`: what is below it. -/
theorem few_big (F : Few a ε K n) (hε : 0 < ε) : (1 : ℝ) ≤ n ∧ (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) ∧ (n : ℝ) * lg n ≤ K * (n : ℝ) ^ (1 + ε) ∧ (lg n : ℝ) ^ 6 ≤ K * (n : ℝ) ^ (1 + ε) ∧ (lg n : ℝ) ≤ K * (n : ℝ) ^ (1 + ε) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast F.n1
  have n0 : (0 : ℝ) < n := by linarith
  have l1 : (1 : ℝ) ≤ lg n := by exact_mod_cast lg_one n
  have l6 : (lg n : ℝ) ≤ (lg n : ℝ) ^ 6 := le_self_pow₀ l1 (by norm_num)
  have e : (n : ℝ) ^ (1 + ε) = n * (n : ℝ) ^ ε := by rw [Real.rpow_add n0, Real.rpow_one]
  have p : (n : ℝ) ^ ε ≤ (n : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
  have q : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow n1 hε.le
  have s := F.six
  have r := mul_le_mul_of_nonneg_left p F.K0
  refine ⟨n1, by rw [e]; nlinarith, ?_, s.trans r, (l6.trans s).trans r⟩
  calc (n : ℝ) * lg n ≤ n * (K * (n : ℝ) ^ ε) := mul_le_mul_of_nonneg_left (l6.trans s) n0.le
    _ = _ := by rw [e]; ring

theorem draws_real (F : Few a ε K n) (hε : 0 < ε) : ((Sample.draws b n * (bits n + 3) + bits n : ℕ) : ℝ) ≤ (10 * drawC b * K + 7 * K) * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨-, -, -, x6, x1⟩ := few_big F hε
  have h1 : Sample.draws b n * (bits n + 3) + bits n ≤ 10 * drawC b * lg n ^ 6 + 7 * lg n := by
    have hb := Rates.bits_le n
    have hl := lg_one n
    refine Nat.add_le_add ?_ hb
    have hd : Sample.draws b n ≤ drawC b * lg n ^ 5 := draws_le b n
    have e : drawC b * lg n ^ 5 * (10 * lg n) = 10 * drawC b * lg n ^ 6 := by generalize drawC b = q; ring
    rw [← e]
    exact Nat.mul_le_mul hd (by omega)
  calc _ ≤ ((10 * drawC b * lg n ^ 6 + 7 * lg n : ℕ) : ℝ) := Nat.cast_le.2 h1
    _ = 10 * drawC b * (lg n : ℝ) ^ 6 + 7 * lg n := by push_cast; ring
    _ ≤ 10 * drawC b * (K * (n : ℝ) ^ (1 + ε)) + 7 * (K * (n : ℝ) ^ (1 + ε)) :=
      add_le_add (mul_le_mul_of_nonneg_left x6 (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (mul_le_mul_of_nonneg_left x1 (by norm_num))
    _ = _ := by ring

section
variable (F : Few a ε K n) (hε : 0 < ε) (hC : 0 < C) (A : ℕ → ℤ)
include F hε hC

theorem start_parts : (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size = n ∧ (PaperText.Below.TextFile.buildT (arr n A)).val.own.size = slotN n ∧ slotN n ≤ 12 * n := by
  obtain ⟨-, -, -, h1, h2, -, -⟩ := (PaperText.Below.TextFile.buildT_spec (arr n A)).1.stands
  rw [PaperText.E.length_arr] at h2
  exact ⟨by rw [h1, List.size_toArray, PaperText.E.length_arr], h2, (PaperText.Below.Whole.file_facts F.n1 A).1.2.1⟩

/-- **Preprocessing.** -/
theorem start_time (w : List Bool) : (((curveService M b (capsOf P c k C a ε n)).start w (arr n A)).cost : ℝ) ≤ bigK b C K * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := few_big F hε
  obtain ⟨k1, k2, k3⟩ := start_parts F hε hC A
  have h1 := (PaperText.Below.TextFile.buildT_spec (arr n A)).2
  rw [PaperText.E.length_arr] at h1
  have h2 := (start_keeps M b (capsOf P c k C a ε n) w n (PaperText.Below.TextFile.buildT (arr n A)).val.own).2.2
  rw [k2] at h2
  have e : ((curveService M b (capsOf P c k C a ε n)).start w (arr n A)).cost = (PaperText.Below.TextFile.buildT (arr n A)).cost + ((startT M b (capsOf P c k C a ε n) w n (PaperText.Below.TextFile.buildT (arr n A)).val.own).cost + 0) := by
    show _ + ((startT M b _ w (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size _).cost + 0) = _
    rw [k1]
  have hV : ((capsOf P c k C a ε n).V : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) + 1 := ceil_le (by positivity)
  have h3 := draws_real (b := b) F hε
  have h4 : ((curveService M b (capsOf P c k C a ε n)).start w (arr n A)).cost ≤ 200 * (n * lg n) + (Sample.draws b n * (bits n + 3) + bits n) + 24 * n + 3 * (capsOf P c k C a ε n).V + 8 := by
    have : 100 * (n + 1) * lg n ≤ 200 * (n * lg n) := by
      calc 100 * (n + 1) * lg n ≤ 100 * (2 * n) * lg n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by have := F.n1; omega))
        _ = _ := by ring
    have h1' : (PaperText.Below.TextFile.buildT (arr n A)).cost ≤ 100 * (n + 1) * lg n := h1
    omega
  have K0 := F.K0
  have d0 : (0 : ℝ) ≤ drawC b := Nat.cast_nonneg _
  have X0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by positivity
  calc _ ≤ ((200 * (n * lg n) + (Sample.draws b n * (bits n + 3) + bits n) + 24 * n + 3 * (capsOf P c k C a ε n).V + 8 : ℕ) : ℝ) := Nat.cast_le.2 h4
    _ = 200 * ((n : ℝ) * lg n) + ((Sample.draws b n * (bits n + 3) + bits n : ℕ) : ℝ) + 24 * n + 3 * ((capsOf P c k C a ε n).V : ℝ) + 8 := by push_cast; ring
    _ ≤ (K * (10 * drawC b + 207) + 3 * C + 35) * (n : ℝ) ^ (1 + ε) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold bigK; nlinarith) X0

/-- **A query.** -/
theorem query_time (ha : 0 ≤ curve a) {x : ℕ} (h : x ≤ (capsOf P c k C a ε n).Q + 3) : (x : ℝ) ≤ bigK b C K * (n : ℝ) ^ (curve a + ε) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast F.n1
  have Y1 : (1 : ℝ) ≤ (n : ℝ) ^ (curve a + ε) := Real.one_le_rpow n1 (by linarith)
  have hQ : ((capsOf P c k C a ε n).Q : ℝ) ≤ C * (n : ℝ) ^ (curve a + ε) + 1 := ceil_le (by positivity)
  have K0 := F.K0
  have d0 : (0 : ℝ) ≤ drawC b := Nat.cast_nonneg _
  calc (x : ℝ) ≤ ((capsOf P c k C a ε n).Q : ℝ) + 3 := by exact_mod_cast h
    _ ≤ (C + 4) * (n : ℝ) ^ (curve a + ε) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold bigK; nlinarith [mul_nonneg K0 d0]) (by linarith)

/-- **The first `m` assignments.** -/
theorem assign_time (ha : 0 < a) {adv : Adversary} (valid : ∀ seen, (adv seen).In n) (w : List Bool) (t m : ℕ) :
    (((assignTimes (PaperText.E.play (curveService M b (capsOf P c k C a ε n)) adv t ((curveService M b (capsOf P c k C a ε n)).start w (arr n A)).val A [])).take m).sum : ℝ) ≤ bigK b C K * ((n : ℝ) ^ (1 + ε) + m * (n : ℝ) ^ a) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := few_big F hε
  obtain ⟨k1, k2, k3⟩ := start_parts F hε hC A
  obtain ⟨s1, s2, -⟩ := start_keeps M b (capsOf P c k C a ε n) w (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size (PaperText.Below.TextFile.buildT (arr n A)).val.own
  obtain ⟨as, h1, h2, h3⟩ := (times_every (B := b) valid t ((curveService M b (capsOf P c k C a ε n)).start w (arr n A)).val A [] s1).2 m
  have h2' : ∀ x ∈ as, x.1 < (arr n A).length := by rw [PaperText.E.length_arr]; exact h2
  have c1 := file_cost_T (arr n A) as h2'
  have c2 := file_phases_T (arr n A) as h2'
  rw [PaperText.E.length_arr] at c1 c2
  have hV : ((capsOf P c k C a ε n).V : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) + 1 := ceil_le (by positivity)
  have hU : ((capsOf P c k C a ε n).U : ℝ) ≤ C * (n : ℝ) ^ a + 1 := ceil_le (by positivity)
  have h4 : ((assignTimes (PaperText.E.play (curveService M b (capsOf P c k C a ε n)) adv t ((curveService M b (capsOf P c k C a ε n)).start w (arr n A)).val A [])).take m).sum ≤
      3 * (capsOf P c k C a ε n).V + m * (1300 * lg n ^ 2 + 3 * (capsOf P c k C a ε n).U + 1) := by
    have c1' : fileCostT ((curveService M b (capsOf P c k C a ε n)).start w (arr n A)).val.1 as ≤ as.length * (1200 * lg n ^ 2) := c1
    have c2' : (eventsT ((curveService M b (capsOf P c k C a ε n)).start w (arr n A)).val.1 as).length ≤ as.length * (20 * lg n ^ 2) := c2
    have s2' : ((curveService M b (capsOf P c k C a ε n)).start w (arr n A)).val.2.credit ≤ (capsOf P c k C a ε n).V := s2
    have e : as.length * (1300 * lg n ^ 2 + 3 * (capsOf P c k C a ε n).U + 1) = as.length * (1200 * lg n ^ 2) + 5 * (as.length * (20 * lg n ^ 2)) + as.length * (3 * (capsOf P c k C a ε n).U + 1) := by ring
    have g := Nat.mul_le_mul_right (1300 * lg n ^ 2 + 3 * (capsOf P c k C a ε n).U + 1) h1
    omega
  have K0 := F.K0
  have d0 : (0 : ℝ) ≤ drawC b := Nat.cast_nonneg _
  have a1 : (1 : ℝ) ≤ (n : ℝ) ^ a := Real.one_le_rpow x0 ha.le
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have l2 := F.two
  have X0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by positivity
  have Y0 : (0 : ℝ) ≤ m * (n : ℝ) ^ a := by positivity
  have mY : (m : ℝ) ≤ m * (n : ℝ) ^ a := le_mul_of_one_le_right m0 a1
  have B1 : 3 * C + 3 ≤ bigK b C K := by unfold bigK; nlinarith [mul_nonneg K0 d0]
  have B2 : 1300 * K + 3 * C + 4 ≤ bigK b C K := by unfold bigK; nlinarith [mul_nonneg K0 d0]
  calc _ ≤ ((3 * (capsOf P c k C a ε n).V + m * (1300 * lg n ^ 2 + 3 * (capsOf P c k C a ε n).U + 1) : ℕ) : ℝ) := Nat.cast_le.2 h4
    _ = 3 * ((capsOf P c k C a ε n).V : ℝ) + m * (1300 * (lg n : ℝ) ^ 2 + 3 * ((capsOf P c k C a ε n).U : ℝ) + 1) := by push_cast; ring
    _ ≤ 3 * (C * (n : ℝ) ^ (1 + ε) + 1) + m * (1300 * (K * (n : ℝ) ^ a) + 3 * (C * (n : ℝ) ^ a + 1) + 1) := by gcongr
    _ = 3 * C * (n : ℝ) ^ (1 + ε) + 3 + (1300 * K + 3 * C) * (m * (n : ℝ) ^ a) + 4 * m := by ring
    _ ≤ (3 * C + 3) * (n : ℝ) ^ (1 + ε) + (1300 * K + 3 * C + 4) * (m * (n : ℝ) ^ a) := by linarith
    _ ≤ bigK b C K * (n : ℝ) ^ (1 + ε) + bigK b C K * (m * (n : ℝ) ^ a) := add_le_add (mul_le_mul_of_nonneg_right B1 X0) (mul_le_mul_of_nonneg_right B2 Y0)
    _ = _ := by ring

theorem curve_le (ha : 0 < a) : curve a ≤ 1 := max_le (by linarith) (by linarith)

/-- **Space** after any number of operations, and at every moment of the next one. -/
theorem moments (ha : 0 < a) {adv : Adversary} (valid : ∀ seen, (adv seen).In n) (w : List Bool) (t : ℕ) :
    ∃ N : ℕ, (N : ℝ) ≤ bigK b C K * (n : ℝ) ^ (1 + ε) ∧ Moments M b (capsOf P c k C a ε n) n ((curveService M b (capsOf P c k C a ε n)).reach (policy adv) t ((curveService M b (capsOf P c k C a ε n)).start w (arr n A)).val []).1 N := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := few_big F hε
  obtain ⟨k1, k2, k3⟩ := start_parts F hε hC A
  obtain ⟨s1, -, -⟩ := start_keeps M b (capsOf P c k C a ε n) w (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size (PaperText.Below.TextFile.buildT (arr n A)).val.own
  obtain ⟨as, h2, h3, h4⟩ := reach_every (B := b) valid t ((curveService M b (capsOf P c k C a ε n)).start w (arr n A)).val [] s1
  have h2' : ∀ x ∈ as, x.1 < (arr n A).length := by rw [PaperText.E.length_arr]; exact h2
  have inv := (file_run_T (arr n A) as h2').1
  have len : (BelowHalf.arrayRun (arr n A) as).length = n := by rw [BelowHalf.length_arrayRun, PaperText.E.length_arr]
  have f := file_cells_T inv
  rw [len] at f
  have once : ∀ p v, p < n → (PaperText.Below.TextFile.assignT (fileRunT ((curveService M b (capsOf P c k C a ε n)).start w (arr n A)).val.1 as) p v).cost ≤ 1640 * (n * lg n ^ 2) := fun p v hp => by
    have := file_once_T inv (p := p) (by rw [len]; exact hp) v
    rw [len, Nat.mul_assoc] at this; exact this
  have hV : ((capsOf P c k C a ε n).V : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) + 1 := ceil_le (by positivity)
  have hQ : ((capsOf P c k C a ε n).Q : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) + 1 :=
    (ceil_le (by positivity)).trans (by have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le x0 (by have := curve_le F hε hC ha; linarith : curve a + ε ≤ 1 + ε)) hC.le; linarith)
  have hd := draws_real (b := b) F hε
  have K0 := F.K0
  have two : (n : ℝ) * (lg n : ℝ) ^ 2 ≤ K * (n : ℝ) ^ (1 + ε) := by
    have n0 : (0 : ℝ) < n := by linarith
    have l1 : (1 : ℝ) ≤ lg n := by exact_mod_cast lg_one n
    calc (n : ℝ) * (lg n : ℝ) ^ 2 ≤ n * (K * (n : ℝ) ^ ε) := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ l1 (by norm_num)).trans F.six) n0.le
      _ = _ := by rw [Real.rpow_add n0, Real.rpow_one]; ring
  -- the words of any state with this file
  have words : ∀ G : Frame M, Keeps (capsOf P c k C a ε n) (PaperText.Below.TextFile.buildT (arr n A)).val.own.size (Sample.draws b (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size) G →
      stateWords (A := M) (fileRunT ((curveService M b (capsOf P c k C a ε n)).start w (arr n A)).val.1 as, G) ≤ 70 * n + (Sample.draws b n * (bits n + 3) + bits n) + (capsOf P c k C a ε n).V := fun G hG => by
    unfold stateWords
    rw [hG.size, hG.rand, k1, k2]
    have f' : (fileRunT ((curveService M b (capsOf P c k C a ε n)).start w (arr n A)).val.1 as).cells ≤ 29 * (n + 1) := f
    have u := hG.used
    have d : Sample.draws b n * 3 ≤ Sample.draws b n * (bits n + 3) := Nat.mul_le_mul_left _ (by omega)
    have := F.n1
    dsimp only
    omega
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ((curveService M b (capsOf P c k C a ε n)).reach (policy adv) t ((curveService M b (capsOf P c k C a ε n)).start w (arr n A)).val []).1 := ⟨_, rfl⟩
  rw [← hσ] at h3 h4 ⊢
  obtain ⟨G, Fr⟩ := σ
  dsimp only at h3 h4
  subst h3
  refine ⟨70 * n + (Sample.draws b n * (bits n + 3) + bits n) + 7 * (capsOf P c k C a ε n).V + (capsOf P c k C a ε n).Q + 1640 * (n * lg n ^ 2) + 7, ?_, ⟨fun l r => ?_, fun p v hp => ?_, fun p v hp zs z _ => ?_⟩⟩
  · have d0 : (0 : ℝ) ≤ drawC b := Nat.cast_nonneg _
    have X0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by positivity
    calc _ = 70 * (n : ℝ) + ((Sample.draws b n * (bits n + 3) + bits n : ℕ) : ℝ) + 7 * ((capsOf P c k C a ε n).V : ℝ) + ((capsOf P c k C a ε n).Q : ℝ) + 1640 * ((n : ℝ) * (lg n : ℝ) ^ 2) + 7 := by push_cast; ring
      _ ≤ (K * (10 * drawC b + 1647) + 8 * C + 85) * (n : ℝ) ^ (1 + ε) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold bigK; nlinarith) X0
  · have w1 := words Fr h4
    have q1 := ask_every (B := b) (σ := (fileRunT ((curveService M b (capsOf P c k C a ε n)).start w (arr n A)).val.1 as, Fr)) h4 l r
    omega
  · have w1 := words Fr h4
    have o1 := once p v hp
    dsimp only
    omega
  · have kp : Keeps (capsOf P c k C a ε n) (PaperText.Below.TextFile.buildT (arr n A)).val.own.size (Sample.draws b (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size) Fr.pay := ⟨h4.caps, h4.size, h4.rand, h4.used⟩
    have g := (pushes_keeps zs kp).1
    have w1 := words _ g
    have o1 := once p v hp
    have p1 := push_once g z
    dsimp only
    omega

end

end RangeLIS.Curve.Top
