import RangeLIS.Short.ShortFrameRun
import RangeLIS.Short.PlanTop

/-!
# Short proof, the frame, part 3: **every tape**

**Paper:** `lem:assignments`, `sec:limits`: "So for every outcome the time is bounded as in the dense case, and so is the space."

* `start_frame`, **`assign_frame`**, `ask_frame`, `moments_frame`: preprocessing; the first `m` assignments, **for every `m` and without the term of the preprocessing**; a query; the space.
* **`outer_later`**: "The build of the next epoch costs `≤ K n`, and since `n ≤ E S`, this is `≤ K S` for each of the `E` events of the epoch that has just ended."
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open DynLIS.CubeOuter (lg)
open RangeLIS.Gap (slotN)
open RangeLIS.PaperText.E (Op Adversary policy assignTimes arr)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.PaperText.Below.TextFile (fileRunT fileCostT eventsT file_run_T file_cost_T file_phases_T file_cells_T file_once_T)
open RangeLIS.Curve
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Top
open RangeLIS.Curve.Above

variable {M : Maker} {b n : ℕ} {cap : Caps}

/-- The state after preprocessing. -/
def first (M : Maker) (b : ℕ) (cap : Caps) (w : List Bool) (L : List ℤ) : (curveService M b cap).State := ((frameService M b cap).start w L).val

theorem poor_keeps (A : ℕ → ℤ) (w : List Bool) : Keeps cap (PaperText.Below.TextFile.buildT (arr n A)).val.own.size (Sample.draws b (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size) (first M b cap w (arr n A)).2 ∧
    (first M b cap w (arr n A)).2.credit = 0 := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -, -⟩ := start_keeps M b cap w (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size (PaperText.Below.TextFile.buildT (arr n A)).val.own
  exact ⟨⟨h1, h2, h3, h4⟩, rfl⟩

/-- **After the first build**, for every number of events. -/
theorem outer_later {A : Outer} {W : Truth} {b n S T Q N : ℕ} (H : A.Good b n S T Q) (hS : 1 ≤ S) (hn : 1 ≤ n) (hW : W.Ok b) (hWn : W.n = n) (hN : (N + 1) * (S * aboveR n S) ≤ W.es.length)
    {cap : Caps} (hE : cap.E = S * aboveR n S) (hU : (40 * T + 260) * lg n ^ 2 * S ≤ cap.U) : Later A.maker cap W N (20 * lg n ^ 2) := by
  intro D m hD hDM
  have nE := R_grid (n := n) hS
  have E1 : 1 ≤ S * aboveR n S := Nat.mul_pos hS (R_pos hS hn)
  obtain ⟨E, qE⟩ : ∃ E, E = S * aboveR n S := ⟨_, rfl⟩
  have X1 : W.X + 1 ≤ 13 * n := by have := hW.pos.2; rw [hWn] at this; omega
  obtain ⟨h1, h2, -⟩ := H
  rw [← qE] at h1 h2 hE nE E1 hN
  rw [hE] at hDM ⊢
  have full : ∀ k ≤ N, (k + 1) * E ≤ W.es.length := fun k hk => (Nat.mul_le_mul_right _ (by omega)).trans hN
  have bd : ∀ k ≤ N, buildC A.maker W E k ≤ (T + 13) * n := fun k hk => by
    rw [build_run]; have := h1 W hW hWn k (full k hk); rw [Nat.add_mul]; omega
  have pr : ∀ k ≤ N, ∀ M ≤ E, ∑ i ∈ Finset.range M, (rootScript A.maker W E k).price W.seed i ≤ T * S * M := fun k hk M hM => by
    rw [Finset.sum_congr rfl fun i hi => price_run A (full k hk) ((Finset.mem_range.1 hi).trans_le hM)]
    exact (h2 W hW hWn k (full k hk) M hM).trans_eq (by ring)
  have b1 : ∑ k ∈ Finset.range (D / E), buildC A.maker W E (k + 1) ≤ D / E * ((T + 13) * n) :=
    (Finset.sum_le_card_nsmul _ _ _ fun k hk => bd (k + 1) (by have := Finset.mem_range.1 hk; omega)).trans_eq (by rw [Finset.card_range, smul_eq_mul])
  have b2 : ∑ t ∈ Finset.range D, eventC A.maker W E t ≤ T * S * D := by
    have := events_sum E1 (fun k i => (rootScript A.maker W E k).price W.seed i) (T * S) (D / E) (D % E) (Nat.mod_lt _ E1).le fun k hk M hM _ => pr k (hk.trans hDM) M hM
    rwa [Nat.div_add_mod'] at this
  have d1 : D / E * n ≤ D * S := by
    calc _ ≤ D / E * (S * E) := Nat.mul_le_mul_left _ nE
      _ = D / E * E * S := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have d2 : D * S ≤ m * (20 * lg n ^ 2) * S := Nat.mul_le_mul_right _ hD
  have u := Nat.mul_le_mul_left m hU
  have e1 : D / E * ((T + 13) * n) = (T + 13) * (D / E * n) := by ring
  have e2 := Nat.mul_le_mul_left (T + 13) d1
  have e3 : (T + 13) * (D * S) + T * S * D = (2 * T + 13) * (D * S) := by ring
  have e4 := Nat.mul_le_mul_left (2 * T + 13) d2
  have e5 : (2 * T + 13) * (m * (20 * lg n ^ 2) * S) = m * ((40 * T + 260) * lg n ^ 2 * S) := by ring
  unfold totalC
  rw [Finset.sum_range_succ']
  omega

section
variable (hn : 1 ≤ n) (A : ℕ → ℤ)
include hn

/-- **Preprocessing.** -/
theorem start_frame (w : List Bool) : ((frameService M b cap).start w (arr n A)).cost ≤ 232 * (n * lg n) + (Sample.draws b n * (bits n + 3) + bits n) + 3 * cap.V + 1 := by
  rw [(frame_start M b cap w (arr n A)).2]
  exact Nat.succ_le_succ (start_any hn A w)

/-- **The first `m` assignments**, for every `m`, on every tape. -/
theorem assign_frame {adv : Adversary} (valid : ∀ seen, (adv seen).In n) (w : List Bool) (t m : ℕ) :
    ((assignTimes (PaperText.E.play (frameService M b cap) adv t ((frameService M b cap).start w (arr n A)).val A [])).take m).sum ≤ m * (1300 * lg n ^ 2 + 3 * cap.U + 1) := by
  obtain ⟨s1, s2⟩ := poor_keeps (M := M) (b := b) (cap := cap) (n := n) A w
  obtain ⟨as, h1, h2, h3⟩ := (times_every (B := b) valid t (first M b cap w (arr n A)) A [] s1).2 m
  have same : PaperText.E.play (frameService M b cap) adv t ((frameService M b cap).start w (arr n A)).val A [] = PaperText.E.play (curveService M b cap) adv t (first M b cap w (arr n A)) A [] := frame_play adv t _ A []
  rw [same]
  have h2' : ∀ x ∈ as, x.1 < (arr n A).length := by rw [PaperText.E.length_arr]; exact h2
  have c1 := file_cost_T (arr n A) as h2'
  have c2 := file_phases_T (arr n A) as h2'
  rw [PaperText.E.length_arr] at c1 c2
  have c1' : fileCostT (first M b cap w (arr n A)).1 as ≤ as.length * (1200 * lg n ^ 2) := c1
  have c2' : (eventsT (first M b cap w (arr n A)).1 as).length ≤ as.length * (20 * lg n ^ 2) := c2
  have e : as.length * (1300 * lg n ^ 2 + 3 * cap.U + 1) = as.length * (1200 * lg n ^ 2) + 5 * (as.length * (20 * lg n ^ 2)) + as.length * (3 * cap.U + 1) := by ring
  have g := Nat.mul_le_mul_right (1300 * lg n ^ 2 + 3 * cap.U + 1) h1
  omega

omit hn in
/-- **A query.** -/
theorem ask_frame {adv : Adversary} (valid : ∀ seen, (adv seen).In n) (w : List Bool) (t : ℕ) :
    ∀ x ∈ PaperText.E.play (frameService M b cap) adv t ((frameService M b cap).start w (arr n A)).val A [], ∀ l r, x.op = .report l r → x.steps ≤ cap.Q + 3 := by
  have same : PaperText.E.play (frameService M b cap) adv t ((frameService M b cap).start w (arr n A)).val A [] = PaperText.E.play (curveService M b cap) adv t (first M b cap w (arr n A)) A [] := frame_play adv t _ A []
  rw [same]
  exact (times_every (B := b) valid t (first M b cap w (arr n A)) A [] (poor_keeps A w).1).1

/-- **Space** after any number of operations, and at every moment of the next one. -/
theorem moments_frame {adv : Adversary} (valid : ∀ seen, (adv seen).In n) (w : List Bool) (t : ℕ) :
    Moments M b cap n ((frameService M b cap).reach (policy adv) t ((frameService M b cap).start w (arr n A)).val []).1 (1717 * (n * lg n ^ 2) + (Sample.draws b n * (bits n + 3) + bits n) + 7 * cap.V + cap.Q) := by
  obtain ⟨k1, k2, k3⟩ := parts_any hn A
  obtain ⟨s1, -⟩ := poor_keeps (M := M) (b := b) (cap := cap) A w
  obtain ⟨as, h2, h3, h4⟩ := reach_every (B := b) valid t (first M b cap w (arr n A)) [] s1
  have h2' : ∀ x ∈ as, x.1 < (arr n A).length := by rw [PaperText.E.length_arr]; exact h2
  have inv := (file_run_T (arr n A) as h2').1
  have len : (BelowHalf.arrayRun (arr n A) as).length = n := by rw [BelowHalf.length_arrayRun, PaperText.E.length_arr]
  have f := file_cells_T inv
  rw [len] at f
  have nl : n ≤ n * lg n ^ 2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (lg_one n))
  have once : ∀ p v, p < n → (PaperText.Below.TextFile.assignT (fileRunT (first M b cap w (arr n A)).1 as) p v).cost ≤ 1640 * (n * lg n ^ 2) := fun p v hp => by
    have := file_once_T inv (p := p) (by rw [len]; exact hp) v
    rw [len, Nat.mul_assoc] at this; exact this
  -- the words of any state with this file
  have words : ∀ G : Frame M, Keeps cap (PaperText.Below.TextFile.buildT (arr n A)).val.own.size (Sample.draws b (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size) G →
      stateWords (A := M) (fileRunT (first M b cap w (arr n A)).1 as, G) ≤ 70 * n + (Sample.draws b n * (bits n + 3) + bits n) + cap.V := fun G hG => by
    unfold stateWords
    rw [hG.size, hG.rand, k1, k2]
    have f' : (fileRunT (first M b cap w (arr n A)).1 as).cells ≤ 29 * (n + 1) := f
    have u := hG.used
    have d : Sample.draws b n * 3 ≤ Sample.draws b n * (bits n + 3) := Nat.mul_le_mul_left _ (by omega)
    dsimp only
    omega
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ((curveService M b cap).reach (policy adv) t (first M b cap w (arr n A)) []).1 := ⟨_, rfl⟩
  have same : ((frameService M b cap).reach (policy adv) t ((frameService M b cap).start w (arr n A)).val []).1 = σ := (congrArg Prod.fst (frame_reach (A := M) (policy adv) t (first M b cap w (arr n A)) [])).trans hσ.symm
  rw [same]
  clear same
  rw [← hσ] at h3 h4
  obtain ⟨G, Fr⟩ := σ
  dsimp only at h3 h4
  subst h3
  refine ⟨fun l r => ?_, fun p v hp => ?_, fun p v hp zs z _ => ?_⟩
  · have w1 := words Fr h4
    have q1 := ask_every (B := b) (σ := (fileRunT (first M b cap w (arr n A)).1 as, Fr)) h4 l r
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

end

end RangeLIS.Short
