import RangeLIS.Curve.ETopMain

/-!
# The size of the stored numbers, part 18: the states of a run on a good tape

**Paper:** `sec:formal`, "The size of the numbers".

**`good_prob`**: with probability at least `1 - n^(-b)` over the fair bits, all answers of the first `t` operations are right **and after each `s ≤ t` operations the frame follows a true history** (`GoodAt`): the group is alive, and it is in the state of `rootScript` after the events of the present epoch.
`right_prob` (`ETopMain.lean`) says the first half; the second half is what a statement about the states needs.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Top

open DynLIS.CubeOuter (lg)
open RangeLIS.Gap (slotN)
open RangeLIS.BelowHalf (Reply)
open RangeLIS.BelowHalf.Odds (tapes)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.E (Op Adversary AllRight arr lisT policy toReq ofReply)
open RangeLIS.PaperText.Below (bits Omega Pr Pr_mono num World)
open RangeLIS.PaperText.Below.Whole (world advOf file_facts events_prefix)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Rates (Plan)

section
variable {n : ℕ} (hn : 1 ≤ n) (A : ℕ → ℤ) {adv : Adversary} (valid : ∀ seen, (adv seen).In n)
variable {M : Maker} {B : ℕ} {cap : Caps} {t b N : ℕ} {χ : Omega (Sample.draws b n) (bits n)}

/-- **One query** does not change the state, and its answer is the one of the true history. -/
theorem sim_report (R : Ready M cap (truthOf hn A valid t cap.E b χ) b N (20 * lg n ^ 2)) (hN : ((world n A).events (advOf adv valid) t).length / cap.E ≤ N)
    {σ : (curveService M B cap).State} {a : ℕ → ℤ} {seen : List (Option ℕ)} {s : ℕ} (hs : s + 1 ≤ t) (h : Sim hn A valid cap t b χ σ a seen s) {l r : ℕ} (e : adv seen = .report l r) :
    Sim hn A valid cap t b χ σ a (some ((curveService M B cap).ask σ (l - 1) (r - 1)).val :: seen) (s + 1) := by
  have k := valid seen
  rw [e] at k
  obtain ⟨k1, k2, k3⟩ := k
  have right : ((curveService M B cap).ask σ (l - 1) (r - 1)).val = lisT a l r := by
    have ar := play_right hn A valid R hN (t - s - 1 + 1) s (by omega) h
    simp only [PaperText.E.play, e] at ar
    exact Option.some.inj (ar _ (List.mem_cons_self ..) l r rfl)
  have eo : advOf adv valid ((world n A).hist (advOf adv valid) s).2 = ⟨.report l r, k1, k2, k3⟩ := Subtype.ext (by show adv _ = _; rw [← h.seen, e])
  have hist : (world n A).hist (advOf adv valid) (s + 1) = (((world n A).hist (advOf adv valid) s).1, ((world n A).hist (advOf adv valid) s).2 ++ [some (lisT a l r)]) := by
    rw [World.hist, eo, h.arr]; rfl
  have evs : (world n A).events (advOf adv valid) (s + 1) = (world n A).events (advOf adv valid) s := by rw [World.events, eo]; exact List.append_nil _
  rw [right]
  exact ⟨by rw [hist]; exact h.file, by rw [hist]; exact h.arr, by rw [hist, h.seen, List.reverse_append]; rfl, by rw [hist]; exact h.mirror, by rw [hist, evs]; exact h.tracks⟩

/-- **The state after `m` more operations** still follows the true history. -/
theorem reach_sim (R : Ready M cap (truthOf hn A valid t cap.E b χ) b N (20 * lg n ^ 2)) (hN : ((world n A).events (advOf adv valid) t).length / cap.E ≤ N) :
    ∀ (m s : ℕ) {σ : (curveService M B cap).State} {a : ℕ → ℤ} {seen : List Reply}, s + m ≤ t → Sim hn A valid cap t b χ σ a (seen.map ofReply) s →
      ∃ a' seen', Sim hn A valid cap t b χ ((curveService M B cap).reach (policy adv) m σ seen).1 a' seen' (s + m)
  | 0, _, _, a, _, _, h => ⟨a, _, h⟩
  | m + 1, s, σ, a, seen, hs, h => by
    have hp : policy adv seen = some (toReq (adv (seen.map ofReply))) := rfl
    rw [show s + (m + 1) = s + 1 + m by omega]
    cases e : adv (seen.map ofReply) with
    | assign p y =>
      rw [e] at hp
      rw [BelowHalf.reach_some _ hp]
      exact reach_sim R hN m (s + 1) (seen := .ack :: seen) (by omega) (sim_assign hn A valid R hN (by omega) h e)
    | report l r =>
      rw [e] at hp
      rw [BelowHalf.reach_some _ hp]
      exact reach_sim R hN m (s + 1) (seen := .len _ :: seen) (by omega) (sim_report hn A valid R hN (by omega) h e)

end

/-- **The frame follows a true history**: `W` is legal, its sample is dense, `D` of its events have come, and its epoch `D / E` is complete in `W`. -/
def GoodAt {M : Maker} (cap : Caps) (b n : ℕ) (F : Frame M) : Prop :=
  ∃ (W : Truth) (D m : ℕ), W.n = n ∧ W.Ok b ∧ (∀ i, W.χ i < 2 ^ bits n) ∧ (D / cap.E + 1) * cap.E ≤ W.es.length ∧ 1 ≤ cap.E ∧ Tracks cap W F D m

variable {P : Plan} {Φ : Step} {Ψ : Sense Φ} {b n c k : ℕ} {C L a ε : ℝ}

/-- **All answers are right and all states are good**, with probability at least `1 - n^(-b)`, for `t` operations with `4 X (t + E) ≤ n^b`. -/
theorem good_prob (hC : 0 < C) (hL : 0 < L) (hε : 0 < ε) (hn : 1 ≤ n) (e1 : 1 ≤ P.E (c * lg n ^ k) n) (e3 : (n : ℝ) * lg n ^ 2 ≤ L * (n : ℝ) ^ a * P.E (c * lg n ^ k) n)
    (H : RatesAt P Ψ b n c k C a ε) (A : ℕ → ℤ) {adv : Adversary} (valid : ∀ seen, (adv seen).In n) {t : ℕ} (ht : 4 * slotN n * (t + P.E (c * lg n ^ k) n) ≤ n ^ b) :
    let cap := capsOf P c k (C + 260 * L + 13) a ε n
    let S := curveService (rootMaker Φ (P.par n) noMaker (P.stage n b)) b cap
    1 - (n : ℝ) ^ (-(b : ℝ)) ≤ prob (tapes (tapeBits b n)) fun w => AllRight (PaperText.E.play S adv t (S.start w (arr n A)).val A []) ∧
      ∀ s ≤ t, GoodAt cap b n (S.reach (policy adv) s (S.start w (arr n A)).val []).1.2 := by
  intro cap S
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
    have hE : cap.E = E := qE.symm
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
    have hN : ((world n A).events (advOf adv valid) t).length / cap.E ≤ N := by rw [hE]; exact qN.symm.le
    have st := sim_start hn A valid (t := t) R.room hw
    refine ⟨play_right hn A valid R hN t 0 (Nat.zero_add t) st, fun s hs => ?_⟩
    obtain ⟨a', seen', h⟩ := reach_sim hn A valid R hN s 0 (seen := []) (by omega) st
    rw [Nat.zero_add] at h
    have hD : ((world n A).events (advOf adv valid) s).length / cap.E ≤ N := by
      obtain ⟨r, hr⟩ := events_prefix (world n A) (advOf adv valid) hs
      refine (Nat.div_le_div_right ?_).trans hN
      rw [hr, List.length_append]; exact Nat.le_add_right _ _
    exact ⟨_, _, _, rfl, ok, fun i => (χ i).isLt, (Nat.mul_le_mul_right _ (Nat.succ_le_succ hD)).trans full, e1, h.tracks⟩

end RangeLIS.Curve.Top
