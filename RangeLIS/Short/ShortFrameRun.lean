import RangeLIS.Short.ShortFrameDefs
import RangeLIS.Curve.KAboveTime
import RangeLIS.Curve.DoorSizeRun

/-!
# Short proof, the frame, part 2: a run on a good tape

**Paper:** `thm:below`, "no limit was reached, and the next answer is right"; `lem:assignments`.

* `Later`: what is spent after the first build is covered by the budgets of the assignments alone.
* **`sim_step`**: so the poor frame does what the frame of the finished proof does with `V - (first build)` more credit; `lifted` states follow the true history (`Sim`).
* **`play_poor`**, `reach_poor`, `start_poor`: all answers are right, all states are good.
* **`good_poor`**: with probability at least `1 - n^(-b)`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open DynLIS.CubeOuter (lg)
open RangeLIS.Gap (slotN)
open RangeLIS.BelowHalf (Reply)
open RangeLIS.BelowHalf.Odds (tapes)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.E (Op Adversary AllRight arr policy toReq ofReply)
open RangeLIS.PaperText.Below (bits Omega Pr Pr_mono num World)
open RangeLIS.PaperText.Below.TextFile (assignT)
open RangeLIS.PaperText.Below.Whole (world advOf file_facts events_prefix)
open RangeLIS.Curve
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Top

/-- **The budget without the first build.** -/
def Later (M : Maker) (cap : Caps) (W : Truth) (N q : ℕ) : Prop := ∀ D m, D ≤ m * q → D / cap.E ≤ N → totalC M W cap.E D ≤ buildC M W cap.E 0 + m * cap.U

section
variable {n : ℕ} (hn : 1 ≤ n) (A : ℕ → ℤ) {adv : Adversary} (valid : ∀ seen, (adv seen).In n)
variable {M : Maker} {B : ℕ} {cap : Caps} {t b N δ : ℕ} {χ : Omega (Sample.draws b n) (bits n)}

/-- The state with `δ` more credit. -/
def lifted (δ : ℕ) (σ : (curveService M B cap).State) : (curveService M B cap).State := (σ.1, lift δ σ.2)

/-- **One assignment**: both frames do the same. -/
theorem sim_step (R : Ready M cap (truthOf hn A valid t cap.E b χ) b N (20 * lg n ^ 2)) (P : Later M cap (truthOf hn A valid t cap.E b χ) N (20 * lg n ^ 2))
    (hδ : δ + buildC M (truthOf hn A valid t cap.E b χ) cap.E 0 = cap.V) (hN : ((world n A).events (advOf adv valid) t).length / cap.E ≤ N)
    {σ : (curveService M B cap).State} {a : ℕ → ℤ} {seen : List (Option ℕ)} {s : ℕ} (hs : s + 1 ≤ t) (h : Sim hn A valid cap t b χ (lifted δ σ) a seen s) {p : ℕ} {y : ℤ} (e : adv seen = .assign p y) :
    Sim hn A valid cap t b χ (lifted δ ((curveService M B cap).assign σ (p - 1) y).val) (Function.update a p y) (none :: seen) (s + 1) := by
  have g := sim_assign (B := B) hn A valid R hN hs h e
  have cnt := events_count hn A valid (s + 1)
  have hD : ((world n A).events (advOf adv valid) (s + 1)).length / cap.E ≤ N := by
    obtain ⟨r, hr⟩ := events_prefix (world n A) (advOf adv valid) hs
    refine (Nat.div_le_div_right ?_).trans hN
    rw [hr, List.length_append]; exact Nat.le_add_right _ _
  have bud := P _ _ cnt hD
  have cr := g.tracks.credit
  have li := g.tracks.live
  have v : ((curveService M B cap).assign (lifted δ σ) (p - 1) y).val = ((assignT σ.1 (p - 1) y).val.1, (pushesT (lift δ σ.2.pay) (assignT σ.1 (p - 1) y).val.2).val) := by
    rw [← lift_pay]; rfl
  have v2 : ((curveService M B cap).assign (lifted δ σ) (p - 1) y).val.2 = (pushesT (lift δ σ.2.pay) (assignT σ.1 (p - 1) y).val.2).val := congrArg Prod.snd v
  rw [v2] at cr li
  have same := pushes_lift (assignT σ.1 (p - 1) y).val.2 (F := σ.2.pay) (δ := δ) (by rw [li]; exact Option.some_ne_none _) (by omega)
  have all : ((curveService M B cap).assign (lifted δ σ) (p - 1) y).val = lifted δ ((curveService M B cap).assign σ (p - 1) y).val := by rw [v, same]; rfl
  rw [← all]
  exact g

/-- A query reads no credit. -/
theorem sim_ask (R : Ready M cap (truthOf hn A valid t cap.E b χ) b N (20 * lg n ^ 2)) (hN : ((world n A).events (advOf adv valid) t).length / cap.E ≤ N)
    {σ : (curveService M B cap).State} {a : ℕ → ℤ} {seen : List (Option ℕ)} {s : ℕ} (hs : s + 1 ≤ t) (h : Sim hn A valid cap t b χ (lifted δ σ) a seen s) {l r : ℕ} (e : adv seen = .report l r) :
    Sim hn A valid cap t b χ (lifted δ σ) a (some ((curveService M B cap).ask σ (l - 1) (r - 1)).val :: seen) (s + 1) :=
  sim_report hn A valid R hN hs h e

/-- **All answers are right.** -/
theorem play_poor (R : Ready M cap (truthOf hn A valid t cap.E b χ) b N (20 * lg n ^ 2)) (P : Later M cap (truthOf hn A valid t cap.E b χ) N (20 * lg n ^ 2))
    (hδ : δ + buildC M (truthOf hn A valid t cap.E b χ) cap.E 0 = cap.V) (hN : ((world n A).events (advOf adv valid) t).length / cap.E ≤ N) :
    ∀ (m s : ℕ) {σ : (curveService M B cap).State} {a : ℕ → ℤ} {seen : List (Option ℕ)}, s + m = t → Sim hn A valid cap t b χ (lifted δ σ) a seen s →
      AllRight (PaperText.E.play (curveService M B cap) adv m σ a seen)
  | 0, _, _, _, _, _, _ => fun _ h => by cases h
  | m + 1, s, σ, a, seen, hs, h => by
    cases e : adv seen with
    | assign p y =>
      have i := play_poor R P hδ hN m (s + 1) (by omega) (sim_step hn A valid R P hδ hN (by omega) h e)
      simp only [PaperText.E.play, e]
      intro x hx l r hx'
      rcases List.mem_cons.1 hx with rfl | hx
      · cases hx'
      · exact i x hx l r hx'
    | report l r =>
      have i := play_poor R P hδ hN m (s + 1) (by omega) (sim_ask hn A valid R hN (by omega) h e)
      have one : ((curveService M B cap).ask σ (l - 1) (r - 1)).val = PaperText.E.lisT a l r := by
        have := play_right (B := B) hn A valid R hN (m + 1) s hs h
        simp only [PaperText.E.play, e] at this
        exact Option.some.inj (this _ List.mem_cons_self l r rfl)
      simp only [PaperText.E.play, e]
      intro x hx l' r' hx'
      rcases List.mem_cons.1 hx with rfl | hx
      · cases hx'; exact congrArg some one
      · exact i x hx l' r' hx'

/-- **The state after `m` more operations** follows the true history, but for the credit. -/
theorem reach_poor (R : Ready M cap (truthOf hn A valid t cap.E b χ) b N (20 * lg n ^ 2)) (P : Later M cap (truthOf hn A valid t cap.E b χ) N (20 * lg n ^ 2))
    (hδ : δ + buildC M (truthOf hn A valid t cap.E b χ) cap.E 0 = cap.V) (hN : ((world n A).events (advOf adv valid) t).length / cap.E ≤ N) :
    ∀ (m s : ℕ) {σ : (curveService M B cap).State} {a : ℕ → ℤ} {seen : List Reply}, s + m ≤ t → Sim hn A valid cap t b χ (lifted δ σ) a (seen.map ofReply) s →
      ∃ a' seen', Sim hn A valid cap t b χ (lifted δ ((curveService M B cap).reach (policy adv) m σ seen).1) a' seen' (s + m)
  | 0, _, _, a, _, _, h => ⟨a, _, h⟩
  | m + 1, s, σ, a, seen, hs, h => by
    have hp : policy adv seen = some (toReq (adv (seen.map ofReply))) := rfl
    rw [show s + (m + 1) = s + 1 + m by omega]
    cases e : adv (seen.map ofReply) with
    | assign p y =>
      rw [e] at hp
      rw [BelowHalf.reach_some _ hp]
      exact reach_poor R P hδ hN m (s + 1) (seen := .ack :: seen) (by omega) (sim_step hn A valid R P hδ hN (by omega) h e)
    | report l r =>
      rw [e] at hp
      rw [BelowHalf.reach_some _ hp]
      exact reach_poor R P hδ hN m (s + 1) (seen := .len _ :: seen) (by omega) (sim_ask hn A valid R hN (by omega) h e)

/-- **The first state**, with the credit that was taken away. -/
theorem start_poor (R : Room M cap (truthOf hn A valid t cap.E b χ) b N) {w : List Bool} (hw : (drawT b n w).val = List.ofFn (num χ)) :
    ∃ δ, δ + buildC M (truthOf hn A valid t cap.E b χ) cap.E 0 = cap.V ∧ Sim (M := M) (B := b) hn A valid cap t b χ (lifted δ ((frameService M b cap).start w (arr n A)).val) A [] 0 := by
  have st := sim_start (M := M) hn A valid R hw
  have t0 : totalC M (truthOf hn A valid t cap.E b χ) cap.E 0 = buildC M (truthOf hn A valid t cap.E b χ) cap.E 0 := by
    unfold totalC; rw [Nat.zero_div, Finset.sum_range_one, Finset.sum_range_zero, Nat.add_zero]
  have cr := st.tracks.credit
  have z : ((world n A).hist (advOf adv valid) 0).1.1.length = 0 := rfl
  have z' : ((world n A).events (advOf adv valid) 0).length = 0 := rfl
  rw [z, z', t0, Nat.zero_mul, Nat.add_zero] at cr
  refine ⟨_, cr, ?_⟩
  have e : ∀ σ : (curveService M b cap).State, lifted σ.2.credit (σ.1, poor σ.2) = σ := fun σ => by
    obtain ⟨f, F⟩ := σ
    unfold lifted lift poor; dsimp only; rw [Nat.zero_add]
  have := e ((curveService M b cap).start w (arr n A)).val
  rw [(frame_start M b cap w (arr n A)).1]
  exact this.symm ▸ st

end

/-- **All answers are right and all states are good**, with probability at least `1 - n^(-b)`, if no history with the dense sample reaches a limit. -/
theorem good_poor {M : Maker} {b n : ℕ} {cap : Caps} (hn : 1 ≤ n) (hE : 1 ≤ cap.E) (A : ℕ → ℤ)
    (H : ∀ (W : Truth) (N : ℕ), W.Ok b → W.n = n → (N + 1) * cap.E ≤ W.es.length → Ready M cap W b N (20 * lg n ^ 2) ∧ Later M cap W N (20 * lg n ^ 2)) {adv : Adversary} (valid : ∀ seen, (adv seen).In n) {t : ℕ} (ht : 4 * slotN n * (t + cap.E) ≤ n ^ b) :
    let S := frameService M b cap
    1 - (n : ℝ) ^ (-(b : ℝ)) ≤ prob (tapes (tapeBits b n)) fun w => AllRight (PaperText.E.play S adv t (S.start w (arr n A)).val A []) ∧
      ∀ s ≤ t, ∃ δ, GoodAt cap b n (lift δ (S.reach (policy adv) s (S.start w (arr n A)).val []).1.2) := by
  intro S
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
    obtain ⟨R, P⟩ := H _ N ok rfl full
    have hN := qN.symm.le
    obtain ⟨δ, hδ, st⟩ := start_poor hn A valid (t := t) R.room hw
    refine ⟨?_, fun s hs => ⟨δ, ?_⟩⟩
    · have e := frame_play (A := M) (B := b) (cap := cap) adv t ((frameService M b cap).start w (arr n A)).val A []
      exact (congrArg AllRight e).mpr (play_poor hn A valid R P hδ hN t 0 (Nat.zero_add t) st)
    · obtain ⟨a', seen', h⟩ := reach_poor hn A valid R P hδ hN s 0 (seen := []) (by omega) st
      rw [Nat.zero_add] at h
      have hD : ((world n A).events (advOf adv valid) s).length / cap.E ≤ N := by
        obtain ⟨r, hr⟩ := events_prefix (world n A) (advOf adv valid) hs
        refine (Nat.div_le_div_right ?_).trans hN
        rw [hr, List.length_append]; exact Nat.le_add_right _ _
      have g : GoodAt cap b n (lifted δ ((curveService M b cap).reach (policy adv) s ((frameService M b cap).start w (arr n A)).val []).1).2 :=
        ⟨_, _, _, rfl, ok, fun i => (χ i).isLt, (Nat.mul_le_mul_right _ (Nat.succ_le_succ hD)).trans full, hE, h.tracks⟩
      have e := frame_reach (A := M) (B := b) (cap := cap) (policy adv) s ((frameService M b cap).start w (arr n A)).val []
      exact (congrArg (fun r : (curveService M b cap).State × List (ℕ × ℤ) => GoodAt cap b n (lift δ r.1.2)) e).mpr g

end RangeLIS.Short
