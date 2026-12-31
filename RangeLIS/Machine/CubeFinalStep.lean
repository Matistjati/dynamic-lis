import RangeLIS.Machine.CubeFinalState
import RangeLIS.Machine.CubeFinalReal
import RangeLIS.Machine.CubeFinalRun
import RangeLIS.CubeSpace.SizeClosed

/-!
# The hypotheses of `StepOk` can hold together, for the states that the program reaches

`step_possible`: take any array of `n ≥ 2` cells, any adversary who chooses positions `< n` and values up to `B`, and any number `m` of assignments that are already done, `m + 1 ≤ n ^ a`. Then there is a tape such that on every machine
with this tape whose words are long enough **all** hypotheses of `StepOk` hold together, for the state that the program reaches after the `m` assignments and for the next assignment of the adversary. With `m ≥ 1` this is a
state after assignments that did work: at every state of the run each cell lies in a block that has a slot, so an assignment always runs the event of a block (`Slow.innerS`), not only the log (last clause).

So `StepOk` is not empty. **Not said here**: that the hypotheses hold for the word size of the theorem, `(1000 + q) · bits`; here words are as long as one needs. (That they do is a part of the induction of `run_ok` in
`CubeFinalRun.lean`, from `StartOk` and `StepOk`; no theorem says it alone.) `WholeLIS` does not depend on this file.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeFinal

open Filter
open DynLIS.CubeOuter (side cubePrice startPrice cubeSlow cubeSpace)
open DynLIS.CubeOuter.Space (reached Along)
open DirectLIS (repetitions Adversary Fixed.Supports Fixed.history)
open DynLIS (applyOps vals)
open Final (bits)

variable {n B q : ℕ}

/-- The last of `m + 1` assignments. -/
theorem reached_next {γ : Type} {M R : ℕ} (E : DynLIS.CubeOuter.ChainOps (DynLIS.CubeOuter.Space.State γ) M R) (adv : Adversary) (ω : DirectLIS.Tape (DirectLIS.Shared.Scale M) R) :
    ∀ (m : ℕ) (W : DynLIS.CubeOuter.Space.State γ) (h : List ℕ), ∃ h', (reached E adv ω (m + 1) W h).2 = (reached E adv ω m W h).2 ++ [adv h'] ∧
      (reached E adv ω (m + 1) W h).1 = (E.step ω (reached E adv ω m W h).1 (adv h')).val.1
  | 0, _, h => ⟨h, rfl, rfl⟩
  | m + 1, W, h => by
    obtain ⟨h', e1, e2⟩ := reached_next E adv ω m (E.step ω W (adv h)).val.1 ((E.step ω W (adv h)).val.2 :: h)
    exact ⟨h', congrArg (adv h :: ·) e1, e2⟩

theorem reached_length {γ : Type} {M R : ℕ} (E : DynLIS.CubeOuter.ChainOps (DynLIS.CubeOuter.Space.State γ) M R) (adv : Adversary) (ω : DirectLIS.Tape (DirectLIS.Shared.Scale M) R) :
    ∀ (m : ℕ) (W : DynLIS.CubeOuter.Space.State γ) (h : List ℕ), (reached E adv ω m W h).2.length = m
  | 0, _, _ => rfl
  | m + 1, W, h => congrArg (· + 1) (reached_length E adv ω m _ _)

/-- **Every cell lies in a block with a slot.** -/
theorem block_there {T M R N : ℕ} {ω : DirectLIS.Tape (DirectLIS.Shared.Scale M) R} {A : Finset DynLIS.Arr} {a₀ : DynLIS.Arr} {ops : List (ℕ × ℤ)} {W : CubeState} (ht : 5 ≤ T) (tm : T ≤ M)
    (tape : Fixed.Supports T 1 N A ω) (h₀ : DynLIS.CubeOuter.Space.Fits N B a₀) (h : Jobs.StateOk T M R N B ω A a₀ ops W) {x : ℕ} (hx : x < N) : ∃ s, W.serve.slots.getD (x / M) none = some s := by
  obtain ⟨past, old, new, e, g⟩ := h.ok
  obtain ⟨inv, S⟩ := Jobs.rig_of (R := R) (B := B) ht tm tape
  have hB := h.vals
  have hA := h.along
  rw [← e, List.append_assoc] at hB hA
  have good := Jobs.slow_good S h₀ hB hA
  rw [← g.serve] at good
  obtain ⟨s, hs, -⟩ := good.all.slots (x / M) (Nat.div_le_div_right hx.le)
  exact ⟨s, hs⟩

/-- Long words match the tape, and everything that `big` asks for holds. -/
theorem setting_big {r : ℕ} (hn : 2 ≤ n) (ω : Fin r → Fin (2 ^ ((1000 + q) * bits n B))) (hR : repetitions (n + 3) q ≤ r) (N : ℕ) {L : ℕ} (h₁ : (1000 + q) * bits n B ≤ L) (h₂ : N ≤ L) :
    ∃ σ : Setting, Sim.Matches σ ⟨L, tapeOf ω⟩ ∧ Wide σ n B q ∧ OnTape σ (repetitions (n + 3) q) (wordsOf ω) ∧ Big N σ := by
  have L1 := word_large (q := q) hn B
  obtain ⟨σ, ag, whole, lim, slow, room, fits, read⟩ := CubeRoom.setting_full ⟨L, tapeOf ω⟩ (by change 1872 ≤ L; omega) (2 ^ (L / 2)) Nat.one_le_two_pow le_rfl
  have hL : σ.L = L := ag.word
  have half : L ≤ 2 ^ (L / 2) := by have := half_large σ; rwa [hL] at this
  refine ⟨σ, ag, ⟨whole, slow, room, ?_, fun z hz => fits z (hz.trans_le ?_), matches_real ag⟩, ⟨fun i hi => read i _ (read_tape ω (hi.trans_le hR)).1, fun i hi => fits _ ?_⟩, ⟨slow, by rw [hL]; exact h₂, by rw [lim]; exact h₂.trans half⟩⟩
  · rw [lim]; exact (big_lim hn B q).trans (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right h₁))
  · rw [lim, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self _ 2)
  · rw [(read_tape ω (hi.trans_le hR)).2, Int.natAbs_natCast]; exact (ω ⟨i, _⟩).isLt.trans_le (Nat.pow_le_pow_right (by norm_num) h₁)

/-- The hypotheses of `StepOk` about the state and the next assignment, after `m` assignments of `adv` from `W₀` on; and at every state until then, each cell lies in a block with a slot. -/
structure Together (σ : Setting) (T R n B : ℕ) (ω : DirectLIS.Tape (DirectLIS.Shared.Scale (T ^ 2)) R) (As : Finset DynLIS.Arr) (a₀ : DynLIS.Arr) (adv : Adversary) (W₀ : CubeState) (m : ℕ) (op : ℕ × ℤ) : Prop where
  /-- `op` is what the adversary does next -/
  next : (reached (cubeSpace T (T ^ 2) R) adv ω (m + 1) W₀ []).2 = (reached (cubeSpace T (T ^ 2) R) adv ω m W₀ []).2 ++ [op]
  count : (reached (cubeSpace T (T ^ 2) R) adv ω m W₀ []).2.length = m
  state : Jobs.StateOk T (T ^ 2) R n B ω As a₀ (reached (cubeSpace T (T ^ 2) R) adv ω m W₀ []).2 (reached (cubeSpace T (T ^ 2) R) adv ω m W₀ []).1
  kept : ∃ u, DataR σ (T, R, (reached (cubeSpace T (T ^ 2) R) adv ω m W₀ []).1) u
  cell : op.1 < n
  value : |op.2| ≤ B
  along : Along As a₀ ((reached (cubeSpace T (T ^ 2) R) adv ω m W₀ []).2 ++ [op])
  work : ∀ i ≤ m, ∀ x < n, ∃ s, (reached (cubeSpace T (T ^ 2) R) adv ω i W₀ []).1.serve.slots.getD (x / T ^ 2) none = some s

/-- `Together` on a good tape, in every large setting. -/
theorem together {T R : ℕ} (five : 5 ≤ T) (X : ℕ) {ω : DirectLIS.Tape (DirectLIS.Shared.Scale (T ^ 2)) R} {a₀ : DynLIS.Arr} (hN : a₀.length = n) (hA : ∀ y, some y ∈ a₀ → |y| ≤ B) {adv : Adversary}
    (hadv : ∀ h, (adv h).1 < n ∧ |(adv h).2| ≤ B) (m : ℕ) (good : Fixed.Supports T 1 n (Fixed.history adv a₀ [] (m + 1)) ω) {H₀ H A' : ℤ} {E J : ℕ}
    (small : DynLIS.CubeOuter.Words.state H₀ H A' E J (reached (cubeSpace T (T ^ 2) R) adv ω m ((cubeSpace T (T ^ 2) R).start B ω a₀).val []).1) :
    ∀ᶠ σ in big, ∃ op, Together σ T R n B ω (Fixed.history adv a₀ [] (m + 1)) a₀ adv ((cubeSpace T (T ^ 2) R).start B ω a₀).val m op := by
  have tm : T ≤ T ^ 2 := Nat.le_self_pow (by norm_num) _
  have within : DynLIS.CubeOuter.Within B adv a₀ := ⟨fun v hv => hA v (by simpa [DynLIS.vals] using hv), fun h => (hadv h).2⟩
  subst hN
  have ok := fun i (hi : i ≤ m + 1) => Jobs.states_ok five tm (a₀ := a₀) (B := B) (adv := adv) within (m + 1) good hi
  generalize ((cubeSpace T (T ^ 2) R).start B ω a₀).val = W₀ at *
  obtain ⟨h', e1, -⟩ := reached_next (cubeSpace T (T ^ 2) R) adv ω m W₀ []
  filter_upwards [data_rep T R small] with σ hu
  refine ⟨adv h', e1, reached_length _ adv ω m W₀ [], ok m (Nat.le_succ m), hu, (hadv h').1, (hadv h').2, ?_, fun i hi x hx => block_there five tm good ⟨rfl, within.1⟩ (ok i (by omega)) hx⟩
  rw [← e1]; exact (ok (m + 1) le_rfl).along

/-- **All hypotheses of `StepOk` together**, after `m` assignments of the program, for the next one. -/
theorem step_possible (a e B : ℕ) (hn : 2 ≤ n) (a₀ : DynLIS.Arr) (hN : a₀.length = n) (hA : ∀ y, some y ∈ a₀ → |y| ≤ B) (adv : Adversary) (hadv : ∀ h, (adv h).1 < n ∧ |(adv h).2| ≤ B) (m : ℕ) (hm : m + 1 ≤ n ^ a)
    {q : ℕ} (hq : q = 2 * a + (e + 1) + 8) :
    ∃ (tape : List ℕ) (words : ℕ → ℕ) (As : Finset DynLIS.Arr) (L₀ : ℕ), ∀ L ≥ L₀, (∀ z ∈ tape, z < 2 ^ L) ∧ ∃ σ : Setting, Sim.Matches σ ⟨L, tape⟩ ∧
      Wide σ n B q ∧ OnTape σ (repetitions (n + 3) q) words ∧ Fixed.Supports (side (n + 3)) 1 n As (CubeRoom.table words (side (n + 3)) (repetitions (n + 3) q)) ∧
      ∃ op, Together σ (side (n + 3)) (repetitions (n + 3) q) n B (CubeRoom.table words (side (n + 3)) (repetitions (n + 3) q)) As a₀ adv (startTop q words a₀ B).val.2.2 m op := by
  -- a good tape
  have half : (0 : ℝ) < 1 - 1 / (n : ℝ) ^ (e + 1) := by
    have n2 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have h : (1 : ℝ) < (n : ℝ) ^ (e + 1) := one_lt_pow₀ n2 (Nat.succ_ne_zero e)
    rw [sub_pos, div_lt_one (zero_lt_one.trans h)]; exact h
  have pos := (mul_pos half (by positivity)).trans_le (good_tapes a (e + 1) a₀ hN hn B adv hm)
  rw [← hq] at pos
  obtain ⟨⟨ω₀, good⟩⟩ := (Nat.card_pos_iff.1 (Nat.cast_pos.1 pos)).1
  have hR := (tape_room hn B q).1
  have start := (startTop_val q (wordsOf ω₀) a₀ B).1
  rw [hN] at start
  have within : DynLIS.CubeOuter.Within B adv a₀ := ⟨fun v hv => hA v (by simpa [DynLIS.vals] using hv), fun h => (hadv h).2⟩
  have small := DynLIS.CubeOuter.Words.stored_small n q B n a₀ hN adv within (fun h => (hadv h).1.le) (CubeRoom.table (wordsOf ω₀) (side (n + 3)) (repetitions (n + 3) q)) m
  obtain ⟨N, key⟩ := big_iff.1 (together (DynLIS.CubeOuter.O8.side_five (n + 3)) n hN hA hadv m good small)
  refine ⟨tapeOf ω₀, wordsOf ω₀, Fixed.history adv a₀ [] (m + 1), max N ((1000 + q) * bits n B), fun L hL => ⟨fun z hz => ?_, ?_⟩⟩
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
    exact y.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) ((le_max_right _ _).trans hL))
  obtain ⟨σ, ag, wide, tape, large⟩ := setting_big hn ω₀ hR N ((le_max_right _ _).trans hL) ((le_max_left _ _).trans hL)
  refine ⟨σ, ag, wide, tape, good, ?_⟩
  rw [start]
  exact key σ large

end RangeLIS.Machine.CubeFinal
