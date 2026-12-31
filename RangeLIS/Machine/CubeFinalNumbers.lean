import RangeLIS.Machine.CubeFinal
import RangeLIS.Machine.CubeFinalFacts
import RangeLIS.Machine.CubeRoomNumbers

/-!
# The second theorem with its constant

`wholeLIS_of` (`CubeFinal.lean`) says that there is a constant `C`. Here `C` is **every** number from `(78 · 10 ^ 9 + 7) · timeC` on (`claim_at`), and this is at most `2 ^ 951` (`heapC_big`). So the claim holds with
`C = 2 ^ 951` (`claim`). `Claim` is the body of `WholeLIS`, word for word.

The parts of `C`: `2 ^ 671` for the counted steps, `(8 · 10 ^ 70 + 105) · 126` for the machine steps of one counted step, and `78 · 10 ^ 9 + 7` for the space.

`one_run_at` has the proof of `one_run`; only the constant is not hidden.

What it does NOT say: that so large a `C` is needed. `StartOk` and `StepOk` are hypotheses here; `CubeFinalJoin.lean` proves them.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeFinal

open DynLIS.CubeOuter (side cubeSpace)
open DirectLIS (repetitions Fixed.Supports Fixed.history Fixed.head_history)
open Final (bits Play Each Correct Event Op)

variable {n B q : ℕ}

/-! ### The constant -/

/-- The constant of the theorem on the heap machine. -/
def heapC : ℕ := 2 ^ 951

/-- No numeral has more than 236 bits here, so nobody computes a large power. -/
theorem heapC_big : (78 * 10 ^ 9 + 7) * timeC ≤ heapC := by
  have h1 : (78 * 10 ^ 9 + 7 : ℕ) ≤ 2 ^ 37 := by norm_num
  have h2 : 8 * topK + 105 ≤ 2 ^ 236 := by norm_num [topK]
  have h3 : (126 : ℕ) ≤ 2 ^ 7 := by norm_num
  have e : heapC = 2 ^ 37 * (2 ^ 236 * (2 ^ 7 * 2 ^ 671)) := by unfold heapC; rw [← pow_add, ← pow_add, ← pow_add]
  rw [e]
  unfold timeC
  exact Nat.mul_le_mul h1 (Nat.mul_le_mul h2 (Nat.mul_le_mul_right _ h3))

attribute [local irreducible] heapC timeC

-- the programs are large terms, and nothing here looks into them
attribute [local irreducible] init prog

/-- **On each good tape** the programs do what the theorem says, for every `C` that is large enough. -/
theorem one_run_at (start : StartOk) (step : StepOk) {C : ℕ} (hC : (78 * 10 ^ 9 + 7) * timeC ≤ C) (n B q r s : ℕ) (A : List (Option ℤ)) (policy : List ℤ → Op)
    (ω : Fin r → Fin (2 ^ ((1000 + q) * bits n B))) (hn : 2 ≤ n) (hq : 8 ≤ q) (hN : A.length = n) (hA : ∀ y, some y ∈ A → |y| ≤ B) (fair : Fair n B policy) (hR : repetitions (n + 3) q ≤ r)
    (good : Fixed.Supports (side (n + 3)) 1 n (Fixed.history (advOf policy) A [] s) (CubeRoom.table (wordsOf ω) (side (n + 3)) (repetitions (n + 3) q))) :
    let b := C * q ^ 3 * bits n B ^ 47
    ∃ es, Play ((1000 + q) * bits n B) (tapeOf ω) (tapeOf ω) init prog (.pair (.num B) (.num q)) A policy (n * b) (n * b) s es ∧
      Each ⌊(n : ℝ) ^ (1 / 3 : ℝ) * b⌋₊ ⌊(n : ℝ) ^ (1 / 3 : ℝ) * b⌋₊ es ∧ Correct (fun A _ => Final.lis A) A es := by
  intro b
  obtain ⟨c, hc⟩ : ∃ c, c = 10 ^ 9 := ⟨_, rfl⟩
  rw [← hc] at hC
  have small : CubeRoom.spaceC init ≤ c := hc ▸ CubeRoom.space_small init_val
  have play := fun q σ L tape => CubeRoom.cube_play_at init_val prog_val small q σ L tape
  clear hc small
  obtain ⟨b, hb'⟩ : ∃ b', b' = b := ⟨_, rfl⟩
  rw [← hb']
  have L1 := word_large (q := q) hn B
  obtain ⟨σ, ag, w, tape⟩ := setting_of hn ω hR
  have hL : σ.L = (1000 + q) * bits n B := ag.word
  -- preprocessing
  have mem := Fixed.head_history (advOf policy) A [] s
  have five := DynLIS.CubeOuter.O8.side_five (n + 3)
  have safe := start σ n B q (wordsOf ω) A _ hn hq w hN hA tape mem good
  have sc := start_cost hN hn hA (by omega : 1 ≤ q) (ω := CubeRoom.table (wordsOf ω) (side (n + 3)) (repetitions (n + 3) q))
    (DynLIS.CubeOuter.O8.supports_mono (Finset.singleton_subset_iff.2 mem) good)
  obtain ⟨v1, v2⟩ := startTop_val q (wordsOf ω) A B
  rw [hN] at v1 v2
  have sc' : (startTop q (wordsOf ω) A B).cost ≤ n * costX n B q + 2 * n + 8 := v2.trans (Nat.add_le_add_right (Nat.add_le_add_right sc _) _)
  have le : (startTop q (wordsOf ω) A B).cost ≤ σ.lim := sc'.trans ((cost_lim n B q).trans w.big)
  -- the assignments
  have ok : Jobs.StateOk (side (n + 3)) (side (n + 3) ^ 2) (repetitions (n + 3) q) n B (CubeRoom.table (wordsOf ω) (side (n + 3)) (repetitions (n + 3) q))
      (Fixed.history (advOf policy) A [] s) A [] (startTop q (wordsOf ω) A B).val.2.2 := by
    have tm : side (n + 3) ≤ side (n + 3) ^ 2 := Nat.le_self_pow (by norm_num) _
    have h := Jobs.states_ok five tm (a₀ := A) (B := B) (adv := advOf policy) ⟨fun v hv => hA v (by simpa [DynLIS.vals] using hv), fair.adv⟩ s (by rw [hN]; exact good) (Nat.zero_le s)
    rw [hN] at h
    rw [v1]
    exact h
  have stored : ∃ u, DataR σ (side (n + 3), repetitions (n + 3) q, (startTop q (wordsOf ω) A B).val.2.2) u := by
    have fB : σ.fits B := w.fits (by rw [Int.natAbs_natCast]; omega)
    have fA : ∀ y, some y ∈ A → σ.fits y := fun y hy => w.fits (by have := natAbs_le (hA y hy); omega)
    obtain ⟨u, h, -⟩ := CubeRoom.start_ev q w.whole w.slow w.room (CubeRoom.input_code (σ := σ) A fA) fB (hN ▸ w.prep) (hN ▸ tape) (by rw [hN]; exact safe) le
    rw [CubeRoom.start_params q (wordsOf ω) A B hN] at h
    exact ⟨u, h⟩
  obtain ⟨along, events⟩ := run_ok step hn hq w hN hA fair tape good s [] _ [] ok stored (fun _ h => h)
  -- the numbers
  have ρ1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have ρ0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := zero_le_one.trans ρ1
  have X1 : 1 ≤ costX n B q := costX_pos hq
  have wc := word_cost (n := n) (B := B) hq
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ = timeC * (q ^ 3 * bits n B ^ 47) := ⟨_, rfl⟩
  rw [← hb₀] at wc
  have hb : (78 * c + 7) * b₀ ≤ b := by
    have hb' : b = C * (q ^ 3 * bits n B ^ 47) := hb'.trans (Nat.mul_assoc C _ _)
    rw [hb₀, hb', ← Nat.mul_assoc _ timeC]
    exact Nat.mul_le_mul_right _ hC
  have b1 : 1 ≤ b₀ := le_trans (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) X1)) wc
  have more : b₀ ≤ b := (Nat.le_mul_of_pos_left _ (by omega)).trans hb
  have time : ∀ e, Cheap σ n B q e → (e.time : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (b₀ : ℕ) := by
    rintro e ⟨-, x, hx, ht⟩
    rw [ht]
    unfold CubeRoom.timeOf
    rw [hL]
    exact (step_any topK _ _ x (by omega) X1 ρ1 hx).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 wc) ρ0)
  have first : CubeRoom.startTime σ (startTop q (wordsOf ω) A B).cost ≤ n * b₀ := by
    unfold CubeRoom.startTime
    rw [hL]
    exact (start_any topK _ _ _ (by omega) X1 hn sc').trans (Nat.mul_le_mul_left _ wc)
  have space := CubeRoom.need_core c (t := ⌊(n : ℝ) ^ (1 / 3 : ℝ) * (b₀ : ℕ)⌋₊) b1 hn (Nat.floor_le (mul_nonneg ρ0 (Nat.cast_nonneg _))) first
  have space := space.trans (Nat.mul_le_mul_left _ hb)
  -- the run
  have fB : σ.fits B := w.fits (by rw [Int.natAbs_natCast]; omega)
  have fA : ∀ y, some y ∈ A → σ.fits y := fun y hy => w.fits (by have := natAbs_le (hA y hy); omega)
  obtain ⟨es, pl, tr⟩ := play q σ _ (tapeOf ω) ag w.whole w.slow w.room (init_fits (by omega)) (prog_fits (by omega)) A n B s _ _ (wordsOf ω) policy hN fA fB w.prep tape safe le along
    (fun es tr e he => Nat.le_floor (time e ((events es tr).1 e he))) space
  obtain ⟨cheap, right⟩ := events es tr
  refine ⟨es, play_more pl (first.trans (Nat.mul_le_mul_left _ more)), fun e he => ?_, right⟩
  have h : e.time ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ) * (b : ℕ)⌋₊ := Nat.le_floor ((time e (cheap e he)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 more) ρ0))
  exact h.trans_eq (ite_self _).symm

/-- **The second theorem with its constant**, from the conditions of the two programs. -/
theorem claim_at (start : StartOk) (step : StepOk) {C : ℕ} (hC : (78 * 10 ^ 9 + 7) * timeC ≤ C) : Claim init prog C := by
  intro a e n B A policy s hN hn hA hpol hs d w r b t
  refine (good_tapes a e A hN hn B (advOf policy) hs).trans (Nat.cast_le.2 ?_)
  refine Nat.card_le_card_of_injective (Subtype.map id fun ω good => ?_) (Subtype.map_injective _ Function.injective_id)
  exact one_run_at start step hC n B d r s A policy ω hn (Nat.le_add_left _ _) hN hA (fair_of hpol) (tape_room hn B d).1 good

theorem claim (start : StartOk) (step : StepOk) : Claim init prog heapC := claim_at start step heapC_big

/-! ### The programs -/

theorem init_small : init.pairs ≤ 10 ^ 9 := by rw [← CubeRoom.val_pairs, init_val]; exact CubeRoom.initU_pairs.trans (by norm_num)
theorem prog_small : prog.pairs ≤ 10 ^ 9 := by rw [← CubeRoom.val_pairs, prog_val]; exact CubeRoom.progV_pairs.trans (by norm_num)

end RangeLIS.Machine.CubeFinal
