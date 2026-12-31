import RangeLIS.Machine.CubeFinalReal
import RangeLIS.Machine.CubeFinalRun
import RangeLIS.Machine.CubeFinalProg

/-!
# The second theorem from the conditions of its programs

`wholeLIS_of : StartOk → StepOk → WholeLIS` (all three in `CubeFinalStmt.lean`).

`one_run`: on **each** tape that supports the arrays of the run, the two programs run on the machine of `Statement.lean` within the times and the space, and all answers are right. `good_tapes` (`CubeFinalTape.lean`) says how
many tapes these are.

**What is not proved here: `StartOk` and `StepOk`**, that is, the numbers that the programs make on such a tape fit into words, and each job that they order costs at most `lim` steps. They are proved in
`CubeFinalJoin.lean`, and `WholeLIS` without hypotheses is in `CubeFinalWhole.lean`. Everything else is proved here: the machine setting, the counted steps and the times, the probability, the space at every moment, the rounding, and that the answers are right.
Nothing is said about the size of `C` (it contains the sizes of the two programs and the constants of the certificates).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeFinal

open DynLIS.CubeOuter (side cubeSpace)
open DirectLIS (repetitions Fixed.Supports Fixed.history Fixed.head_history)
open Final (bits Play Each Correct Event)

variable {n B q : ℕ}

-- the programs are large terms, and nothing here looks into them
attribute [local irreducible] init prog

/-! ### The times -/

/-- Preprocessing may be given more time than it needs. -/
theorem runs_more {M : Final.Machine} {S t t' : ℕ} {h h' : Final.Heap} {p x v : Final.Word} (r : Final.Runs M S t h p x h' v) (ht : t ≤ t') : Final.Runs M S t' h p x h' v := by
  obtain ⟨⟨c, z, e⟩, w⟩ := r
  have stay : ∀ j, Final.steps M (t + j) ⟨h, true, p, x, .num 0⟩ = some ⟨h', false, c, v, .num z⟩ := fun j => by rw [Sim.steps_add, e]; exact Sim.steps_stay j
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
  refine ⟨⟨c, z, stay j⟩, fun i hi s hs => ?_⟩
  by_cases le : i ≤ t
  · exact w i le s hs
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le le)
    rw [stay m] at hs
    cases hs
    exact w t le_rfl _ e

theorem play_more {L : ℕ} {tape₀ tape : List ℕ} {I P i : Final.Tree} {A : List (Option ℤ)} {policy : List ℤ → Final.Op} {t₀ t₁ S s : ℕ} {es : List Event} (h : Play L tape₀ tape I P i A policy t₀ S s es)
    (le : t₀ ≤ t₁) : Play L tape₀ tape I P i A policy t₁ S s es := by
  obtain ⟨f1, f2, f3, h', d, r, r'⟩ := h
  exact ⟨f1, f2, f3, h', d, runs_more r le, r'⟩

/-- The word size goes into the factor. -/
theorem word_any (k x β : ℕ) (hq : 8 ≤ q) : k * ((1000 + q) * β * (x * q ^ 2 * β ^ 46)) ≤ k * (126 * x) * (q ^ 3 * β ^ 47) := by
  calc _ ≤ k * (126 * q * β * (x * q ^ 2 * β ^ 46)) := by gcongr; omega
    _ = _ := by ring

/-- All constants but the space. -/
def timeC : ℕ := (8 * topK + 105) * (126 * 2 ^ 671)

theorem word_cost (hq : 8 ≤ q) : (8 * topK + 105) * ((1000 + q) * bits n B * costX n B q) ≤ timeC * (q ^ 3 * bits n B ^ 47) := word_any _ (2 ^ 671) _ hq

/-- An assignment. -/
theorem step_any (k L X c : ℕ) {r : ℝ} (hL : 1 ≤ L) (hX : 1 ≤ X) (hr : 1 ≤ r) (h : (c : ℝ) ≤ r * X) : ((L * (k + k * c) + 3 : ℕ) : ℝ) ≤ r * ((8 * k + 105) * (L * X) : ℕ) := by
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have X1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have rX : 1 ≤ r * X := one_le_mul_of_one_le_of_one_le hr X1
  have all : 1 ≤ L * (r * X) := one_le_mul_of_one_le_of_one_le L1 rX
  push_cast
  calc (L : ℝ) * (k + k * c) + 3 ≤ L * (k * (r * X) + k * (r * X)) + 3 * (L * (r * X)) := by
        gcongr
        · exact le_mul_of_one_le_right k0 rX
        · linarith
    _ = (2 * k + 3) * (L * (r * X)) := by ring
    _ ≤ (8 * k + 105) * (L * (r * X)) := by gcongr <;> norm_num
    _ = _ := by ring

/-- Preprocessing. -/
theorem start_any (k L X c : ℕ) (hL : 1 ≤ L) (hX : 1 ≤ X) (hn : 2 ≤ n) (h : c ≤ n * X + 2 * n + 8) : L * (k + k * c) + 102 ≤ n * ((8 * k + 105) * (L * X)) := by
  have h1 : n ≤ n * X := Nat.le_mul_of_pos_right _ hX
  have h2 : 1 + c ≤ 8 * (n * X) := by omega
  have h3 : 1 ≤ L * (n * X) := Nat.mul_pos hL (Nat.mul_pos (by omega) hX)
  calc L * (k + k * c) + 102 = k * (L * (1 + c)) + 102 := by ring
    _ ≤ k * (L * (8 * (n * X))) + 105 * (L * (n * X)) := by gcongr; omega
    _ = _ := by ring

theorem costX_pos (hq : 8 ≤ q) : 1 ≤ costX n B q := Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by omega))) (Nat.pow_pos (CubeRoom.one_le_bits n B))

/-! ### One tape -/

/-- **On each good tape** the programs do what the theorem says. -/
theorem one_run (start : StartOk) (step : StepOk) : ∃ C : ℕ, ∀ (n B q r s : ℕ) (A : List (Option ℤ)) (policy : List ℤ → Final.Op) (ω : Fin r → Fin (2 ^ ((1000 + q) * bits n B))),
    2 ≤ n → 8 ≤ q → A.length = n → (∀ y, some y ∈ A → |y| ≤ B) → Fair n B policy → repetitions (n + 3) q ≤ r →
    Fixed.Supports (side (n + 3)) 1 n (Fixed.history (advOf policy) A [] s) (CubeRoom.table (wordsOf ω) (side (n + 3)) (repetitions (n + 3) q)) →
    let b := C * q ^ 3 * bits n B ^ 47
    ∃ es, Play ((1000 + q) * bits n B) (tapeOf ω) (tapeOf ω) init prog (.pair (.num B) (.num q)) A policy (n * b) (n * b) s es ∧
      Each ⌊(n : ℝ) ^ (1 / 3 : ℝ) * b⌋₊ ⌊(n : ℝ) ^ (1 / 3 : ℝ) * b⌋₊ es ∧ Correct (fun A _ => Final.lis A) A es := by
  obtain ⟨c, play⟩ := CubeRoom.cube_play init prog init_val prog_val
  refine ⟨(78 * c + 7) * timeC, ?_⟩
  intro n B q r s A policy ω hn hq hN hA fair hR good b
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
  have hb : b = (78 * c + 7) * b₀ := by rw [hb₀, hb', ← Nat.mul_assoc, ← Nat.mul_assoc]
  have b1 : 1 ≤ b₀ := le_trans (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) X1)) wc
  have more : b₀ ≤ b := hb ▸ Nat.le_mul_of_pos_left _ (by omega)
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
  rw [← hb] at space
  -- the run
  have fB : σ.fits B := w.fits (by rw [Int.natAbs_natCast]; omega)
  have fA : ∀ y, some y ∈ A → σ.fits y := fun y hy => w.fits (by have := natAbs_le (hA y hy); omega)
  obtain ⟨es, pl, tr⟩ := play q σ _ (tapeOf ω) ag w.whole w.slow w.room (init_fits (by omega)) (prog_fits (by omega)) A n B s _ _ (wordsOf ω) policy hN fA fB w.prep tape safe le along
    (fun es tr e he => Nat.le_floor (time e ((events es tr).1 e he))) space
  obtain ⟨cheap, right⟩ := events es tr
  refine ⟨es, play_more pl (first.trans (Nat.mul_le_mul_left _ more)), fun e he => ?_, right⟩
  have h : e.time ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ) * (b : ℕ)⌋₊ := Nat.le_floor ((time e (cheap e he)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 more) ρ0))
  exact h.trans_eq (ite_self _).symm

/-! ### All tapes -/

/-- **The second theorem, from the conditions of the two programs.** -/
theorem wholeLIS_of (start : StartOk) (step : StepOk) : WholeLIS := by
  obtain ⟨C, run⟩ := one_run start step
  refine ⟨init, prog, C, ?_⟩
  intro a e n B A policy s hN hn hA hpol hs d w r b t
  refine (good_tapes a e A hN hn B (advOf policy) hs).trans (Nat.cast_le.2 ?_)
  refine Nat.card_le_card_of_injective (Subtype.map id fun ω good => ?_) (Subtype.map_injective _ Function.injective_id)
  exact run n B d r s A policy ω hn (Nat.le_add_left _ _) hN hA (fair_of hpol) (tape_room hn B d).1 good

end RangeLIS.Machine.CubeFinal
