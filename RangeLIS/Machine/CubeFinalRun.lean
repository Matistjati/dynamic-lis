import RangeLIS.Machine.CubeFinalLim

/-!
# The run on a good tape

`run_ok`: on a tape that supports the arrays of the run, the conditions of the machine hold for each assignment that is made (`CubeRoom.Along`; this uses `StepOk`), and for the events of the run (`CubeRoom.Trace`): each
takes at most `timeOf` of `n ^ (1 / 3) X` counted steps, and all answers are right. By induction on the number of assignments; what is kept is `Jobs.StateOk` (the state is right), and that the state is stored in the machine.

Nothing here about the probability of such a tape, about preprocessing, or about space.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeFinal

open DynLIS.CubeOuter (side cubePrice startPrice cubeSlow cubeSpace)
open DirectLIS (repetitions Adversary clear Fixed.Supports Fixed.history Fixed.head_history)
open DynLIS (applyOps vals)
open Final (Event Correct)

variable {σ : Setting} {n B q : ℕ}

/-! ### The problem -/

/-- `lis` of `Statement.lean` is that of the theorem with counted steps. -/
theorem lis_dyn (A : List (Option ℤ)) : Final.lis A = DynLIS.lis (vals A) := by
  have bdd : BddAbove {k | ∃ l : List ℤ, l.Sublist (A.filterMap id) ∧ l.SortedLT ∧ l.length = k} := ⟨(A.filterMap id).length, by rintro _ ⟨l, h, -, rfl⟩; exact h.length_le⟩
  obtain ⟨l, h1, h2, h3⟩ := DynLIS.exists_lis (vals A)
  refine le_antisymm (csSup_le ⟨_, l, h1, List.sortedLT_iff_pairwise.2 h2, rfl⟩ ?_) (le_csSup bdd ⟨l, h1, List.sortedLT_iff_pairwise.2 h2, h3⟩)
  rintro _ ⟨l, h1, h2, rfl⟩
  exact DynLIS.le_lis h1 (List.sortedLT_iff_pairwise.1 h2)

/-- An operation as the theorem with counted steps has it. -/
def pairOf : Final.Op → ℕ × ℤ
  | .assign x (some v) => (x, v)
  | _ => (0, 0)

/-- The policy, for answers that are lengths. -/
def advOf (policy : List ℤ → Final.Op) : Adversary := fun seen => pairOf (policy (seen.map (↑)))

/-- What `WholeLIS` asks of a policy. -/
def Fair (n B : ℕ) (policy : List ℤ → Final.Op) : Prop := ∀ seen, ∃ (x : ℕ) (v : ℤ), policy seen = .assign x (some v) ∧ x < n ∧ |v| ≤ B

theorem fair_of {policy : List ℤ → Final.Op} (h : ∀ seen, (policy seen).Ok n B ∧ (policy seen).isAssign ∧ ∀ x, policy seen ≠ .assign x none) : Fair n B policy := fun seen => by
  obtain ⟨h1, h2, h3⟩ := h seen
  match e : policy seen with
  | .assign x (some v) => rw [e] at h1; exact ⟨x, v, rfl, h1⟩
  | .assign x none => exact absurd e (h3 x)
  | .query l r => rw [e] at h2; cases h2

theorem Fair.adv {policy : List ℤ → Final.Op} (h : Fair n B policy) (seen : List ℕ) : |(advOf policy seen).2| ≤ B := by
  obtain ⟨x, v, e, _, hv⟩ := h (seen.map (↑))
  unfold advOf; rw [e]; exact hv

/-! ### Numbers fit -/

theorem Wide.prep (w : Wide σ n B q) : Prep σ n q := w.le (k := 17) (i := 1) (j := 1) (by rw [pow_one, pow_one, Nat.mul_comm (q + 1)]; gcongr; omega)

theorem Wide.fits (w : Wide σ n B q) {z : ℤ} (h : z.natAbs ≤ n + B) : σ.fits z :=
  σ.small z ((h.trans (w.le (k := 0) (i := 0) (j := 1) (by rw [pow_zero, pow_zero, pow_one]; omega))).trans σ.lim_le)

theorem natAbs_le {v : ℤ} {B : ℕ} (h : |v| ≤ B) : v.natAbs ≤ B := by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h

/-! ### The run -/

/-- What is known of an event: an assignment, of `c` counted steps. -/
def Cheap (σ : Setting) (n B q : ℕ) (e : Event) : Prop :=
  e.op.isAssign = true ∧ ∃ c : ℕ, (c : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (costX n B q : ℕ) ∧ e.time = CubeRoom.timeOf σ c

theorem root_le (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) ^ (1 / 3 : ℝ) ≤ n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
    _ = n := Real.rpow_one _

/-- The cost of an assignment can be counted. -/
theorem Wide.step (w : Wide σ n B q) (hn : 1 ≤ n) {c : ℕ} (h : (c : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (costX n B q : ℕ)) : c ≤ σ.lim := by
  have h1 : (c : ℝ) ≤ (n * costX n B q : ℕ) := by
    push_cast
    exact h.trans (mul_le_mul_of_nonneg_right (root_le n hn) (Nat.cast_nonneg _))
  have h2 : c ≤ n * costX n B q := by exact_mod_cast h1
  have h3 := (cost_lim n B q).trans w.big
  omega

open DynLIS.CubeOuter.Space (Base Fits ops_snoc) in
theorem run_ok (step : StepOk) (hn : 2 ≤ n) (hq : 8 ≤ q) (w : Wide σ n B q) {words : ℕ → ℕ} {a₀ : DynLIS.Arr} {As : Finset DynLIS.Arr} (hN : a₀.length = n) (hA : ∀ y, some y ∈ a₀ → |y| ≤ B)
    {policy : List ℤ → Final.Op} (fair : Fair n B policy) (tape : OnTape σ (repetitions (n + 3) q) words)
    (good : Fixed.Supports (side (n + 3)) 1 n As (CubeRoom.table words (side (n + 3)) (repetitions (n + 3) q))) :
    ∀ (m : ℕ) (ops : List (ℕ × ℤ)) (W : CubeState) (seen : List ℕ),
      Jobs.StateOk (side (n + 3)) (side (n + 3) ^ 2) (repetitions (n + 3) q) n B (CubeRoom.table words (side (n + 3)) (repetitions (n + 3) q)) As a₀ ops W →
      (∃ u, DataR σ (side (n + 3), repetitions (n + 3) q, W) u) → Fixed.history (advOf policy) (applyOps a₀ ops) seen m ⊆ As →
      CubeRoom.Along σ words (side (n + 3)) (repetitions (n + 3) q) policy m W (seen.map (↑)) ∧
      ∀ es, CubeRoom.Trace σ words (side (n + 3)) (repetitions (n + 3) q) policy m W (seen.map (↑)) es → (∀ e ∈ es, Cheap σ n B q e) ∧ Correct (fun A _ => Final.lis A) (applyOps a₀ ops) es
  | 0, _, _, _, _, _, _ => ⟨trivial, fun es h => by subst h; exact ⟨fun _ h => absurd h List.not_mem_nil, trivial⟩⟩
  | m + 1, ops, W, seen, hW, ⟨u, hu⟩, hH => by
    obtain ⟨x, v, e, hx, hv⟩ := fair (seen.map (↑))
    have eA : advOf policy seen = (x, v) := by unfold advOf; rw [e]; rfl
    have five := DynLIS.CubeOuter.O8.side_five (n + 3)
    have tm : side (n + 3) ≤ side (n + 3) ^ 2 := Nat.le_self_pow (by norm_num) _
    have S : Base (cubeSlow (side (n + 3)) (side (n + 3) ^ 2) (repetitions (n + 3) q)) ⟨26 * 2 ^ 299 + 344, 44⟩ startPrice (side (n + 3)) 1 n B _ As := Jobs.base_of five tm good
    have h₀ : Fits n B a₀ := ⟨hN, fun y hy => hA y (by simpa [DynLIS.vals] using hy)⟩
    rw [Fixed.history, eA] at hH
    have h1 : clear (applyOps a₀ ops) x ∈ As := hH (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have rest : Fixed.history (advOf policy) (DirectLIS.apply (applyOps a₀ ops) (x, v)) (DynLIS.lis (vals (DirectLIS.apply (applyOps a₀ ops) (x, v))) :: seen) m ⊆ As :=
      fun _ i => hH (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem i))
    have hA' : DynLIS.CubeOuter.Space.Along As a₀ (ops ++ [(x, v)]) := hW.along.snoc h1 (rest (Fixed.head_history _ _ _ _))
    have hO' : ∀ o ∈ ops ++ [(x, v)], |o.2| ≤ B := fun o i => by
      rcases List.mem_append.1 i with i | i
      · exact hW.vals o i
      · rw [List.mem_singleton.1 i]; exact hv
    obtain ⟨g1, g2, g3⟩ := hW.ok.step S h₀ hO' hA'
    have fx : σ.fits x := w.fits (by rw [Int.natAbs_natCast]; omega)
    have fv : σ.fits v := w.fits (by have := natAbs_le hv; omega)
    have safe := step σ n B q words a₀ As hn hq w hN hA tape good ops W (x, v) hW ⟨u, hu⟩ hx hv hA'
    obtain ⟨v1, v2⟩ := stepTop_val words (side (n + 3)) (repetitions (n + 3) q) W (x, v)
    have cheap := step_cost hn B (by omega : 1 ≤ q) (x := (stepTop words (side (n + 3), repetitions (n + 3) q, W) (x, v)).cost)
      (by rw [v2]; exact g3.trans (Nat.add_le_add_left (by split_ifs <;> omega) _))
    have le := w.step (by omega) cheap
    obtain ⟨u', d, -⟩ := CubeRoom.step_ev w.whole w.slow w.room hu fx fv w.prep tape safe le
    have a1 : (stepTop words (side (n + 3), repetitions (n + 3) q, W) (x, v)).val.2 = DynLIS.lis (vals (applyOps a₀ (ops ++ [(x, v)]))) := by rw [v1]; exact g2
    have a2 : Jobs.StateOk (side (n + 3)) (side (n + 3) ^ 2) (repetitions (n + 3) q) n B (CubeRoom.table words (side (n + 3)) (repetitions (n + 3) q)) As a₀ (ops ++ [(x, v)])
        (stepTop words (side (n + 3), repetitions (n + 3) q, W) (x, v)).val.1.2.2 := by rw [v1]; exact ⟨g1, hO', hA'⟩
    have a3 : ∃ u, DataR σ (side (n + 3), repetitions (n + 3) q, (stepTop words (side (n + 3), repetitions (n + 3) q, W) (x, v)).val.1.2.2) u := by
      refine ⟨u', ?_⟩
      rw [v1] at d ⊢
      exact d
    rw [← ops_snoc, ← a1] at rest
    obtain ⟨b1, b2⟩ := run_ok step hn hq w hN hA fair tape good m (ops ++ [(x, v)]) _ (_ :: seen) a2 a3 rest
    refine ⟨⟨x, v, e, fx, fv, safe, le, b1⟩, ?_⟩
    rintro es ⟨x', v', es', e', rfl, t⟩
    rw [e] at e'
    obtain ⟨rfl, rfl⟩ : x = x' ∧ v = v' := by
      injection e' with h1 h2
      injection h2 with h2
      exact ⟨h1, h2⟩
    obtain ⟨c1, c2⟩ := b2 es' t
    refine ⟨fun e'' he => ?_, ?_, ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨by change (policy _).isAssign = true; rw [e]; rfl, _, cheap, rfl⟩
      · exact c1 e'' he
    · change ((stepTop words (side (n + 3), repetitions (n + 3) q, W) (x, v)).val.2 : ℤ) = (Final.lis (Final.update (applyOps a₀ ops) (policy (seen.map (↑)))) : ℤ)
      rw [a1, e, lis_dyn, ops_snoc]
      rfl
    · change Correct _ (Final.update (applyOps a₀ ops) (policy (seen.map (↑)))) es'
      rw [e]
      rw [ops_snoc] at c2
      exact c2

end RangeLIS.Machine.CubeFinal
