import RangeLIS.Machine.CubeFinalGround
import RangeLIS.Machine.CubeFinal

/-!
# The conditions of the two programs hold

`start_ok : StartOk`, `step_ok : StepOk`: on a good tape the conditions of preprocessing and of each assignment hold. These are the two hypotheses of `wholeLIS_of`. The parts:
* the outer structure, for any chain below it: `spaceStart_upto`, `spaceStep_of`;
* the chain, for any blocks below it: `slowStart_safe`, `ChainStep.assign_safe`;
* the real blocks: `slowStep_of`, from the theorems about one block;
* the inequalities between the parameters and the word, from `Wide`: `CubeFinalGround.lean`.

Proved here: every chain that a state of the program holds was started for an array of the run and has got assignments of the run (`Space.Inv` says this). For such a chain the invariant of the sizes (`chain_fine`) and the right
state (`Jobs.slow_good`) are known, and this is what the conditions of the chain ask for (`chain_start`, `chain_step`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeFinal

open DynLIS.CubeOuter (side cubePrice startPrice cubeSlow slowOps Price blockAt)
open DynLIS.CubeOuter.O7 (Blocks Known)
open DynLIS.CubeOuter.Space (Along Fits ops_append)
open DynLIS.CubeOuter.Words (Clocked Okay ChainFine)
open DirectLIS (repetitions Tape Shared.Scale Fixed.Supports)
open DynLIS (applyOps)

/-- **The invariant of the sizes is kept** by all assignments. -/
theorem chain_fine {β : Type} {M R T N b d E : ℕ} {O : Blocks β M R} {F : ℕ → DirectLIS.Grid → ℕ → β → Prop} {ω : Tape (Shared.Scale M) R} (C : Clocked O T N b F) (hd : M ≤ 2 ^ d) (hM : 1 ≤ M) (hT : 4 ≤ T) (K : Price) (c : ℕ) :
    ∀ (ys : List (ℕ × ℤ)) (a : DynLIS.Arr) (g : DynLIS.CubeOuter.Slow.Chain β), Fits N b a → ChainFine F T M N b d E a g → (∀ o ∈ ys, |o.2| ≤ b) →
      ChainFine F T M N b d E (applyOps a ys) (DynLIS.CubeOuter.Space.after (slowOps O K T c) ω g ys)
  | [], _, _, _, h, _ => h
  | o :: ys, a, _, ha, h, hv => chain_fine C hd hM hT K c ys (DirectLIS.apply a o) _ (ha.apply (hv o List.mem_cons_self))
      (DynLIS.CubeOuter.Words.assign_fine C hd hM hT ⟨ha.len, ha.val⟩ h o (hv o List.mem_cons_self)) fun o' m => hv o' (List.mem_cons_of_mem _ m)

variable {σ : Setting} {n B q : ℕ} {As : Finset DynLIS.Arr} {a₀ : DynLIS.Arr} {ω : Tape (Shared.Scale (side (n + 3) ^ 2)) (repetitions (n + 3) q)}

/-- The chain may be started for every array of the run. -/
theorem chain_start (w : Wide σ n B q) (hq : 1 ≤ q) (tape : Fixed.Supports (side (n + 3)) 1 n As ω) {a : DynLIS.Arr} (ha : Known As n B a) :
    slowStart σ (side (n + 3)) (side (n + 3) ^ 2) (repetitions (n + 3) q) B ω a := by
  obtain ⟨h1, h2, h3⟩ := sizes n B
  obtain ⟨inv, S⟩ := Jobs.rig_of (B := B) h1 h2 tape
  have s2 : n + B + 3 ≤ (n + B + 3) ^ 2 := Nat.le_self_pow (by norm_num) _
  exact CubeSafe.slowStart_safe (w.ground hq) (w.chain ha.len).toChainRoom ⟨ha.len, ha.val⟩ (w.round hq) fun k _ t ht row hr => (Jobs.make_cheap S ha ht hr).trans (w.unit hq (by omega))

/-- **The chain may get the next assignment**, if it was started after `xs` and has got `ys`. -/
theorem chain_step (w : Wide σ n B q) (hq : 1 ≤ q) (tape : Fixed.Supports (side (n + 3)) 1 n As ω) (h₀ : Fits n B a₀) {xs ys : List (ℕ × ℤ)} {o : ℕ × ℤ} (hB : ∀ o' ∈ (xs ++ ys) ++ [o], |o'.2| ≤ B)
    (hA : Along As a₀ ((xs ++ ys) ++ [o])) :
    slowStep σ (side (n + 3)) (side (n + 3) ^ 2) (repetitions (n + 3) q) ω
      (DynLIS.CubeOuter.Space.after (cubeSlow (side (n + 3)) (side (n + 3) ^ 2) (repetitions (n + 3) q)) ω ((cubeSlow (side (n + 3)) (side (n + 3) ^ 2) (repetitions (n + 3) q)).start B ω (applyOps a₀ xs)).val ys) o := by
  obtain ⟨h1, h2, h3⟩ := sizes n B
  obtain ⟨inv, S⟩ := Jobs.rig_of (B := B) h1 h2 tape
  have hB' : ∀ o' ∈ xs ++ ys, |o'.2| ≤ B := fun o' m => hB o' (List.mem_append_left _ m)
  have fit := h₀.ops hB'
  have good := Jobs.slow_good S h₀ hB' (Along.take hA)
  obtain ⟨m0, m1, m2⟩ := Along.drop hA
  have ground := w.ground hq
  have clocked := CubeSafe.held_clocked (R := repetitions (n + 3) q) ground.one ground.le (CubeSafe.Ground.wide (N := n) (M := side (n + 3) ^ 2) (b := B))
  have fit₁ : Fits n B (applyOps a₀ xs) := h₀.ops fun o' m => hB' o' (List.mem_append_left _ m)
  have first := DynLIS.CubeOuter.Words.start_fine (ω := ω) clocked (by omega) ⟨fit₁.len, fit₁.val⟩ cubePrice 1
  have fine := chain_fine (ω := ω) clocked S.room (by omega) (by omega) cubePrice 1 ys _ _ fit₁ first fun o' m => hB' o' (List.mem_append_right _ m)
  rw [← ops_append, (DynLIS.CubeOuter.Slow.budgetS_ok _ _ _ _).1] at fine
  exact CubeSafe.slowStep_of ground fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C hD => (w.chain fit.len).assign_safe C S (w.cheap hq) hD ⟨m0, fit.len, fit.val⟩ fine good m1 m2 (hB o (by simp))

/-- **The conditions of preprocessing hold.** -/
theorem start_ok : StartOk := by
  intro σ n B q words a₀ As _ hq w hN hA T R ω _ mem tape
  obtain ⟨h1, h2, h3⟩ : 5 ≤ T ∧ T ≤ T ^ 2 ∧ T ^ 2 ≤ 25 * (n + B + 3) := sizes n B
  have h₀ : Fits n B a₀ := ⟨hN, fun v hv => hA v (by simpa [DynLIS.vals] using hv)⟩
  have big := w.le (m := 2 ^ 8 * (n + B + 3)) (k := 8) (i := 0) (j := 1) (by rw [pow_zero, pow_one, one_mul])
  refine spaceStart_upto (X := σ.lim) σ.lim_le (by decide) (by rw [hN]; omega) (by rw [hN]; exact w.first (by omega)) (fun _ _ _ => trivial) (chain_start w (by omega) tape ⟨mem, h₀.len, h₀.val⟩)
    ((Jobs.renew_first (Jobs.base_of h1 h2 tape) h₀ mem).trans (w.job (by omega)))

/-- **The conditions of an assignment hold.** -/
theorem step_ok : StepOk := by
  intro σ n B q words a₀ As _ hq w hN hA T R ω _ tape ops W op h _ _ hv hA'
  obtain ⟨h1, h2, h3⟩ : 5 ≤ T ∧ T ≤ T ^ 2 ∧ T ^ 2 ≤ 25 * (n + B + 3) := sizes n B
  have h₀ : Fits n B a₀ := ⟨hN, fun v hv => hA v (by simpa [DynLIS.vals] using hv)⟩
  have big := w.le (m := 2 ^ 8 * (n + B + 3)) (k := 8) (i := 0) (j := 1) (by rw [pow_zero, pow_one, one_mul])
  have hB' : ∀ o ∈ ops ++ [op], |o.2| ≤ B := fun o m => by
    rcases List.mem_append.1 m with m | m
    · exact h.vals o m
    · rw [List.mem_singleton.1 m]; exact hv
  obtain ⟨past, old, new, rfl, inv⟩ := h.ok
  refine spaceStep_of (X := σ.lim) (Jobs.base_of h1 h2 tape) inv h₀ hB' hA' σ.lim_le (by omega) (w.share (by omega)) (w.job (by omega)) (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun xs ys e => ?_) fun xs ys o zs e => ?_
  · rw [← e] at hB' hA'
    have fit : Fits n B (applyOps a₀ xs) := h₀.ops fun o m => hB' o (List.mem_append_left _ m)
    exact chain_start w (by omega) tape ⟨(Along.drop hA').head, fit.len, fit.val⟩
  · have e' : ((xs ++ ys) ++ [o]) ++ zs = past ++ old ++ new ++ [op] := by rw [← e]; simp
    rw [← e'] at hB' hA'
    exact chain_step w (by omega) tape h₀ (fun o' m => hB' o' (List.mem_append_left _ m)) (Along.take hA')

end RangeLIS.Machine.CubeFinal
