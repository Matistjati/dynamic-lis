import RangeLIS.Machine.CubeSafeChain
import RangeLIS.Machine.CubeJobs

/-!
# The conditions of the outer layers, 8: an assignment of `Space`

**`spaceStep_of`**: the condition of `Space.stepS`, for any chain `O` below it, on a state that is right (`Space.Inv`, so on a good tape). `start` and `step` are what is needed from `O`: it may be started for every array of the
run, and may get the next assignment after every part of the run. Both the structure that answers and the one that catches up are of this form, literally; that is what `Inv` says.

The costs: the budget of an assignment and the job that is ordered at the end of a period are at most `lim`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps DynLIS.CubeOuter WaveLIS DirectLIS
open DynLIS.CubeOuter.Space (Base Fits Along Inv renewS nextS stepS jobE renewS_cost length_ops ops_append Next)
open DynLIS (applyOps)
open C.DynLIS.CubeOuter C.RangeLIS

variable {σ : Setting} {X : ℕ} {γ : Type} {M R : ℕ} {O : ChainOps γ M R} {ω : Tape (Shared.Scale M) R} {F₀ F₂ Fω : Shared.Scale M → Fin R → Prop} {F₁ : ℕ → Tape (Shared.Scale M) R → DynLIS.Arr → Prop}
  {F₃ : Tape (Shared.Scale M) R → γ → Op → Prop}

/-- The job: it writes the logged assignments and starts the chain for the array that comes out. -/
theorem renew_safe (up : σ.Upto X) {a : DynLIS.Arr} (ha : a.length ≤ X) (hF : ∀ x y, F₀ x y → Fω x y) {B : ℕ} {log : List Op} (start : F₁ B ω (applyOps a log.reverse)) :
    Space.renewS.Safe σ γ M R O ω B a log F₀ F₁ F₂ F₃ Fω := by
  have e := (Space.writesS_spec a log).1
  refine ⟨?_, hF, ?_⟩
  · rintro _ rfl _ rfl
    rw [val_toArrayL, e]
    exact cells_upto up (by rw [List.size_toArray, length_ops]; omega)
  · rintro _ rfl _ rfl _ rfl
    rw [val_toArrayL, e, RangeLIS.Renew.cells_all]
    exact start

variable {P G Q : Price} {T c N B : ℕ} {A : Finset DynLIS.Arr} {a₀ : DynLIS.Arr} {past old new : List Op} {W : Space.State γ} {op : Op}

/-- **One assignment.** -/
theorem spaceStep_of (S : Base O P G T c N B ω A) (h : Inv O G Q c N B ω a₀ past old new W) (h₀ : Fits N B a₀) (hB : ∀ o ∈ past ++ old ++ new ++ [op], |o.2| ≤ B)
    (hA : Along A a₀ (past ++ old ++ new ++ [op])) (up : σ.Upto X) (size : N + 4 * M + 2 ≤ X) (share : Space.share Q N M B R c ≤ σ.lim) (job : jobE G N M B R c ≤ σ.lim)
    (hF₀ : ∀ x y, F₀ x y → Fω x y) (hF₂ : ∀ x y, F₂ x y → Fω x y) (start : ∀ xs ys, xs ++ ys = past ++ old ++ new ++ [op] → F₁ B ω (applyOps a₀ xs))
    (step : ∀ xs ys o zs, xs ++ (ys ++ o :: zs) = past ++ old ++ new ++ [op] → F₃ ω (Space.after O ω (O.start B ω (applyOps a₀ xs)).val ys) o) :
    Space.stepS.Safe σ γ M R O ω W op F₀ F₁ F₂ F₃ Fω := by
  have hM : 1 ≤ M := by have := S.ht; have := S.tm; omega
  have short := h.short
  have age := h.age
  have ring' : ∀ u < new.length + 1, (W.ring.setIfInBounds W.age op).getD u (0, 0) = (new ++ [op]).getD u (0, 0) := fun u hu => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, h.age, List.getD_eq_getElem?_getD]
    by_cases e : new.length = u
    · subst e; simp [h.size, short]
    · have := h.ring u (by omega)
      rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD] at this
      rw [ite_eq_right e, this, List.getElem?_append_left (by omega)]
  -- the assignment number `u` of this period, given to a structure that has got those before it
  have replay : ∀ u < new.length + 1, F₃ ω (Space.after O ω (O.start B ω (applyOps a₀ (past ++ old))).val ((new ++ [op]).take u)) ((new ++ [op]).getD u (0, 0)) := fun u hu => by
    have hu' : u < (new ++ [op]).length := by simpa using hu
    refine step (past ++ old) ((new ++ [op]).take u) _ ((new ++ [op]).drop (u + 1)) ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu', Option.getD_some, ← List.drop_eq_getElem_cons hu', List.take_append_drop]
    simp
  have job_ok : ∀ {g : γ} {b : DynLIS.Arr} {ring : Array Op}, W.age + 1 = 2 * M → (nextS O ω W.B W.budget W.age ring W.next).val = .running g b → b = applyOps a₀ (past ++ old) ∧ (renewS O ω W.B b (op :: W.log)).cost ≤ σ.lim := by
    intro g b ring last hn
    refine ⟨?_, (Jobs.renew_cheap S h h₀ hB hA last hn).trans job⟩
    rw [h.late (by omega)] at hn
    simp only [nextS, val_bind, val_pure, Space.Next.running.injEq] at hn
    exact hn.2.symm
  have len : ∀ xs, (applyOps a₀ xs).length = N := fun xs => by rw [length_ops, h₀.len]
  refine ⟨hF₂, ?_, ?_, up.nat (by omega), up.nat (by omega), ?_, ?_, fun _ => up.nat (by omega)⟩
  · rw [h.serve]; exact step past (old ++ new) op [] (by simp)
  · rintro _ rfl
    rw [val_writeA]
    by_cases hl : new.length < M
    · -- the job is running
      obtain ⟨J, e, -⟩ := h.early hl
      have no : ∀ {x : γ} {y : DynLIS.Arr}, W.next ≠ .running x y := by rw [e]; intro _ _ q; cases q
      refine ⟨fun _ _ _ _ => ?_, fun _ _ _ _ => up.nat (by omega), ?_, fun _ _ q => absurd q no, fun _ _ q => absurd q no, fun _ _ q => absurd q no, fun _ _ q => absurd q no, fun _ _ q => absurd q no,
        fun _ _ q => absurd q no, fun _ _ q => absurd q no⟩
      · rw [h.budget]; exact share
      · intro x0 x1 x2 q _ _ _ _
        rw [e] at q
        cases q
        rw [h.bound]
        refine renew_safe up (by rw [len]; omega) hF₀ ?_
        rw [List.reverse_reverse, ← ops_append]
        exact start (past ++ old) (new ++ [op]) (by simp)
    · -- the next structure catches up
      have e := h.late (not_lt.1 hl)
      have no : ∀ {x : RangeLIS.Corridor.Later (γ × DynLIS.Arr)} {y : DynLIS.Arr} {z : List Op}, W.next ≠ .making x y z := by rw [e]; intro _ _ _ q; cases q
      have r1 := replay (2 * (new.length - M)) (by omega)
      have r2 := replay (2 * (new.length - M) + 1) (by omega)
      have tk : (new ++ [op]).take (2 * (new.length - M)) = new.take (2 * (new.length - M)) := List.take_append_of_le_length (by omega)
      have next : (new ++ [op]).take (2 * (new.length - M) + 1) = (new ++ [op]).take (2 * (new.length - M)) ++ [(new ++ [op]).getD (2 * (new.length - M)) (0, 0)] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_append, List.length_singleton]; omega)]; simp
      refine ⟨fun _ _ _ q => absurd q no, fun _ _ _ q => absurd q no, fun _ _ _ q => absurd q no, fun _ _ _ => hF₂, fun _ _ _ => up.nat (by omega), ?_, fun _ _ _ => hF₂, fun _ _ _ => up.nat (by omega), fun _ _ _ => up.nat (by omega), ?_⟩
      · intro x0 x1 q
        rw [e] at q
        cases q
        rw [ring' _ (by omega), age, ← tk]
        exact r1
      · rintro x0 x1 q _ rfl
        rw [e] at q
        cases q
        rw [ring' _ (by omega), ring' _ (by omega), age, ← tk]
        rw [next, Space.after_snoc] at r2
        exact r2
  · intros; exact up.nat (by omega)
  · rintro _ rfl _ rfl last g b hn
    obtain ⟨rfl, k2⟩ := job_ok last hn
    refine ⟨?_, k2⟩
    rw [h.bound]
    refine renew_safe up (by rw [len]; omega) hF₀ ?_
    rw [h.log, List.reverse_cons, List.reverse_reverse, ← ops_append]
    exact start _ [] (by simp)

end RangeLIS.Machine
