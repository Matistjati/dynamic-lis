import RangeLIS.Machine.BelowRoomClaim
import RangeLIS.Machine.Problem

/-!
# From the counted run to the machine: costs, times, answers

`fit_of`: the costs of one operation are at most `lim`, by the counted theorem. `amortised_of`: the time bound of the counted theorem gives `Amortised`. `correct_of`: exact replies are right answers in the sense of `Statement.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.BelowRoom

open RangeLIS.BelowHalf (Phase File assignS buildS fileRun filePhases Policy Req Reply updSteps numUpd askSteps Exact)
open RangeLIS.BelowHalf.Frame (rangeLisS)
open RangeLIS.BelowHalf.Frame.Layers (GFrame hPush assignG askG)
open Final (Op Event Amortised Correct bits)

variable {σ : Setting} {K e a c Λ B : ℕ} {ω : List Bool} {A : List ℤ}

/-- An assignment makes at most `4 n` phases. -/
theorem phases_le {as : List (ℕ × ℤ)} (h : ∀ x ∈ as, x.1 < A.length) {x : ℕ} (hx : x < A.length) (v : ℤ) : (assignS (stateAt K e a c ω A as).1 x v).val.2.length ≤ 4 * A.length := by
  have inv := (BelowHalf.file_run A as h).1
  have l := BelowHalf.length_arrayRun A as
  have k := (BelowHalf.run_all [(x, v)] inv (fun y hy => by rw [List.mem_singleton.1 hy, l]; exact hx)).2.2.2.1
  rw [l] at k
  simp only [filePhases, List.append_nil, List.length_singleton, Nat.one_mul] at k
  exact k

theorem assign_cost (mem : Mem K e a c ω A Λ) {as : List (ℕ × ℤ)} (h : ∀ x ∈ as, x.1 < A.length) {x : ℕ} (hx : x < A.length) (v : ℤ) :
    (assignG K e a c (stateAt K e a c ω A as) x v).cost ≤ Λ + 4 * A.length * (Λ + 1) + 1 := by
  obtain ⟨h1, h2⟩ := during_at mem h hx v
  have h3 := phases_le (K := K) (e := e) (a := a) (c := c) (ω := ω) h hx v
  rw [(assignG_split K e a c _ x v).1, fold_cost _ _ (ledgerAt K e a c ω A as).2]
  have h4 := Finset.sum_le_card_nsmul (Finset.range (assignS (stateAt K e a c ω A as).1 x v).val.2.length) (costAt (assignS (stateAt K e a c ω A as).1 x v).val.2 (stateAt K e a c ω A as).2 (ledgerAt K e a c ω A as).2) Λ
    (fun k hk => (Nat.le_add_left _ _).trans (h2 k (Finset.mem_range.1 hk)))
  rw [Finset.card_range, smul_eq_mul] at h4
  have h5 := Nat.mul_le_mul_right (Λ + 1) h3
  rw [Nat.mul_add, Nat.mul_one] at h5
  exact (Nat.add_le_add h1 (Nat.add_le_add_left h4 _)).trans (by omega)

/-! ### Times -/

theorem upd_eq (L : List BelowHalf.Event) : ((L.map (toEv σ)).filter (·.op.isAssign)) = (L.filter fun e => !e.req.isAsk).map (toEv σ) := by
  rw [List.filter_map]
  refine congrArg _ (List.filter_congr fun x _ => ?_)
  cases h : x.req <;> simp [Function.comp, toEv, h, reqOp, Op.isAssign, Req.isAsk]

/-- The two constants of the programs: `opT σ n = L (opA + opB n)`. -/
noncomputable def opA : ℕ := C.RangeLIS.BelowHalf.Frame.Layers.assignG.k + C.RangeLIS.BelowHalf.Frame.Layers.askG.k + 200
noncomputable def opB : ℕ := C.RangeLIS.BelowHalf.Frame.Layers.assignG.req + C.RangeLIS.BelowHalf.Frame.Layers.askG.req

theorem time_eq (x : BelowHalf.Event) : (toEv σ x).time = σ.L * opA + σ.L * opB * x.steps := by
  change σ.L * (opA + opB * x.steps) = _
  rw [Nat.mul_add, Nat.mul_assoc]

theorem sum_opT : ∀ L : List BelowHalf.Event, ((L.map (toEv σ)).map Event.time).sum = L.length * (σ.L * opA) + σ.L * opB * (L.map BelowHalf.Event.steps).sum
  | [] => by simp
  | x :: L => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [sum_opT L, time_eq]
    ring

/-- **Time**, for a bound `U` of the counted theorem. -/
theorem amortised_of {L : List BelowHalf.Event} {U : ℝ} (h : Headline.Below U L) {t : ℕ} (ht : ((σ.L * opA : ℕ) : ℝ) + ((σ.L * opB : ℕ) : ℝ) * U ≤ t) : Amortised t (L.map (toEv σ)) := by
  refine ⟨fun x hx hq => ?_, fun k => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have ask : y.req.isAsk := by
      cases r : y.req with
      | assign p v => simp [toEv, r, reqOp, Op.isAssign] at hq
      | ask l r => rfl
    have h1 := h.2 y.steps (List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, ask⟩, rfl⟩)
    rw [time_eq]
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (σ.L * opB))
    exact_mod_cast (by push_cast at h3 ht ⊢; linarith : ((σ.L * opA + (σ.L * opB) * y.steps : ℕ) : ℝ) ≤ (t : ℝ))
  · dsimp only
    rw [← List.map_take, upd_eq, sum_opT, List.length_map]
    have h1 := h.1 k
    unfold updSteps numUpd at h1
    set N := ((L.take k).filter fun e => !e.req.isAsk).length
    set T := (((L.take k).filter fun e => !e.req.isAsk).map BelowHalf.Event.steps).sum
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (σ.L * opB))
    have h4 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) N)
    exact_mod_cast (by push_cast at h3 h4 ⊢; linarith : ((N * (σ.L * opA) + (σ.L * opB) * T : ℕ) : ℝ) ≤ ((N * t : ℕ) : ℝ))

/-! ### Answers -/

theorem valid_of {n : ℕ} {policy : List ℤ → Op} (fair : Fair n B policy) : (polOf policy).Valid n := fun seen q hq => by
  obtain ⟨ok, ne⟩ := fair (seen.map replyZ)
  unfold polOf at hq
  cases h : policy (seen.map replyZ) with
  | assign x ov =>
    cases ov with
    | none => exact absurd h (ne x)
    | some v =>
      rw [h] at hq ok
      cases hq
      exact ok.1
  | query l r =>
    rw [h] at hq ok
    cases hq
    exact ok

theorem correct_of {policy : List ℤ → Op} {s : ℕ} {L : List BelowHalf.Event} (h : Exact A (polOf policy) s L) : Correct Final.answer (A.map some) (L.map (toEv σ)) := by
  refine Final.correct_of_ideal (π := polOf policy) s A [] _ ?_
  have h' : L.map BelowHalf.Event.said = BelowHalf.ideal (polOf policy) s A [] := h
  rw [← h', List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨q, r, t⟩ := x
  cases q <;> cases r <;> rfl

end RangeLIS.Machine.BelowRoom
