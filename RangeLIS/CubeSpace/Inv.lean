module

public import RangeLIS.CubeSpace.Ops

/-!
# Building again in the background: the state after any assignments, and one assignment

`Inv a₀ past old new W`: the assignments so far are `past`, then `old`, then `new`, from the array `a₀` on. `new` are those of the present period,
fewer than `2M`, and `old` those of the period before.
* What answers is `O`, started from the array after `past`, after the assignments `old` and `new`.
* The next `O` is ordered for the array after `past` and `old`. If `new` has fewer than `M` assignments, its job is on the way and has got a share
  from each of them. After that it is finished, by the job or at once, and has replayed two assignments of `new` for each one after the first `M`.

So everything that is stored, except two numbers and what preprocessing made, was made after `past`, that is, less than `4M` assignments ago. The
final theorem says this (`Recent` in `Memory.lean`).

`Inv.step`: one assignment keeps this, answers right, and takes at most `rateE = 3 stepE + share + 3` steps, and number `M` of a period also `lateE`.
Nothing is assumed about the price `Q` of the budget.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Space

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open RangeLIS.Corridor (Later)

variable {γ : Type} {M R : ℕ} {O : ChainOps γ M R} {ω : Tape (Shared.Scale M) R} {A : Finset Arr} {P F Q : Price} {T c N B : ℕ}

/-! ### The job -/

theorem writesS_spec (a : Arr) : ∀ log : List Op,
    (writesS log a.toArray).val = (applyOps a log.reverse).toArray ∧ (writesS log a.toArray).cost = 2 * log.length + 1
  | [] => ⟨rfl, rfl⟩
  | (x, v) :: log => by
    obtain ⟨h1, h2⟩ := writesS_spec a log
    simp only [writesS, val_bind, cost_bind, cost_tick, val_writeA, cost_writeA, h1, h2, List.reverse_cons, ops_snoc, List.length_cons]
    exact ⟨by simp [DirectLIS.apply, assign], by omega⟩

theorem renewS_val (B : ℕ) (a : Arr) (log : List Op) :
    (renewS O ω B a log).val = ((O.start B ω (applyOps a log.reverse)).val, applyOps a log.reverse) := by
  simp only [renewS, val_bind, val_toArrayL, (writesS_spec a log).1, Renew.cells_all, val_pure]

theorem renewS_cost (B : ℕ) (a : Arr) (log : List Op) :
    (renewS O ω B a log).cost = (O.start B ω (applyOps a log.reverse)).cost + 2 * a.length + 2 * log.length + 4 := by
  have all := Renew.cells_all (applyOps a log.reverse)
  rw [List.size_toArray, length_ops] at all
  simp only [renewS, cost_bind, cost_tick, cost_toArrayL, val_toArrayL, (writesS_spec a log).1, (writesS_spec a log).2, cost_pure,
    List.size_toArray, length_ops, all]
  have h := (Renew.cells_spec (applyOps a log.reverse).toArray a.length 0).2
  omega

/-- The bound for the steps of a job, from the price `F` of `O.start`. -/
def jobE (F : Price) (N M B R c : ℕ) : ℕ := startE F N M B R c + 2 * N + 4 * M + 4

/-- What `budgetS` computes. -/
def share (Q : Price) (N M B R c : ℕ) : ℕ := (Q.unit (N + M + B + 3) 0 * ((R + 1) * (c + 1)) + 4) * (N / M + 2)

/-- With the price of `O.start`, `M` shares pay for a job. -/
theorem jobE_le (hM : 1 ≤ M) (F : Price) (N B R c : ℕ) : jobE F N M B R c ≤ M * share F N M B R c := by
  have h1 : N + M + 1 ≤ M * (N / M + 2) := by
    have := Nat.lt_div_mul_add (a := N) hM
    rw [Nat.mul_add, Nat.mul_comm M (N / M)]; omega
  unfold jobE startE share
  generalize F.unit (N + M + B + 3) 0 = u
  calc u * (R + 1) * (c + 1) * (N + M) + 2 * N + 4 * M + 4 ≤ (u * ((R + 1) * (c + 1)) + 4) * (N + M + 1) := by
        have e : (u * ((R + 1) * (c + 1)) + 4) * (N + M + 1) =
          u * (R + 1) * (c + 1) * (N + M) + u * ((R + 1) * (c + 1)) + 4 * N + 4 * M + 4 := by ring
        rw [e]; omega
    _ ≤ (u * ((R + 1) * (c + 1)) + 4) * (M * (N / M + 2)) := Nat.mul_le_mul_left _ h1
    _ = _ := by ring

/-- The bound for what is done at once in the middle of a period: nothing, if `M` shares pay for a job. -/
def lateE (F Q : Price) (N M B R c : ℕ) : ℕ := if jobE F N M B R c ≤ M * share Q N M B R c then 0 else jobE F N M B R c

theorem lateE_le (F Q : Price) (N M B R c : ℕ) : lateE F Q N M B R c ≤ jobE F N M B R c := by
  unfold lateE; split_ifs <;> omega

/-- The bound for an assignment, without what is late. -/
def rateE (P Q : Price) (T N M B R c : ℕ) : ℕ := 3 * stepE P T N M B R c + share Q N M B R c + 3

theorem take_eq {α : Type} {d : Later α} {a b : α} {r : ℕ} (h : d.Within a r) (e : d.take? = some b) : b = a := by
  unfold Later.take? at e
  split_ifs at e
  exact (Option.some.inj e).symm.trans h.1

theorem take_none {α : Type} {d : Later α} {a : α} {r : ℕ} (h : d.Within a r) (e : d.take? = none) : r ≠ 0 := fun h0 => by
  rw [h.take h0] at e; cases e

/-! ### The state -/

structure Inv (O : ChainOps γ M R) (F Q : Price) (c N B : ℕ) (ω : Tape (Shared.Scale M) R) (a₀ : Arr) (past old new : List Op) (W : State γ) :
    Prop where
  bound : W.B = B
  budget : W.budget = share Q N M B R c
  serve : W.serve = after O ω (O.start B ω (applyOps a₀ past)).val (old ++ new)
  log : W.log = new.reverse
  size : W.ring.size = 2 * M
  ring : ∀ u < new.length, W.ring.getD u (0, 0) = new.getD u (0, 0)
  age : W.age = new.length
  short : new.length < 2 * M
  shortOld : old.length ≤ 2 * M
  early : new.length < M → ∃ job, W.next = .making job (applyOps a₀ past) old.reverse ∧
    job.Within ((O.start B ω (applyOps a₀ (past ++ old))).val, applyOps a₀ (past ++ old)) (jobE F N M B R c - new.length * share Q N M B R c)
  late : M ≤ new.length → W.next = .running (after O ω (O.start B ω (applyOps a₀ (past ++ old))).val (new.take (2 * (new.length - M))))
    (applyOps a₀ (past ++ old))

/-- `W` is a right state after the assignments `ops`. -/
def Ok (O : ChainOps γ M R) (F Q : Price) (c N B : ℕ) (ω : Tape (Shared.Scale M) R) (a₀ : Arr) (ops : List Op) (W : State γ) : Prop :=
  ∃ past old new, past ++ old ++ new = ops ∧ Inv O F Q c N B ω a₀ past old new W

/-! ### One assignment -/

variable {a₀ b : Arr} {past old new : List Op} {W : State γ} {op : Op}

/-- The replay of entry number `u` of the log `l` of an `O` that was ordered for the array `b`. -/
theorem replay_ok (S : Base O P F T c N B ω A) (hb : Fits N B b) {l : List Op} (hB : ∀ o ∈ l, |o.2| ≤ B) (hA : Along A b l) {u : ℕ}
    (hu : u < l.length) :
    let r := O.step ω (after O ω (O.start B ω b).val (l.take u)) (l.getD u (0, 0))
    r.val.1 = after O ω (O.start B ω b).val (l.take (u + 1)) ∧ r.cost ≤ stepE P T N M B R c := by
  have e : l.take (u + 1) = l.take u ++ [l.getD u (0, 0)] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]; simp
  refine ⟨by rw [e, after_snoc], (S.step_ok hb (fun o m => hB o ?_) ?_).2⟩
  · rw [← e] at m; exact List.mem_of_mem_take m
  · rw [← e]
    exact Along.take (ys := l.drop (u + 1)) (by rw [List.take_append_drop]; exact hA)

/-- The next `O`: `new` are the assignments since its order, `op` the present one, `ring` the array with all of them. -/
theorem next_ok (S : Base O P F T c N B ω A) (h : Inv O F Q c N B ω a₀ past old new W) (hb : Fits N B (applyOps a₀ (past ++ old)))
    (hB : ∀ o ∈ new ++ [op], |o.2| ≤ B) (hA : Along A (applyOps a₀ (past ++ old)) (new ++ [op])) {ring : Array Op}
    (hr : ∀ u < new.length + 1, ring.getD u (0, 0) = (new ++ [op]).getD u (0, 0)) :
    let r := nextS O ω W.B W.budget W.age ring W.next
    let start := (O.start B ω (applyOps a₀ (past ++ old))).val
    (new.length + 1 < M → ∃ job, r.val = .making job (applyOps a₀ past) old.reverse ∧
      job.Within (start, applyOps a₀ (past ++ old)) (jobE F N M B R c - (new.length + 1) * share Q N M B R c)) ∧
    (M ≤ new.length + 1 → r.val = .running (after O ω start ((new ++ [op]).take (2 * (new.length + 1 - M)))) (applyOps a₀ (past ++ old))) ∧
    r.cost ≤ 2 * stepE P T N M B R c + share Q N M B R c + 1 + (if new.length + 1 = M then lateE F Q N M B R c else 0) := by
  intro r start
  have hM : 1 ≤ M := by have := S.ht; have := S.tm; omega
  by_cases hl : new.length < M
  · obtain ⟨job, e, w⟩ := h.early hl
    have l : applyOps (applyOps a₀ past) old.reverse.reverse = applyOps a₀ (past ++ old) := by rw [List.reverse_reverse, ops_append]
    have w' := w.work (share Q N M B R c)
    have wc := Later.work_cost (share Q N M B R c) job
    rw [Nat.sub_sub, ← Nat.succ_mul] at w'
    have hr : r = nextS O ω B (share Q N M B R c) new.length ring (.making job (applyOps a₀ past) old.reverse) := by
      simp only [r, h.bound, h.budget, h.age, e]
    rw [hr]
    simp only [nextS]
    by_cases hm : new.length + 1 = M
    · simp only [hm, ↓reduceIte, val_bind, cost_bind]
      refine ⟨fun lt => absurd lt (lt_irrefl _), fun _ => ?_, ?_⟩
      · rw [Nat.sub_self, Nat.mul_zero, List.take_zero]
        split
        · next g b t => cases take_eq w' t; rfl
        · simp only [val_bind, val_pure, renewS_val, l]; rfl
      · split
        · simp only [cost_pure]; omega
        · next t =>
          -- the job is late
          have late := take_none w' t
          have hc := renewS_cost (O := O) (ω := ω) B (applyOps a₀ past) old.reverse
          have la : (applyOps a₀ past).length = N := by rw [← hb.len, ops_append, length_ops _ (applyOps a₀ past)]
          have := h.shortOld
          rw [l, la, List.length_reverse] at hc
          have hs := S.start_ok hb hA.head
          rw [Nat.succ_eq_add_one, hm] at late
          have hl : lateE F Q N M B R c = jobE F N M B R c := by unfold lateE; rw [ite_eq_right (by omega)]
          simp only [cost_bind, cost_pure, hc, hl]
          unfold jobE
          omega
    · simp only [hm, ↓reduceIte, val_bind, cost_bind, val_pure, cost_pure]
      exact ⟨fun _ => ⟨_, rfl, w'⟩, fun le => by omega, by omega⟩
  · have e := h.late (not_lt.1 hl)
    have short := h.short
    have tk : new.take (2 * (new.length - M)) = (new ++ [op]).take (2 * (new.length - M)) :=
      (List.take_append_of_le_length (by omega)).symm
    have hr' : r = nextS O ω B (share Q N M B R c) new.length ring
        (.running (after O ω start ((new ++ [op]).take (2 * (new.length - M)))) (applyOps a₀ (past ++ old))) := by
      simp only [r, h.bound, h.budget, h.age, e, tk, start]
    obtain ⟨p1, p2⟩ := replay_ok S hb hB hA (u := 2 * (new.length - M)) (by rw [List.length_append, List.length_singleton]; omega)
    obtain ⟨q1, q2⟩ := replay_ok S hb hB hA (u := 2 * (new.length - M) + 1) (by rw [List.length_append, List.length_singleton]; omega)
    rw [hr']
    simp only [nextS, val_bind, cost_bind, val_pure, cost_pure, hr _ (show 2 * (new.length - M) < new.length + 1 by omega),
      hr _ (show 2 * (new.length - M) + 1 < new.length + 1 by omega), start, p1, q1]
    refine ⟨fun lt => by omega, fun _ => ?_, by omega⟩
    rw [show 2 * (new.length + 1 - M) = 2 * (new.length - M) + 1 + 1 by omega]

/-- **One assignment**: a right state, the right answer, and the bound for its steps. The state is one of the same period, or the first of the next
one. -/
theorem Inv.step (S : Base O P F T c N B ω A) (h : Inv O F Q c N B ω a₀ past old new W) (h₀ : Fits N B a₀)
    (hB : ∀ o ∈ past ++ old ++ new ++ [op], |o.2| ≤ B) (hA : Along A a₀ (past ++ old ++ new ++ [op])) : let r := stepS O ω W op
    (Inv O F Q c N B ω a₀ past old (new ++ [op]) r.val.1 ∨ Inv O F Q c N B ω a₀ (past ++ old) (new ++ [op]) [] r.val.1) ∧
      r.val.2 = lis (vals (applyOps a₀ (past ++ old ++ new ++ [op]))) ∧
      r.cost ≤ rateE P Q T N M B R c + (if W.age + 1 = M then lateE F Q N M B R c else 0) := by
  have hM : 1 ≤ M := by have := S.ht; have := S.tm; omega
  have short := h.short
  have assoc : past ++ old ++ new ++ [op] = past ++ (old ++ new ++ [op]) := by simp
  have assoc' : past ++ old ++ new ++ [op] = past ++ old ++ (new ++ [op]) := by simp
  have fit : ∀ xs ys, xs ++ ys = past ++ old ++ new ++ [op] → Fits N B (applyOps a₀ xs) := fun xs ys e =>
    h₀.ops fun o m => hB o (by rw [← e]; exact List.mem_append_left _ m)
  -- what answers
  obtain ⟨s1, s2⟩ := S.step_ok (xs := old ++ new) (o := op) (fit past _ assoc.symm) (fun o m => hB o (by rw [assoc]; exact List.mem_append_right _ m))
    (by rw [assoc] at hA; exact hA.drop)
  rw [← h.serve, ← ops_append, ← assoc] at s1
  rw [← h.serve] at s2
  have serve' : (O.step ω W.serve op).val.1 = after O ω (O.start B ω (applyOps a₀ past)).val (old ++ (new ++ [op])) := by
    rw [h.serve, ← List.append_assoc, after_snoc]
  -- the log
  have ring' : ∀ u < new.length + 1, (W.ring.setIfInBounds W.age op).getD u (0, 0) = (new ++ [op]).getD u (0, 0) := fun u hu => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, h.age, List.getD_eq_getElem?_getD]
    by_cases e : new.length = u
    · subst e; simp [h.size, short]
    · have := h.ring u (by omega)
      rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD] at this
      rw [ite_eq_right e, this, List.getElem?_append_left (by omega)]
  have log' : op :: W.log = (new ++ [op]).reverse := by rw [h.log]; simp
  have size' : (W.ring.setIfInBounds W.age op).size = 2 * M := by simp [h.size]
  have len : (new ++ [op]).length = new.length + 1 := by simp
  -- the next `O`
  have hB' : ∀ o ∈ new ++ [op], |o.2| ≤ B := fun o m => hB o (by rw [assoc']; exact List.mem_append_right _ m)
  obtain ⟨n1, n2, n3⟩ := next_ok S h (fit (past ++ old) _ assoc'.symm) hB' (by rw [assoc'] at hA; exact hA.drop) ring'
  rw [← h.age] at n3
  have cost : (stepS O ω W op).cost ≤ rateE P Q T N M B R c + (if W.age + 1 = M then lateE F Q N M B R c else 0) := by
    unfold rateE
    simp only [stepS, cost_bind, cost_tick, cost_writeA, val_writeA]
    generalize (if W.age + 1 = M then lateE F Q N M B R c else 0) = late at *
    split_ifs
    · split <;> simp only [cost_pure] <;> omega
    · simp only [cost_pure]; omega
  refine ⟨?_, ?_, cost⟩
  · by_cases full : new.length + 1 = 2 * M
    · -- the end of the period
      have e := n2 (by omega)
      rw [show 2 * (new.length + 1 - M) = (new ++ [op]).length by rw [len]; omega, List.take_length] at e
      have final : applyOps (applyOps a₀ (past ++ old)) (new ++ [op]) = applyOps a₀ (past ++ old ++ (new ++ [op])) := (ops_append _ _ _).symm
      have hv := renewS_val (O := O) (ω := ω) B (applyOps a₀ (past ++ old)) (op :: W.log)
      have hc := renewS_cost (O := O) (ω := ω) B (applyOps a₀ (past ++ old)) (op :: W.log)
      rw [log', List.reverse_reverse, final] at hv hc
      have ok := S.start_ok (fit (past ++ old ++ (new ++ [op])) [] (by simp))
        (by rw [← assoc']; exact Along.head (Along.drop (ys := []) (by simpa using hA)))
      refine Or.inr ?_
      simp only [stepS, val_bind, val_writeA, h.age, full, ↓reduceIte]
      rw [h.age] at e
      rw [e]
      simp only [val_pure]
      refine ⟨h.bound, h.budget, by simp, rfl, by rw [← h.age]; exact size', fun u hu => absurd hu (Nat.not_lt_zero _), rfl, by simp; omega,
        by rw [len]; omega, fun _ => ⟨_, by rw [log'], ?_⟩, fun le => absurd le (by simp; omega)⟩
      rw [h.bound, ← hv]
      refine Later.within_defer _ ?_
      rw [hc, length_ops, h₀.len, List.length_reverse, len, List.length_nil]
      unfold jobE
      omega
    · -- within the period
      refine Or.inl ?_
      have hs : (stepS O ω W op).val.1 = ⟨W.B, W.budget, (O.step ω W.serve op).val.1,
          (nextS O ω W.B W.budget W.age (W.ring.setIfInBounds W.age op) W.next).val, op :: W.log, W.ring.setIfInBounds W.age op, W.age + 1⟩ := by
        simp only [stepS, val_bind, val_writeA, show ¬ W.age + 1 = 2 * M by rw [h.age]; exact full, ↓reduceIte, val_pure]
      rw [hs]
      exact ⟨h.bound, h.budget, serve', log', size', by rw [len]; exact ring', by rw [len]; exact congrArg (· + 1) h.age, by rw [len]; omega,
        h.shortOld, by rw [len]; exact n1, by rw [len]; exact n2⟩
  · rw [← s1]
    simp only [stepS, val_bind, val_writeA]
    split_ifs
    · split <;> rfl
    · rfl

/-- The same for `Ok`. -/
theorem Ok.step (S : Base O P F T c N B ω A) {ops : List Op} (h : Ok O F Q c N B ω a₀ ops W) (h₀ : Fits N B a₀)
    (hB : ∀ o ∈ ops ++ [op], |o.2| ≤ B) (hA : Along A a₀ (ops ++ [op])) : let r := stepS O ω W op
    Ok O F Q c N B ω a₀ (ops ++ [op]) r.val.1 ∧ r.val.2 = lis (vals (applyOps a₀ (ops ++ [op]))) ∧
      r.cost ≤ rateE P Q T N M B R c + (if W.age + 1 = M then lateE F Q N M B R c else 0) := by
  obtain ⟨past, old, new, rfl, h⟩ := h
  obtain ⟨h1, h2⟩ := h.step S h₀ hB hA
  exact ⟨h1.elim (fun h => ⟨_, _, _, by simp, h⟩) fun h => ⟨_, _, _, by simp, h⟩, h2⟩

end DynLIS.CubeOuter.Space
