module

public import RangeLIS.Corridor.Later

/-!
# Range LIS with both operations below `√n`: a limit for the steps of a counted operation

the proof on paper puts a check of the fuel before every instruction, also inside imported programs. In the cost model this is work that is paid in parts
(`Corridor/Later.lean`): the operation is started, pays nothing, and then goes on for at most `k` steps. So **it stops during the work**, whatever it is made of, and no
program has to be written again.

* `stopS k m`: run `m` for at most `k` steps; its result, or `none`. `stopS_val`, `stopS_cost`: `none` exactly if `m` needs more than `k` steps; at most `k + 1` steps are made, for
  **every** `m`; with enough fuel the result is that of `m`, for one step more.
* `meterS k m`: the same step by step, so that the program knows how many steps `m` has made. **`meterS_spec`**: the count is exact, three steps are paid for one. The proof on paper
  needs the count to debit the credit of an epoch.

**What becomes of a stopped operation** (the proviso of `Later.lean`; Lean does not check it). While it runs nobody else runs, so nobody writes to what it reads. What it has
written so far must not be read by anybody. For an operation that returns a new state the caller has to give up the old state too, since arrays may have been written in place:
`FrameDefs.lean` switches the sampled structure off for good, as the proof on paper says ("disable the sampled index"). An operation that returns no state (a query) never may write to
the state (`COST_MODEL.md`: an array that was written to is not used again), so after a stop the state is as before; the answer is given up ("abandon a query with zero").
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Guard

open Steps
open Corridor (Later)

variable {α : Type}

/-! ### Programs -/

/-- Run `m` for at most `k` steps. -/
def stopS (k : ℕ) (m : Steps α) : Steps (Option α) := do
  let d ← (Later.defer m).work k
  return d.take?

/-- Go on with `d` step by step, for at most `k` steps; `u` were made before. -/
def goS : ℕ → ℕ → Later α → Steps (Option (α × ℕ))
  | 0, u, d => do
    tick
    match d.take? with
    | some a => return some (a, u)
    | none => return none
  | k + 1, u, d => do
    tick
    match d.take? with
    | some a => return some (a, u)
    | none =>
      let d' ← d.work 1
      goS k (u + 1) d'

/-- Run `m` for at most `k` steps; also the number of its steps. -/
def meterS (k : ℕ) (m : Steps α) : Steps (Option (α × ℕ)) := goS k 0 (Later.defer m)

/-! ### What they do -/

theorem stopS_val (k : ℕ) (m : Steps α) : (stopS k m).val = if m.cost ≤ k then some m.val else none := by
  simp only [stopS, val_bind, val_pure, Later.work, Later.defer, Later.take?]
  exact if_congr Nat.sub_eq_zero_iff_le rfl rfl

theorem stopS_cost (k : ℕ) (m : Steps α) : (stopS k m).cost = min k m.cost + 1 := rfl

/-- **On every tape**: never more than the limit. -/
theorem stopS_le (k : ℕ) (m : Steps α) : (stopS k m).cost ≤ k + 1 := Nat.succ_le_succ (min_le_left _ _)

/-- **With enough fuel** nothing changes but one step. -/
theorem stopS_enough {k : ℕ} {m : Steps α} (h : m.cost ≤ k) : (stopS k m).val = some m.val ∧ (stopS k m).cost = m.cost + 1 := by
  rw [stopS_val, stopS_cost, if_pos h, min_eq_right h]; exact ⟨rfl, rfl⟩

theorem goS_spec : ∀ (k u : ℕ) (d : Later α), (goS k u d).val = (if d.unpaid ≤ k then some (d.result, u + d.unpaid) else none) ∧
    (goS k u d).cost = 3 * min k d.unpaid + 1
  | 0, u, d => by
    by_cases h : d.unpaid = 0 <;> simp [goS, Later.take?, h]
  | k + 1, u, d => by
    by_cases h : d.unpaid = 0
    · simp [goS, Later.take?, h]
    · obtain ⟨a, b⟩ := goS_spec k (u + 1) (d.work 1).val
      have e : (d.work 1).val.unpaid = d.unpaid - 1 := rfl
      have e' : (d.work 1).cost = 2 := by simp only [Later.work]; omega
      have e'' : (d.work 1).val.result = d.result := rfl
      simp only [goS, Later.take?, h, if_false, val_bind, cost_bind, cost_tick, a, b, e, e', e'']
      refine ⟨?_, by omega⟩
      by_cases h' : d.unpaid ≤ k + 1
      · rw [if_pos h', if_pos (by omega : d.unpaid - 1 ≤ k)]; congr 2; omega
      · rw [if_neg h', if_neg (by omega : ¬ d.unpaid - 1 ≤ k)]

/-- **The count is exact**, and at most three steps are paid for each step of the limit. -/
theorem meterS_spec (k : ℕ) (m : Steps α) : (meterS k m).val = (if m.cost ≤ k then some (m.val, m.cost) else none) ∧ (meterS k m).cost = 3 * min k m.cost + 1 := by
  obtain ⟨a, b⟩ := goS_spec k 0 (Later.defer m)
  rw [Nat.zero_add] at a
  exact ⟨a, b⟩

/-- What is known of a run that was not stopped. -/
theorem meterS_some {k : ℕ} {m : Steps α} {a : α} {u : ℕ} (h : (meterS k m).val = some (a, u)) : a = m.val ∧ u = m.cost ∧ u ≤ k ∧ (meterS k m).cost = 3 * u + 1 := by
  obtain ⟨h1, h2⟩ := meterS_spec k m
  rw [h1] at h
  split_ifs at h with hk
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, rfl, hk, by rw [h2, min_eq_right hk]⟩

theorem meterS_le (k : ℕ) (m : Steps α) : (meterS k m).cost ≤ 3 * k + 1 := by
  rw [(meterS_spec k m).2]; have := min_le_left k m.cost; omega

end RangeLIS.BelowHalf.Guard
