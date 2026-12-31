module

public import RangeLIS.CostModel

/-!
# Work that is paid in parts

**Trusted, an addition to the shared cost model** (`RangeLIS/CostModel.lean`, `COST_MODEL.md`). A `Steps α` gives its value and all
its steps at once. A `Later α` is a computation that was started and may not be finished. There are three operations:
* `defer m`: start `m`, pay nothing yet;
* `work k d`: go on for at most `k` steps. These steps are paid now, and one more for stopping and resuming;
* `take? d`: the result if every step has been paid, `none` otherwise.

**What is trusted.** A sequential program can be stopped after any number of steps and resumed later, and then does the same as without the
break, **provided that nobody else writes to what it reads or has written, and nobody reads what it has written before it is finished**. Stopping
and resuming takes constant time: a step is a constant amount of work and a pass over a list is one step per cell, so there is a place to stop
after every constant amount of work, and what must be kept is that place (the stack of the program stays where it is). A computation that was
continued is not used again in its old state, as for arrays.

**Lean does not check the proviso.** It has to be read off at every place where `defer` is used; `Checks/Charges.lean` prints them. There are three
programs. For `DynLIS.CubeOuter.Slow` (`CubeOuter/SlowDefs.lean`) see the header of `Headline/CubeWorst.lean`. `DynLIS.CubeOuter.Space`
(`CubeSpace/Defs.lean`) builds that structure again and again and has one more place, `renewS`; see the header of `Headline/CubeSpace.lean`. In
`RangeLIS.Corridor.Worst` (`Corridor/WorstDefs.lean`) it is used for a finished computation in `Worst.build`, and the job `renew S a log` in `Worst.assign`,
which is given two lists. A list is never written to. Every array that the job writes it has made itself, and nobody can reach it before `take?`
hands over the result.

**What is proved here.** The result does not come out before everything is paid, and it is the right one (`take_foldlM`).

**What must be checked outside this file.** No algorithm may look into a `Later` in another way, just as none may take the value of a `Steps`
without its steps: `Checks/Charges.lean` must admit from this file only the type, `defer`, `work` and `take?`. Also `Within`, below, is for proofs
only.
-/

@[expose] public section

namespace RangeLIS.Corridor

open Steps

/-- A computation that was started. No algorithm may read the two fields. -/
structure Later (α : Type) where
  /-- what it will return -/
  result : α
  /-- the number of its steps that are not paid yet -/
  unpaid : ℕ

namespace Later

variable {α : Type}

/-- Start `m`; nothing is paid yet. -/
def defer (m : Steps α) : Later α := ⟨m.val, m.cost⟩

/-- Go on for at most `k` steps, which are paid now, with one for stopping and resuming. -/
def work (k : ℕ) (d : Later α) : Steps (Later α) := ⟨⟨d.result, d.unpaid - k⟩, min k d.unpaid + 1⟩

/-- The result, if every step is paid. -/
def take? (d : Later α) : Option α := if d.unpaid = 0 then some d.result else none

/-! ### The operations do what the header says -/

theorem foldlM_work (ks : List ℕ) : ∀ d : Later α,
    (ks.foldlM (fun d k => work k d) d).val.result = d.result ∧
    (ks.foldlM (fun d k => work k d) d).cost + (ks.foldlM (fun d k => work k d) d).val.unpaid = d.unpaid + ks.length := by
  induction ks with
  | nil => exact fun d => ⟨rfl, Nat.zero_add _⟩
  | cons k ks ih =>
    intro d
    obtain ⟨h1, h2⟩ := ih (work k d).val
    simp only [List.foldlM_cons, val_bind, cost_bind, List.length_cons]
    refine ⟨h1, ?_⟩
    have h3 : (work k d).cost + (work k d).val.unpaid = d.unpaid + 1 := by simp only [work]; omega
    omega

/-- **Nothing for free.** If a computation `m` is continued with the budgets `ks` and then gives a result, it is the result of `m`, and exactly the
steps of `m` were paid, with one for each time it was resumed. -/
theorem take_foldlM (m : Steps α) (ks : List ℕ) (a : α) (h : (ks.foldlM (fun d k => work k d) (defer m)).val.take? = some a) :
    a = m.val ∧ (ks.foldlM (fun d k => work k d) (defer m)).cost = m.cost + ks.length := by
  obtain ⟨h1, h2⟩ := foldlM_work ks (defer m)
  unfold take? at h
  split_ifs at h with h3
  rw [h3] at h2
  exact ⟨(Option.some.inj h).symm.trans h1, h2⟩

/-! ### For proofs -/

/-- `d` returns `a` after at most `r` more steps. A proposition: an algorithm cannot test it. -/
def Within (d : Later α) (a : α) (r : ℕ) : Prop := d.result = a ∧ d.unpaid ≤ r

theorem within_defer (m : Steps α) {r : ℕ} (h : m.cost ≤ r) : (defer m).Within m.val r := ⟨rfl, h⟩

theorem Within.work {d : Later α} {a : α} {r : ℕ} (h : d.Within a r) (k : ℕ) : (work k d).val.Within a (r - k) :=
  ⟨h.1, Nat.sub_le_sub_right h.2 k⟩

theorem Within.take {d : Later α} {a : α} {r : ℕ} (h : d.Within a r) (hr : r = 0) : d.take? = some a := by
  have h1 : d.unpaid = 0 := by have := h.2; omega
  simp only [take?, h1, ite_true, h.1]

theorem work_cost (k : ℕ) (d : Later α) : (work k d).cost ≤ k + 1 := Nat.succ_le_succ (min_le_left _ _)

end Later

end RangeLIS.Corridor
