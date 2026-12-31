import RangeLIS.Machine.RecSnap
import RangeLIS.Corridor.WorstDefs

/-!
# The dynamic structure at the instance `corridor`

`Worst.State S` has a structure `S` with a type in it as its parameter, which the translator does not handle. `WState` is `Worst.State corridor` written
out (the same eight fields), and `buildT`, `assignT`, `queryT`, `renewT` are the programs of `Worst` written out for it. They are not a new algorithm:
`build_eq`, `assign_eq`, `query_eq` say that they return the same values with the same number of steps, so everything below is about
`Worst.build corridor`, `Worst.assign corridor`, `Worst.query corridor`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000
set_option compiler.extract_closed false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Alg

/-- `Worst.State corridor`. -/
structure WState where
  inst : Snap
  arr : Array (Option ℤ)
  lists : Worst.Lists
  log : List (ℕ × Option ℤ)
  job : Later (Snap × _root_.RangeLIS.Arr)
  period : ℕ
  budget : ℕ
  age : ℕ

def WState.to (W : WState) : Worst.State corridor := ⟨W.inst, W.arr, W.lists, W.log, W.job, W.period, W.budget, W.age⟩
def WState.of (W : Worst.State corridor) : WState := ⟨W.inst, W.arr, W.lists, W.log, W.job, W.period, W.budget, W.age⟩

theorem WState.of_to (W : WState) : WState.of W.to = W := rfl
theorem WState.to_of (W : Worst.State corridor) : (WState.of W).to = W := rfl

/-- The two ways to choose the period: `some E` is `Wrap.fixed E`, `none` is `Wrap.rootPer`. -/
def perOf : Option ℕ → ℕ → Steps ℕ
  | some E, _ => pure E
  | none, n => Wrap.rootPer n

theorem perOf_some (E : ℕ) : perOf (some E) = Wrap.fixed E := rfl
theorem perOf_none : perOf none = Wrap.rootPer := rfl

def buildT (o : Option ℕ) (a : _root_.RangeLIS.Arr) : Steps WState := do
  tick
  let A ← toArrayL a
  let E ← perOf o A.size
  let f ← Worst.phiS 149 A.size
  let s ← Alg.build a
  let z ← replicateL A.size 0
  let m ← toArrayL z
  return ⟨s, A, ⟨[], [], m, 2⟩, [], .defer (pure (s, a)), E, Worst.share A.size E f, 0⟩

def renewT (a : _root_.RangeLIS.Arr) (log : List (ℕ × Option ℤ)) : Steps (Snap × _root_.RangeLIS.Arr) := do
  tick
  let A ← toArrayL a
  let A ← Worst.replay log A
  let b ← Renew.cells A 0 A.size
  let s ← Alg.build b
  return (s, b)

/-- The job is ordered by a function of its own: on the machine a deferred computation keeps the environment in which it is made, and here this is only the array and the list (`SpaceOrder.lean`). -/
def orderT (a : _root_.RangeLIS.Arr) (log : List (ℕ × Option ℤ)) : Later (Snap × _root_.RangeLIS.Arr) := .defer (renewT a log)

def assignT (W : WState) (x : ℕ) (v : Option ℤ) : Steps WState := do
  tick
  let A ← writeA W.arr x v
  let L ← W.lists.touch x
  let job ← W.job.work W.budget
  let log := (x, v) :: W.log
  match if W.age + 1 < W.period then none else job.take? with
  | none => return ⟨W.inst, A, L, log, job, W.period, W.budget, W.age + 1⟩
  | some (s, a) => return ⟨s, A, L.turn, [], orderT a log, W.period, W.budget, 0⟩

def queryT (W : WState) (l r : ℕ) : Steps ℕ := do
  tick
  let ch ← mapL (fun x => (x, W.arr.getD x none)) W.lists.old
  Alg.ask W.inst ch l r

theorem renew_eq (a : _root_.RangeLIS.Arr) (log : List (ℕ × Option ℤ)) : Worst.renew corridor a log = renewT a log := rfl

theorem build_eq (o : Option ℕ) (a : _root_.RangeLIS.Arr) :
    Worst.build corridor (perOf o) (Worst.phiS 149) a = ⟨(buildT o a).val.to, (buildT o a).cost⟩ := rfl

theorem query_eq (W : WState) (l r : ℕ) : Worst.query corridor W.to l r = queryT W l r := rfl

theorem assign_eq (W : WState) (x : ℕ) (v : Option ℤ) :
    Worst.assign corridor W.to x v = ⟨(assignT W x v).val.to, (assignT W x v).cost⟩ := by
  unfold Worst.assign assignT
  dsimp only [WState.to, bind, pure]
  split
  all_goals
    rename_i h
    have h' : (if W.age + 1 < W.period then none else (Later.work W.budget W.job).val.take? : Option (Snap × _root_.RangeLIS.Arr)) = _ := h
    rw [h']
    rfl

end RangeLIS.Machine

encode RangeLIS.Machine.WState
auto RangeLIS.Machine.buildT
auto RangeLIS.Machine.renewT
attribute [irreducible] RangeLIS.Machine.renewT
auto RangeLIS.Machine.orderT
attribute [irreducible] RangeLIS.Machine.orderT
auto RangeLIS.Machine.assignT
auto RangeLIS.Machine.queryT
