module

public import RangeLIS.Corridor.Later
public import RangeLIS.Corridor.WrapDefs

/-!
# The dynamic structure with a worst-case bound for every assignment: the algorithm (definitions only)

As in `Corridor/WrapDefs.lean`, `S : SnapAlg` answers the queries from a snapshot of the array and the list of the cells that were assigned
since, and a new snapshot is taken at every `E`-th assignment. Here it is not made at once. At a multiple of `E` it is *ordered*: a job is
started (`Later`, `Corridor/Later.lean`), and each of the next `E` assignments pays an equal part of it (`budget`). At the next multiple of `E`
it is finished and *adopted*, and the next one is ordered. So the snapshot that answers the queries is between `E` and `2E − 1` assignments old
(younger only in the first period).

**The job has everything for itself.** It is given two lists: the array as it was when the snapshot before was ordered, and the `E` assignments
since. From these it makes the array that it needs (`renew`). It does not read the current array, so nothing has to be saved from being
overwritten.

**Changed cells.** `old` lists the cells assigned since the serving snapshot was ordered, `new` those since the next one was. When that is adopted,
`new` becomes `old`. One entry per cell holds the number of the period of its last assignment and says in which lists the cell is.

**Adopting** is a constant number of moves, paid by the `tick` of the assignment. The old snapshot is dropped. That its memory can be freed in
constant time per step is by reading, as everywhere in the model (`COST_MODEL.md`).

Proofs: `Corridor/WorstInv.lean`, `Corridor/Worst.lean`, `Corridor/WorstRate.lean`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Worst

open Steps

/-! ### The cells that have changed -/

/-- The cells assigned since the last two snapshots were ordered. -/
structure Lists where
  /-- since the serving snapshot was ordered, each once -/
  old : List ℕ
  /-- since the next snapshot was ordered, each once -/
  new : List ℕ
  /-- one entry per cell: `gen` at its last assignment, `0` if there was none -/
  stamp : Array ℕ
  /-- the number of the period, counted from 2 -/
  gen : ℕ

/-- The cell `x` is assigned. A cell with the present number is in both lists, one with the number before only in `old`. Outside the array nothing
happens. -/
def Lists.touch (L : Lists) (x : ℕ) : Steps Lists := do
  let s := L.stamp.getD x L.gen
  if s = L.gen then return L
  else
    let m ← writeA L.stamp x L.gen
    return ⟨if s + 1 = L.gen then L.old else x :: L.old, x :: L.new, m, L.gen⟩

/-- The next snapshot begins to serve and one more is ordered. -/
def Lists.turn (L : Lists) : Lists := ⟨L.new, [], L.stamp, L.gen + 1⟩

/-! ### The job -/

/-- Write the assignments `log`, the last one first in the list, into an array, in the order in which they came. -/
def replay : List (ℕ × Option ℤ) → Array (Option ℤ) → Steps (Array (Option ℤ))
  | [], A => do tick; return A
  | (x, v) :: log, A => do
    tick
    let A ← replay log A
    writeA A x v

/-- The next snapshot and its array: `a` is the array of the snapshot before, `log` the assignments since. -/
def renew (S : SnapAlg) (a : Arr) (log : List (ℕ × Option ℤ)) : Steps (S.St × Arr) := do
  tick
  let A ← toArrayL a
  let A ← replay log A
  let b ← Renew.cells A 0 A.size
  let s ← S.build b
  return (s, b)

/-- What every assignment pays for the job, if making `S` takes at most `(n + 1) f` steps. -/
def share (n E f : ℕ) : ℕ := (n + 1) * (f + 2) / E + 5

/-! ### The structure -/

/-- The state. -/
structure State (S : SnapAlg) where
  /-- `S` for the snapshot that serves -/
  inst : S.St
  /-- the current array -/
  arr : Array (Option ℤ)
  /-- the changed cells -/
  lists : Lists
  /-- the assignments since the next snapshot was ordered, the last one first -/
  log : List (ℕ × Option ℤ)
  /-- the next snapshot with its array, in the making -/
  job : Later (S.St × Arr)
  /-- the period `E` -/
  period : ℕ
  /-- the steps that every assignment pays for the job -/
  budget : ℕ
  /-- the number of assignments since the next snapshot was ordered -/
  age : ℕ

/-- Preprocessing. `per` computes the period from the number `n` of cells, `top` a number `f` such that `S` is made in `(n + 1) f` steps. The first
snapshot, of the initial array, serves for two periods: it is also the first job, already done. -/
def build (S : SnapAlg) (per top : ℕ → Steps ℕ) (a : Arr) : Steps (State S) := do
  tick
  let A ← toArrayL a
  let E ← per A.size
  let f ← top A.size
  let s ← S.build a
  let z ← replicateL A.size 0
  let m ← toArrayL z
  return ⟨s, A, ⟨[], [], m, 2⟩, [], .defer (pure (s, a)), E, share A.size E f, 0⟩

/-- The assignment `A[x] := v` (no effect on the array for `x ≥ n`, but it counts for the period). If the job were not finished at the end of the
period, it would go on; `Corridor/WorstInv.lean` proves that this does not happen. -/
def assign (S : SnapAlg) (W : State S) (x : ℕ) (v : Option ℤ) : Steps (State S) := do
  tick
  let A ← writeA W.arr x v
  let L ← W.lists.touch x
  let job ← W.job.work W.budget
  let log := (x, v) :: W.log
  match if W.age + 1 < W.period then none else job.take? with
  | none => return ⟨W.inst, A, L, log, job, W.period, W.budget, W.age + 1⟩
  | some (s, a) => return ⟨s, A, L.turn, [], .defer (renew S a log), W.period, W.budget, 0⟩

/-- `LIS(A[l..r])` (both ends included; `0` for `l > r`): `S` is asked with the changed cells and their present contents. -/
def query (S : SnapAlg) (W : State S) (l r : ℕ) : Steps ℕ := do
  tick
  let ch ← mapL (fun x => (x, W.arr.getD x none)) W.lists.old
  S.ask W.inst ch l r

/-- The structure after the assignments `ops`, applied one by one to the structure of `a₀`. -/
def run (S : SnapAlg) (per top : ℕ → Steps ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : State S :=
  ops.foldl (fun W o => (assign S W o.1 o.2).val) (build S per top a₀).val

/-! ### The factor `Phi c n`, computed -/

/-- `2 ^ k`, by doubling. -/
def pow2S : ℕ → Steps ℕ
  | 0 => do tick; return 1
  | k + 1 => do tick; let r ← pow2S k; return 2 * r

/-- `Phi c n = 2 ^ (c ⌊√(lg n · lg (lg n))⌋)`. -/
def phiS (c n : ℕ) : Steps ℕ := do
  tick
  let l ← log2S (n + 2)
  let m ← log2S (l + 1 + 2)
  let s ← SqrtAlg.rootS ((l + 1) * (m + 1))
  pow2S (c * s)

/-! ### What the statements speak of, without reference to the state -/

/-- With the period `E`, the snapshot that serves after the assignments `ops` is the array after the first `served E ops` of them: one period
before the last multiple of `E`. -/
def served (E : ℕ) (ops : List (ℕ × Option ℤ)) : ℕ := (ops.length / E - 1) * E

/-- The number of different cells of an array of `n` cells that were assigned since then. -/
def changed (E n : ℕ) (ops : List (ℕ × Option ℤ)) : ℕ := (Wrap.touched n (ops.drop (served E ops))).card

/-- The steps of the assignment number `i` of `ops` (counted from 0). -/
def stepsOf (S : SnapAlg) (per top : ℕ → Steps ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (i : ℕ) : ℕ :=
  (assign S (run S per top a₀ (ops.take i)) (ops.getD i (0, none)).1 (ops.getD i (0, none)).2).cost

/-- The steps spent on what is stored after the assignments `ops` (the second measure of memory in `COST_MODEL.md`). The arrays are made in
preprocessing and only written to. Everything else that is still stored was made in preprocessing or since the serving snapshot was ordered: that
snapshot, the job as far as it is paid, and the lists. -/
def memory (S : SnapAlg) (per top : ℕ → Steps ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : ℕ :=
  (build S per top a₀).cost + ∑ i ∈ Finset.Ico (served (per a₀.length).val ops) ops.length, stepsOf S per top a₀ ops i

end RangeLIS.Corridor.Worst
