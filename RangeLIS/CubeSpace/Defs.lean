module

public import RangeLIS.CubeOuter.SlowDefs
public import RangeLIS.Renew

/-!
# A chain of blocks in near-linear space, by building it again in the background: the program (definitions only)

`O : ChainOps γ M R` is any structure that is started from an array and then takes assignments (`CubeOuter/Blocks.lean`). It may use more and more
memory the longer it runs. `spaceOps O Q c` runs it for a limited time only. Time is divided into **periods** of `2M` assignments.

* At the beginning of a period a new `O` is *ordered*, for the array of that moment.
* During the first `M` assignments of the period it is built: each pays `budget` steps of the job (`Later`, `Corridor/Later.lean`). If the job is
  not finished after them, because `budget` was too small, it is thrown away, and the whole job is done at once and paid for.
* During the other `M` assignments it catches up: each replays two logged assignments on it, `2M` together, the last two being the present one and
  the one before.
* At the end of the period it takes over. The old one is dropped, and the next one is ordered.

So the `O` that answers was ordered one period before the last beginning of a period: less than `4M` assignments ago.

**What a job reads.** Two lists: the array for which the `O` before was ordered, which the job before has made, and the assignments since. From
these it makes its array itself (`renewS`). It also reads the table of random ranks. To none of these is ever written, and what the job makes is
given to nobody before it is finished. There is no current array here (`O` has its own), so nothing has to be saved from being overwritten. The
state keeps the two lists too, for the case that the job is late.

**The log is kept twice:** as a list, which the next job gets, and in an array of `2M` cells, where the replay finds the entry it needs. The array
is written by the assignments and read by the same assignments only, never by a job.

**The budget** is computed in preprocessing from a price `Q`, two constants of the program. For every `Q` the answers are right and a new `O` takes
over after every period; only the steps depend on it. If `Q` is a price for `O.start`, it is enough, and nothing is late (`late_zero` in
`Worst.lean`).

Proofs: `Ops.lean`, `Inv.lean`, `Worst.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Space

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open RangeLIS.Corridor (Later)

variable {γ : Type} {M R : ℕ}

/-! ### The job -/

/-- Write the assignments `log`, the last one first in the list, into an array, in the order in which they came. -/
def writesS : List Op → Array (Option ℤ) → Run (Array (Option ℤ))
  | [], A => do tick; return A
  | (x, v) :: log, A => do
    tick
    let A ← writesS log A
    writeA A x (some v)

/-- The next `O`, and its array: `a` is the array of the `O` before, `log` the assignments since. -/
def renewS (O : ChainOps γ M R) (ω : Tape (Shared.Scale M) R) (B : ℕ) (a : Arr) (log : List Op) : Run (γ × Arr) := do
  tick
  let A ← toArrayL a
  let A ← writesS log A
  let b ← Renew.cells A 0 A.size
  let g ← O.start B ω b
  return (g, b)

/-! ### The state -/

/-- The next `O`: in the making, with the two lists from which the job makes it; or finished and catching up, with the array for which it was
ordered. -/
inductive Next (γ : Type) where
  | making (job : Later (γ × Arr)) (a : Arr) (log : List Op)
  | running (g : γ) (a : Arr)

structure State (γ : Type) where
  /-- the bound for all values, for `O.start` -/
  B : ℕ
  /-- what each of the first `M` assignments of a period pays for the job -/
  budget : ℕ
  /-- the `O` that answers -/
  serve : γ
  next : Next γ
  /-- the assignments of this period, the last one first -/
  log : List Op
  /-- the same: number `i` of them in cell `i`; `2M` cells -/
  ring : Array Op
  /-- their number -/
  age : ℕ

/-! ### One assignment -/

/-- What one assignment does for the next `O`. `ring` has the present assignment already. -/
def nextS (O : ChainOps γ M R) (ω : Tape (Shared.Scale M) R) (B budget age : ℕ) (ring : Array Op) : Next γ → Run (Next γ)
  | .making job a log => do
    let job ← job.work budget
    if age + 1 = M then
      match job.take? with
      | some (g, b) => return .running g b
      | none =>
        let r ← renewS O ω B a log
        return .running r.1 r.2
    else return .making job a log
  | .running g a => do
    let r₁ ← O.step ω g (ring.getD (2 * (age - M)) (0, 0))
    let r₂ ← O.step ω r₁.1 (ring.getD (2 * (age - M) + 1) (0, 0))
    return .running r₂.1 a

/-- One assignment. (At the end of a period the next `O` is always running: `Ok.step` in `Inv.lean`.) -/
def stepS (O : ChainOps γ M R) (ω : Tape (Shared.Scale M) R) (W : State γ) (op : Op) : Run (State γ × ℕ) := do
  tick
  let r ← O.step ω W.serve op
  let ring ← writeA W.ring W.age op
  let next ← nextS O ω W.B W.budget W.age ring W.next
  if W.age + 1 = 2 * M then
    match next with
    | .running g a => return (⟨W.B, W.budget, g, .making (.defer (renewS O ω W.B a (op :: W.log))) a (op :: W.log), [], ring, 0⟩, r.2)
    | .making job a log => return (⟨W.B, W.budget, r.1, .making job a log, op :: W.log, ring, W.age + 1⟩, r.2)
  else return (⟨W.B, W.budget, r.1, next, op :: W.log, ring, W.age + 1⟩, r.2)

/-! ### Preprocessing -/

/-- The budget. If `Q` is a price for `O.start`, then `M` of these are enough for a job: the product with `Q` is for `O.start`, and 4 is for the rest
of `renewS`. -/
def budgetS (Q : Price) (N M B R c : ℕ) : Run ℕ := do
  let l ← log2S (N + M + B + 3 + 2)
  let p ← Slow.powS (l + 1) Q.e
  return (Q.c * p * ((R + 1) * (c + 1)) + 4) * (N / M + 2)

/-- The first `O` answers during the first period. The one that is ordered now is for the same array, and takes over at the end of that period. -/
def startS (O : ChainOps γ M R) (Q : Price) (c B : ℕ) (ω : Tape (Shared.Scale M) R) (a : Arr) : Run (State γ) := do
  tick
  let N ← lenL a
  let E ← budgetS Q N M B R c
  let g ← O.start B ω a
  let l ← replicateL (2 * M) ((0, 0) : Op)
  let ring ← toArrayL l
  return ⟨B, E, g, .making (.defer (renewS O ω B a [])) a [], [], ring, 0⟩

end DynLIS.CubeOuter.Space

namespace DynLIS.CubeOuter

/-- **`O`, built again in the background in every period of `2M` assignments**, with the budget of the price `Q`. -/
def spaceOps {γ : Type} {M R : ℕ} (O : ChainOps γ M R) (Q : Price) (c : ℕ) : ChainOps (Space.State γ) M R where
  start := Space.startS O Q c
  step := Space.stepS O

end DynLIS.CubeOuter
