module

public import RangeLIS.CubeOuter.ChainDefs
public import RangeLIS.Corridor.Later

/-!
# The chain of blocks without expensive assignments: the program (definitions only)

As `ChainDefs.lean`, but if the budget is large enough no block is built anew within one assignment. A block keeps the copy that answers and a
**job** that makes the next copy in the background (`Later`: work that is paid in parts).

* An order (`orderS`) starts the build of a new copy, from the cells of the block and the tails before it as they are at that moment.
* Every later event at the block is done on the copy that answers, and logged for the new one with the trees of tails that it needs (`Item`).
* The job has a present piece of work, `now`, and the events that came after it, `back`, newest first. When a piece is finished the next one starts:
  the next logged event, on the new copy, or turning `back` around. One **round** (`roundS`) starts the next piece if necessary and pays `E` steps.
* An event from an earlier block pays 2 rounds. An event in the block itself pays `T + M / T + M / (T / 4) + 2` rounds.
* After `T / 4` events in the block the new copy takes over, and the next one is ordered (`innerS`). If the job is late, because `E` was too small,
  it is thrown away, and a copy is built at once and paid for. So the answers are right for every budget; only the steps depend on it.

An event in the block adds 2 to the age of a copy, and no copy sees more than `2 (T / 4)` of them, so its age stays at most `T`.

**`Later`: who writes to what a job reads.** The job reads the tape, the cells of the block at the time of the order (`Row`, a tree; a change
makes a new path and leaves the old tree as it is), trees of tails (they are not written to either), and its own new copy, which nobody else can
reach before it takes over.

**The budget** is computed in preprocessing, by `budgetS`, from a price `K`, two constants of the program (in `cubeSlow` they are 2^299 and 44):
`E = K.c · lg n ^ K.e · (R + 1)² (c + 1)`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Slow

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open O7 (bd readS findS moveS Blocks blockOf Jump.real)
open RangeLIS.SqrtAlg (replayS)
open RangeLIS.Corridor (Later)

/-! ### The cells of a block, as a tree that is never written to -/

inductive Row where
  | cell (o : Option ℤ)
  /-- `h` is the number of cells in `l`. -/
  | pair (h : ℕ) (l r : Row)

/-- The `w = 2 ^ d` cells from `lo` on; those from `hi` on are taken as empty. -/
def rowS (A : Array (Option ℤ)) (hi : ℕ) : ℕ → ℕ → ℕ → Run Row
  | 0, _, lo => do tick; return .cell (if lo < hi then A.getD lo none else none)
  | d + 1, w, lo => do
    tick
    let l ← rowS A hi d (w / 2) lo
    let r ← rowS A hi d (w / 2) (lo + w / 2)
    return .pair (w / 2) l r

/-- Cell number `i` of the tree gets the content `o`. -/
def putS (o : Option ℤ) : Row → ℕ → Run Row
  | .cell _, _ => do tick; return .cell o
  | .pair h l r, i => do
    tick
    if i < h then
      let l' ← putS o l i
      return .pair h l' r
    else
      let r' ← putS o r (i - h)
      return .pair h l r'

/-- The points in the tree, whose first cell is number `lo`, in front of `acc`. -/
def listS : Row → ℕ → List Point → Run (List Point)
  | .cell none, _, acc => do tick; return acc
  | .cell (some v), lo, acc => do tick; return ((lo : ℤ), v) :: acc
  | .pair h l r, lo, acc => do
    tick
    let a ← listS r (lo + h) acc
    listS l lo a

/-! ### Logged events, and jobs -/

/-- An event as a block sees it: a point of the block, with the tails before the block; or a change of these tails on an interval, from `t` to
`t'`. -/
inductive Item where
  | inner (t : Ordnode ℤ) (x : ℕ) (v : ℤ) (add : Bool)
  | outer (t t' : Ordnode ℤ) (I : Jump) (add : Bool)

/-- What a piece of work leaves: a copy, and the logged events that it has to do next. -/
structure Stage (β : Type) where
  st : β
  rest : List Item

structure Job (β : Type) where
  now : Later (Stage β)
  back : List Item

/-- A block: the copy that answers, its cells, the number of events in it since the last order, the job. -/
structure Slot (β : Type) where
  st : β
  row : Row
  seen : ℕ
  job : Job β

/-- `E` is the budget of a round. -/
structure Chain (β : Type) where
  B : ℕ
  E : ℕ
  cells : Array (Option ℤ)
  tails : Array (Ordnode ℤ)
  slots : Array (Option (Slot β))

variable {β : Type} {M R : ℕ}

/-- One event, on one copy of block `k`. -/
def applyS (O : Blocks β M R) (N B k : ℕ) (e : Item) (s : β) : Run (β × Option Jump) := do
  tick
  match e with
  | .inner t x v add => (blockOf O N B k).event s (findS B) (readS t) ((x : ℤ), v) add
  | .outer t t' I add => (blockOf O N B k).external s (findS B) (readS (if add then t' else t)) (readS t') I

/-- The list `l` turned around, in front of `acc`. -/
def turnS : List Item → List Item → Run (List Item)
  | [], acc => do tick; return acc
  | e :: l, acc => do tick; turnS l (e :: acc)

/-- A piece of work: the first logged event. -/
def itemS (O : Blocks β M R) (N B k : ℕ) (s : β) (e : Item) (rest : List Item) : Run (Stage β) := do
  let r ← applyS O N B k e s
  return ⟨r.1, rest⟩

/-- A piece of work: turning the log around. -/
def flipS (s : β) (back : List Item) : Run (Stage β) := do
  let l ← turnS back []
  return ⟨s, l⟩

/-- A piece of work: building block `k` from its cells and the tails before it. -/
def makeS (O : Blocks β M R) (ω : Tape (Shared.Scale M) R) (N B k : ℕ) (row : Row) (t : Ordnode ℤ) : Run (Stage β) := do
  let ps ← listS row (k * M) []
  let s ← (blockOf O N B k).build ω (readS t) ps
  return ⟨s, []⟩

/-- One round: start the next piece of work if the present one is finished, and pay `E` steps. -/
def roundS (O : Blocks β M R) (N B k E : ℕ) (j : Job β) : Run (Job β) := do
  tick
  let j' : Job β := match j.now.take? with
    | none => j
    | some g => match g.rest, j.back with
      | e :: rest, back => ⟨.defer (itemS O N B k g.st e rest), back⟩
      | [], [] => j
      | [], e :: back => ⟨.defer (flipS g.st (e :: back)), []⟩
  let now ← Later.work E j'.now
  return ⟨now, j'.back⟩

def roundsS (O : Blocks β M R) (N B k E : ℕ) : ℕ → Job β → Run (Job β)
  | 0, j => do tick; return j
  | m + 1, j => do
    tick
    let j' ← roundS O N B k E j
    roundsS O N B k E m j'

/-! ### One event, and one assignment -/

/-- The profile before the block changed. -/
def outerS (O : Blocks β M R) (N B k E : ℕ) (t t' : Ordnode ℤ) (I : Jump) (add : Bool) (s : Slot β) : Run (Slot β × Option Jump) := do
  tick
  let r ← applyS O N B k (.outer t t' I add) s.st
  let j ← roundsS O N B k E 2 ⟨s.job.now, .outer t t' I add :: s.job.back⟩
  return (⟨r.1, s.row, s.seen, j⟩, r.2)

/-- The rounds that an event in the block pays. -/
def share (T M : ℕ) : ℕ := T + M / T + 1 + (M / (T / 4) + 1)

/-- A new job. Nothing is paid yet. -/
def orderS (O : Blocks β M R) (ω : Tape (Shared.Scale M) R) (N B k : ℕ) (row : Row) (t : Ordnode ℤ) : Job β :=
  ⟨.defer (makeS O ω N B k row t), []⟩

/-- The new copy, if the job has done everything. -/
def Job.ready (j : Job β) : Option β := match j.now.take?, j.back with
  | some ⟨st, []⟩, [] => some st
  | _, _ => none

/-- The point `(x, v)` of the block appears or disappears. After `T / 4` such events the new copy takes over. If it is not ready, one is built at
once. -/
def innerS (O : Blocks β M R) (T : ℕ) (ω : Tape (Shared.Scale M) R) (N B k E : ℕ) (t : Ordnode ℤ) (x : ℕ) (v : ℤ) (add : Bool) (s : Slot β) :
    Run (Slot β × Option Jump) := do
  tick
  let r ← applyS O N B k (.inner t x v add) s.st
  let row ← putS (if add then some v else none) s.row (x - k * M)
  let j ← roundsS O N B k E (share T M) ⟨s.job.now, .inner t x v add :: s.job.back⟩
  if s.seen + 1 < T / 4 then return (⟨r.1, row, s.seen + 1, j⟩, r.2)
  else match j.ready with
    | some st => return (⟨st, row, 0, orderS O ω N B k row t⟩, r.2)
    | none =>
      let g ← makeS O ω N B k row t
      return (⟨g.st, row, 0, orderS O ω N B k row t⟩, r.2)

/-- As `O7.passS`: the boundaries from number `k` on, where the profile at boundary `k` changed on the interval `o`. -/
def passS (O : Blocks β M R) (N B E : ℕ) (add : Bool) : ℕ → ℕ → Option Jump → Array (Ordnode ℤ) → Array (Option (Slot β)) →
    Run (Array (Ordnode ℤ) × Array (Option (Slot β)))
  | 0, _, _, ts, ss => do tick; return (ts, ss)
  | fuel + 1, k, o, ts, ss => do
    tick
    match o with
    | none => return (ts, ss)
    | some I =>
      if Jump.real I then
        let t := ts.getD k .nil
        let t' ← moveS add I t
        let ts' ← writeA ts k t'
        match ss.getD k none with
        | none => return (ts', ss)
        | some s =>
          let e ← outerS O N B k E t t' I add s
          let ss' ← writeA ss k (some e.1)
          passS O N B E add fuel (k + 1) e.2 ts' ss'
      else return (ts, ss)

/-- The value `v` appears in the empty cell `x`, or disappears from it. -/
def eventS (O : Blocks β M R) (T : ℕ) (ω : Tape (Shared.Scale M) R) (g : Chain β) (add : Bool) (x : ℕ) (v : ℤ) : Run (Chain β) := do
  tick
  let N := g.cells.size
  let k := x / M
  let cells ← writeA g.cells x (if add then some v else none)
  match g.slots.getD k none with
  | none => return { g with cells := cells }
  | some s =>
    let e ← innerS O T ω N g.B k g.E (g.tails.getD k .nil) x v add s
    let slots ← writeA g.slots k (some e.1)
    let p ← passS O N g.B g.E add (N / M + 1 - k) (k + 1) e.2 g.tails slots
    return { g with cells := cells, tails := p.1, slots := p.2 }

/-- The answer: the number of tails at the last boundary. -/
def lastS (M : ℕ) (g : Chain β) : Run ℕ := do
  tick
  return Ordnode.size (g.tails.getD (g.cells.size / M + 1) .nil)

/-- The event for the old value of a cell, if there is one. -/
def leaveS (O : Blocks β M R) (T : ℕ) (ω : Tape (Shared.Scale M) R) (g : Chain β) (x : ℕ) : Run (Chain β) := do
  match g.cells.getD x none with
  | none => return g
  | some v => eventS O T ω g false x v

/-- One assignment. -/
def assignS (O : Blocks β M R) (T : ℕ) (ω : Tape (Shared.Scale M) R) (g : Chain β) (op : Op) : Run (Chain β × ℕ) := do
  tick
  if op.1 < g.cells.size then
    let g₁ ← leaveS O T ω g op.1
    let g₂ ← eventS O T ω g₁ true op.1 op.2
    let a ← lastS M g₂
    return (g₂, a)
  else
    let a ← lastS M g
    return (g, a)

/-! ### Preprocessing -/

/-- `b ^ e`. -/
def powS (b : ℕ) : ℕ → Run ℕ
  | 0 => do tick; return 1
  | e + 1 => do
    tick
    let p ← powS b e
    return b * p

/-- The budget of a round: `K.unit n 0 * ((R + 1) ^ 2 * (c + 1))`. -/
def budgetS (K : Price) (n R c : ℕ) : Run ℕ := do
  let l ← log2S (n + 2)
  let p ← powS (l + 1) K.e
  return K.c * p * ((R + 1) * (R + 1) * (c + 1))

/-- The `cnt` blocks from number `k` on, each with the tails after it; `t` are the tails before block `k`. The first copy is built here. -/
def blocksS (O : Blocks β M R) (ω : Tape (Shared.Scale M) R) (B d w : ℕ) (cells : Array (Option ℤ)) :
    ℕ → ℕ → Ordnode ℤ → Run (List (Option (Slot β) × Ordnode ℤ))
  | 0, _, _ => do tick; return []
  | cnt + 1, k, t => do
    tick
    let row ← rowS cells ((k + 1) * M) d w (k * M)
    let ps ← listS row (k * M) []
    let s ← (blockOf O cells.size B k).build ω (readS t) ps
    let vs ← mapL Prod.snd ps
    let p ← replayS vs t []
    let r ← blocksS O ω B d w cells cnt (k + 1) p.1
    return (some ⟨s, row, 0, orderS O ω cells.size B k row t⟩, p.1) :: r

def startS (O : Blocks β M R) (K : Price) (c B : ℕ) (ω : Tape (Shared.Scale M) R) (a : Arr) : Run (Chain β) := do
  tick
  let cells ← toArrayL a
  let E ← budgetS K (cells.size + M + B + 3) R c
  let d ← log2S M
  let w ← powS 2 (d + 1)
  let bs ← blocksS O ω B (d + 1) w cells (cells.size / M + 1) 0 .nil
  let ts ← mapL Prod.snd bs
  let tails ← toArrayL (.nil :: ts)
  let ss ← mapL Prod.fst bs
  let slots ← toArrayL ss
  return ⟨B, E, cells, tails, slots⟩

end DynLIS.CubeOuter.Slow

namespace DynLIS.CubeOuter

/-- **The whole structure**, from the operations of its blocks, with the budget of the price `K`. -/
def slowOps {β : Type} {M R : ℕ} (O : O7.Blocks β M R) (K : Price) (T c : ℕ) : ChainOps (Slow.Chain β) M R where
  start := Slow.startS O K c
  step := Slow.assignS O T

end DynLIS.CubeOuter
