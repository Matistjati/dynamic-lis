module

public import RangeLIS.CubeOuter.Blocks
public import RangeLIS.CubeBlock.StoreUnit
public import RangeLIS.SqrtAlgDefs

/-!
# The chain of blocks: the program (definitions only)

The array has `N` cells and is cut into `N / M + 1` blocks of `M` cells (the last one may be empty). Boundary `k` is the position
`bd N M k`; block `k` is the strip between boundaries `k` and `k + 1`. The state holds the cells, for each boundary the search tree of the
tails of all cells up to it, and for each block its state from parts 5 and 6 with the number of events since it was built.

An assignment is one or two events, each done by `eventS`: the old point disappears, then the new one appears. The block of the cell
reports the interval on which the profile that leaves it changes. As long as there is such an interval, `passS` moves one tail at the next
boundary and tells the next block. Afterwards `renewS` builds the block of the cell again if another assignment could make it too old: every
event adds 2 to its age, and the age may never exceed `T`.

**Choices.** (1) There is no tree of present values. The contracts of a block allow every set `S` of keys that has the
present values, and all values lie in `-B … B`, so `S` is this interval and `Finds` is a binary search over integers. (2) An interval that
a block reports may be empty (`stop ≤ first`; the contracts do not exclude it); `Jump.real` tests this. (3) The clock counts events, not assignments.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O7

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open RangeLIS.SqrtAlg (rankS replayS changeS)

/-- A block, and the number of events since it was built. -/
structure Slot (β : Type) where
  st : β
  used : ℕ

structure Chain (β : Type) where
  B : ℕ
  cells : Array (Option ℤ)
  tails : Array (Ordnode ℤ)
  slots : Array (Option (Slot β))

/-- The last position before block `k`. -/
def bd (N M k : ℕ) : ℤ := min (N : ℤ) ((k : ℤ) * M - 1)

/-- The profile of a set of tails. -/
def readS (t : Ordnode ℤ) (i : ℤ) : Run ℤ := do
  tick
  let q ← rankS i t
  return (q : ℤ)

/-- The first integer of `-B … B` with a property that stays true. -/
def findS (B : ℕ) : Finder := fun d => do
  let i ← K3.first (-(B : ℤ)) B d
  return if i ≤ B then some i else none

/-- The points among the `len` cells from `lo` on. -/
def pointsS (A : Array (Option ℤ)) : ℕ → ℕ → Run (List Point)
  | _, 0 => do tick; return []
  | lo, len + 1 => do
    tick
    let r ← pointsS A (lo + 1) len
    return match A.getD lo none with
      | some v => ((lo : ℤ), v) :: r
      | none => r

/-- Is the interval not empty? -/
def Jump.real (I : Jump) : Bool := match I.stop with
  | none => true
  | some b => decide (I.first < b)

def topOf : Option ℤ → WithTop ℤ
  | none => ⊤
  | some b => (b : WithTop ℤ)

/-- The tails, after their profile went up (`add`) or down by one on the interval. -/
def moveS (add : Bool) (I : Jump) (t : Ordnode ℤ) : Run (Ordnode ℤ) := changeS (!add) I.first (topOf I.stop) t

variable {β : Type} {M R : ℕ}

/-- The operations of all blocks: those of `BlockOps`, told first the bound `n` and the strip `(l, r]`. -/
structure Blocks (β : Type) (M R : ℕ) where
  build : ℕ → ℤ → ℤ → Tape (Shared.Scale M) R → (ℤ → Run ℤ) → List Point → Run β
  probe : ℕ → ℤ → ℤ → β → (ℤ → Run ℤ) → ℤ → Run (Found × Option Tip)
  external : ℕ → ℤ → ℤ → β → Finder → (ℤ → Run ℤ) → (ℤ → Run ℤ) → Jump → Run (β × Option Jump)
  event : ℕ → ℤ → ℤ → β → Finder → (ℤ → Run ℤ) → Point → Bool → Run (β × Option Jump)

/-- One block. -/
def Blocks.ops (O : Blocks β M R) (n : ℕ) (l r : ℤ) : BlockOps β M R := ⟨O.build n l r, O.probe n l r, O.external n l r, O.event n l r⟩

/-- All blocks, from a definition of `BlockOps` that depends on `n`, `l`, `r`. -/
def Blocks.of (o : ℕ → ℤ → ℤ → BlockOps β M R) : Blocks β M R :=
  ⟨fun n l r => (o n l r).build, fun n l r => (o n l r).probe, fun n l r => (o n l r).external, fun n l r => (o n l r).event⟩

/-- The operations of block `k`. -/
def blockOf (O : Blocks β M R) (N B k : ℕ) : BlockOps β M R := O.ops (N + M + B + 3) (bd N M k) (bd N M (k + 1))

/-- The boundaries from number `k` on (at most `fuel`), where the profile at boundary `k` changed on the interval `o`. -/
def passS (O : Blocks β M R) (N B : ℕ) (add : Bool) : ℕ → ℕ → Option Jump → Array (Ordnode ℤ) →
    Array (Option (Slot β)) → Run (Array (Ordnode ℤ) × Array (Option (Slot β)))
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
          let e ← (blockOf O N B k).external s.st (findS B) (readS (if add then t' else t)) (readS t') I
          let ss' ← writeA ss k (some ⟨e.1, s.used⟩)
          passS O N B add fuel (k + 1) e.2 ts' ss'
      else return (ts, ss)

/-- The value `v` appears in the empty cell `x`, or disappears from it. -/
def eventS (O : Blocks β M R) (g : Chain β) (add : Bool) (x : ℕ) (v : ℤ) : Run (Chain β) := do
  tick
  let N := g.cells.size
  let k := x / M
  let cells ← writeA g.cells x (if add then some v else none)
  match g.slots.getD k none with
  | none => return ⟨g.B, cells, g.tails, g.slots⟩
  | some s =>
    let e ← (blockOf O N g.B k).event s.st (findS g.B) (readS (g.tails.getD k .nil)) ((x : ℤ), v) add
    let slots ← writeA g.slots k (some ⟨e.1, s.used + 1⟩)
    let p ← passS O N g.B add (N / M + 1 - k) (k + 1) e.2 g.tails slots
    return ⟨g.B, cells, p.1, p.2⟩

/-- Build block `k` from the cells and the tails before it. -/
def buildS (O : Blocks β M R) (ω : Tape (Shared.Scale M) R) (B : ℕ) (cells : Array (Option ℤ)) (k : ℕ) (t : Ordnode ℤ) :
    Run (Slot β × List Point) := do
  let ps ← pointsS cells (k * M) M
  let s ← (blockOf O cells.size B k).build ω (readS t) ps
  return (⟨s, 0⟩, ps)

/-- Build block `k` again if the two events of another assignment could make it older than `T`. -/
def renewS (O : Blocks β M R) (T : ℕ) (ω : Tape (Shared.Scale M) R) (g : Chain β) (k : ℕ) : Run (Chain β) := do
  tick
  match g.slots.getD k none with
  | none => return g
  | some s =>
    if T < 2 * s.used + 4 then
      let b ← buildS O ω g.B g.cells k (g.tails.getD k .nil)
      let slots ← writeA g.slots k (some b.1)
      return ⟨g.B, g.cells, g.tails, slots⟩
    else return g

/-- The answer: the number of tails at the last boundary. -/
def lastS (M : ℕ) (g : Chain β) : Run ℕ := do
  tick
  return Ordnode.size (g.tails.getD (g.cells.size / M + 1) .nil)

/-- The event for the old value of a cell, if there is one. -/
def leaveS (O : Blocks β M R) (g : Chain β) (x : ℕ) : Run (Chain β) := do
  match g.cells.getD x none with
  | none => return g
  | some v => eventS O g false x v

/-- One assignment. -/
def assignS (O : Blocks β M R) (T : ℕ) (ω : Tape (Shared.Scale M) R) (g : Chain β) (op : Op) : Run (Chain β × ℕ) := do
  tick
  if op.1 < g.cells.size then
    let g₁ ← leaveS O g op.1
    let g₂ ← eventS O g₁ true op.1 op.2
    let g₃ ← renewS O T ω g₂ (op.1 / M)
    let a ← lastS M g₃
    return (g₃, a)
  else
    let a ← lastS M g
    return (g, a)

/-- The `cnt` blocks from number `k` on, each with the tails after it; `t` are the tails before block `k`. -/
def blocksS (O : Blocks β M R) (ω : Tape (Shared.Scale M) R) (B : ℕ) (cells : Array (Option ℤ)) :
    ℕ → ℕ → Ordnode ℤ → Run (List (Option (Slot β) × Ordnode ℤ))
  | 0, _, _ => do tick; return []
  | cnt + 1, k, t => do
    tick
    let b ← buildS O ω B cells k t
    let vs ← mapL Prod.snd b.2
    let p ← replayS vs t []
    let r ← blocksS O ω B cells cnt (k + 1) p.1
    return (some b.1, p.1) :: r

def startS (O : Blocks β M R) (B : ℕ) (ω : Tape (Shared.Scale M) R) (a : Arr) : Run (Chain β) := do
  tick
  let cells ← toArrayL a
  let bs ← blocksS O ω B cells (cells.size / M + 1) 0 .nil
  let ts ← mapL Prod.snd bs
  let tails ← toArrayL (.nil :: ts)
  let ss ← mapL Prod.fst bs
  let slots ← toArrayL ss
  return ⟨B, cells, tails, slots⟩

end DynLIS.CubeOuter.O7

namespace DynLIS.CubeOuter

open O7 in
/-- **The whole structure**, from the operations of its blocks. -/
def chainOps {β : Type} {M R : ℕ} (O : Blocks β M R) (T : ℕ) : ChainOps (Chain β) M R where
  start := startS O
  step := assignS O T

end DynLIS.CubeOuter
