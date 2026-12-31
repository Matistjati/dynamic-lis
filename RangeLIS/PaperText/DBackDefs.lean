import RangeLIS.PaperText.CPlanThm
import RangeLIS.PaperText.DBackground
import RangeLIS.CubeOuter.SlowRow

/-! # "Every single assignment: copies in the background", 1: the program for one block

The program of `CTime*.lean` with the job of §"Every single assignment" (`Background`): what a job is, its log, `Round`, and an order.

**`Later`: who writes to what a job reads.** A piece of work of a job is started with `defer` at two places, and only there (the default value of a job, for the slot `0`
that is not used, defers an empty computation). It is paid in parts, so nobody may write to what it reads
or has written until it is finished (`Corridor/Later.lean`).
* `orderW`, the build. It reads (1) the random numbers `χ`: an array that is written only in preprocessing; (2) `row`: the tree of the cells of the block at the order (`Row`); a change
  of a cell (`putS`) makes a new path and leaves this tree as it is; (3) `t`: the tree of the tails before the block at the order; `moveT` makes a new path, too. It does **not** get the
  array of the cells (`WSt.A`), nor the array of the roots of the trees of tails (`WSt.tl`): both are written in place. All arrays that it writes are its own.
  The order itself begins the build, without paying for it; the text begins it in the next round.
* `roundW`, the first event of the log (`itemW N s it`). It reads `χ`-free data only: `it`, a cell of the log, which is read before `defer` and holds roots of trees of tails and numbers (a logged local event keeps one root of the tails
  and not two, because it does not change the profile before its block); and `s`, the unfinished copy. The arrays of windows of `s` are **written in place**, by `External` (`change3`); `Local` makes new ones (`mapArr`). `s` came out of
  the piece before (`take?`), and that piece is not used again; so this piece is the only one to have `s`, until the copy takes over. The copy that answers is another one: its arrays were made by another build. Inside of the structures
  for the scores a strip also stores two functions: they read its two staircases (`CubeBlock.K8.Cut`), arrays that the build made and that nobody writes to later. The log is an array that is used as a ring, and it is written in place:
  the job never reads it inside of a piece. That nobody writes to these things is by reading; Lean does not check it.-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps RangeLIS.Corridor DynLIS.CubeOuter.Slow

/-! ## The log: a queue in an array -/

/-- A queue in an array that is used as a ring: the first entry is at `hd`, and there are `len` of them. -/
structure Ring (α : Type) where
  a : Array α
  hd : ℕ
  len : ℕ

/-- "append it to the log". -/
def Ring.push {α : Type} (r : Ring α) (x : α) : Steps (Ring α) := do
  let a ← writeA r.a ((r.hd + r.len) % r.a.size) x
  return ⟨a, r.hd, r.len + 1⟩

/-- "the first event in the log": the entry, and the log without it. Constant time. -/
def Ring.pop? {α : Type} [Inhabited α] (r : Ring α) : Option (α × Ring α) :=
  if r.len = 0 then none else some (r.a[r.hd]!, ⟨r.a, (r.hd + 1) % r.a.size, r.len - 1⟩)

variable {c : Par} {Q τ b1 lam β : ℕ} {b2 : ℕ → ℕ → ℕ}

/-- **An event as a block sees it, and as the log keeps it.** `ext t t' a b up`: the profile before the block changes by one on `[a,b]`, up or down; `t` and `t'` are the roots of the trees of
the tails before and after the change. `loc t p up`: the point `p` appears or disappears; `t` is the root of the tree of the tails before the block. "So the log stores roots of trees that are never
written to again." -/
inductive Item {Y τ : ℕ} (Dc : Dict Y τ) where
  | ext (t t' : Dc.δ) (a b : ℕ) (up : Bool)
  | loc (t : Dc.δ) (p : ℕ × ℕ) (up : Bool)

instance {Y τ : ℕ} (Dc : Dict Y τ) : Inhabited (Item Dc) := ⟨.loc Dc.nil (0, 0) true⟩

variable (Sc : Scores c.S c.M c.Y τ b1 b2) (Dc : Dict c.Y τ)

/-- **One event on one copy**: `External` or `Local` of `CTimeExtS.lean`, `CTimeLocal.lean`, with the search tree of the keys. It returns the copy after the event and the interval on which
the profile after the block changes. `N` is the cap for the rounds of the walk. The arrays of windows of the copy are written in place. -/
def applyW (N : ℕ) (s : Slot Q Sc Dc) : Item Dc → Steps (Slot Q Sc Dc × Option (ℕ × ℕ))
  | .ext t t' a b up => do
    let r ← externalS Sc (Dc.rank t) (Dc.rank t') a b up s.G
    return (⟨r.1, s.ks, s.age⟩, r.2)
  | .loc t p up => do
    let old ← Dc.mem s.ks p.2
    let r ← localS Sc (Dc.rank t) N p (!old) up s.G
    let ks' ← Dc.ins s.ks p.2
    return (⟨r.1, ks', s.age + 1⟩, r.2)

/-- A piece of work of a job: a logged event on the new copy. The interval is not needed. -/
def itemW (N : ℕ) (s : Slot Q Sc Dc) (it : Item Dc) : Steps (Slot Q Sc Dc) := do
  let r ← applyW Sc Dc N s it
  return r.1

/-! ## The job of a block -/

/-- **A job.** `cur` is the present piece of work: when it is finished, it returns the new copy as it is after this piece. `log` holds the events that come after it, `cnt` is "a counter for the
local events since the last order". -/
structure JobW (Q : ℕ) (Sc : Scores c.S c.M c.Y τ b1 b2) (Dc : Dict c.Y τ) where
  cur : Later (Slot Q Sc Dc)
  log : Ring (Item Dc)
  cnt : ℕ

instance : Inhabited (JobW Q Sc Dc) := ⟨⟨.defer (pure default), ⟨#[], 0, 0⟩, 0⟩⟩

variable {Sc Dc}

/-- **`Round`**: "if no piece of work is unfinished, begin the next one: the build that was ordered, and after it the first event in the log; do `G` steps of the piece, or fewer if it ends."
Here the budget is `g`. The build is begun by the order, but nothing of it is paid then. -/
def roundW (N g : ℕ) (j : JobW Q Sc Dc) : Steps (JobW Q Sc Dc) := do
  tick
  match j.cur.take? with
  | none => do
    let d ← Later.work g j.cur
    return ⟨d, j.log, j.cnt⟩
  | some s =>
    match j.log.pop? with
    | none => return j
    | some (it, log) => do
      let d ← Later.work g (Later.defer (itemW Sc Dc N s it))
      return ⟨d, log, j.cnt⟩

/-- `m` rounds. -/
def roundsW (N g : ℕ) : ℕ → JobW Q Sc Dc → Steps (JobW Q Sc Dc)
  | 0, j => do tick; return j
  | m+1, j => do
    tick
    let j' ← roundW N g j
    roundsW N g m j'

/-! ## The cells of a block, and the build that a job does -/

instance : Inhabited Row := ⟨.cell none⟩

/-- The height of the tree of the cells of a block: it has `2^h > M` leaves. -/
def rowH (c : Par) : ℕ := Nat.log 2 c.M + 1

/-- The content of the position `i`, if it lies in block `k` or before it. (The leaves behind the block are empty.) -/
def rowCell (c : Par) (A : Arr) (k i : ℕ) : Option ℤ := if i ≤ k * c.M ∧ i ≤ c.n then A i else none

/-- `row` is the tree with the cells of block `k` of the array `A`; its first leaf is the position `(k-1)M+1`. "Each block also keeps its cells in a balanced search tree that is changed by
copying paths." -/
def RowOk (c : Par) (A : Arr) (k : ℕ) (row : Row) : Prop := Row.Is (rowH c) row ((k-1) * c.M + 1) (rowCell c A k)

variable (Sc Dc)

/-- **The build of a copy for a job.** As `Builder` (`CTimeEvent.lean`), but it gets the tree of the cells of the block and not the array, because the array is overwritten while the job runs. -/
structure RowBuilder (c : Par) (Q : ℕ) (Sc : Scores c.S c.M c.Y τ b1 b2) (Dc : Dict c.Y τ) (lam β : ℕ) where
  build : (Fin Q → ℕ) → Row → ℕ → Dc.δ → Steps (Cp Q Sc × Dc.δ)
  ok : ∀ {χ : Fin Q → ℕ} {A : Arr} {row k t}, Small c.n c.U A → RowOk c A k row → 1 ≤ k → k ≤ c.n' → Dc.rep (c.tails A (k-1)) t →
    IsCopy (viewOf c.S c.M c.Y χ [blk c.M (pts c.n c.U A) k] (blk c.M (pts c.n c.U A) k) (cnt (c.tails A (k-1)))) Sc 0 (Hist.keys0 [blk c.M (pts c.n c.U A) k]) lam
      (build χ row k t).val.1 ∧ Dc.rep (Hist.keys [blk c.M (pts c.n c.U A) k]) (build χ row k t).val.2 ∧ (build χ row k t).cost ≤ β

variable {Sc Dc}

/-- The copy for the cells `row` of block `k` and the tails `t`, with no local events. -/
def buildW (Jb : RowBuilder c Q Sc Dc lam β) (χ : Fin Q → ℕ) (row : Row) (k : ℕ) (t : Dc.δ) : Steps (Slot Q Sc Dc) := do
  let b ← Jb.build χ row k t
  return ⟨b.1, b.2, 0⟩

/-- **An order**: "the job is to build it for the points of the block and the incoming profile at this moment." The log is empty; its array `q` is used again. Nothing is paid now. -/
def orderW (Jb : RowBuilder c Q Sc Dc lam β) (χ : Fin Q → ℕ) (row : Row) (k : ℕ) (t : Dc.δ) (q : Array (Item Dc)) : JobW Q Sc Dc :=
  ⟨.defer (buildW Jb χ row k t), ⟨q, 0, 0⟩, 0⟩

/-- "The new copy", if the job has done everything: the present piece is finished and paid, and the log is empty. -/
def JobW.ready (j : JobW Q Sc Dc) : Option (Slot Q Sc Dc) := if j.log.len = 0 then j.cur.take? else none

end RangeLIS.PaperText.Cube
