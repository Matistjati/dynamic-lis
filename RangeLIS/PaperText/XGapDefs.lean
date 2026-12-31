import RangeLIS.PaperText.XGapLayDefs
import RangeLIS.PaperText.XGapBot
import RangeLIS.BelowHalf.Service

/-!
# Insertions, deletions and empty places for range queries: programs, runs, contracts (definitions only)

Three kinds of data, each with updates and with the query `LIS` of the part `l..r`, both ends included, numbered from 0 (`rangeLis`, `RangeLIS/Spec.lean`, brute force):

| `World` | data | an update |
|---|---|---|
| `intsW` | an array of integers | `A[p] := v` |
| `cellsW` | an array of cells, each an integer or empty | `A[p] := c`; `c = none` empties the cell |
| `listW n` | a list of at most `n` places, each with an integer or empty | `Edit`: insert, delete, assign, empty |

**Two reductions, each by itself.**
* `botV V b`, from integers to cells: two cells for each cell (`twice`), one assignment for one assignment.
* `gapV V n`, from cells to lists: the array with gaps (`editG`), `O(log² n)` assignments for one operation, amortised; one for `set`.

**Contracts.**  `Fixed`: the structure is right on requests that are fixed in advance.  `Against`: also against an adversary that chooses each request from the answers so far.  The costs are for every outcome `ω` of the random bits.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.Headline (prob)
open RangeLIS.BelowHalf (Service)

/-! ### Data, structures, runs -/

/-- Data of type `α` with updates of type `ε`: the data after an update, and the right answer to the query `l..r`. -/
structure World (α ε : Type) where
  after : α → ε → α
  lis : α → ℕ → ℕ → ℕ

def intsW : World (List ℤ) (ℕ × ℤ) := ⟨fun A e => A.set e.1 e.2, fun A => rangeLis (A.map some)⟩
def cellsW : World Arr (ℕ × Option ℤ) := ⟨fun a e => a.set e.1 e.2, rangeLis⟩
/-- A list of at most `n` places.  An insertion into a full list, and an operation at a place that does not exist, are allowed and change nothing (`Edit.after`).  A query `l..r` counts the places that exist: it is `0` for `l > r` or if there is no place `l`, and a greater `r` than the last place means the last one. -/
def listW (n : ℕ) : World Arr Edit := ⟨Edit.after n, rangeLis⟩

/-- A counted structure; `τ` is the type of the random bits, which only `start` reads. -/
structure Dyn (τ α ε : Type) where
  State : Type
  start : τ → α → Steps State
  edit : State → ε → Steps State
  ask : State → ℕ → ℕ → Steps ℕ

/-- A `Service` of the library is such a structure for arrays of integers. -/
def ofService {τ : Type} (S : Service τ) : Dyn τ (List ℤ) (ℕ × ℤ) := ⟨S.State, S.start, fun σ e => S.assign σ e.1 e.2, S.ask⟩

/-- A request. -/
inductive Op (ε : Type) where
  | edit (e : ε)
  | ask (l r : ℕ)

def Op.isEdit {ε : Type} : Op ε → Bool
  | .edit _ => true
  | .ask _ _ => false

/-- An adversary chooses each request from the answers so far, the newest first; `none` says that an update is done. -/
abbrev Adv (ε : Type) := List (Option ℕ) → Op ε

/-- A request that was done: the data before it, the answer, the steps. -/
structure Done (α ε : Type) where
  op : Op ε
  arr : α
  ans : Option ℕ
  steps : ℕ

section runs
variable {τ α ε : Type} (V : Dyn τ α ε) (W : World α ε)

/-- One request: the next state, and what was done. -/
def serve (σ : V.State) (a : α) : Op ε → V.State × α × Done α ε
  | .edit e => ((V.edit σ e).val, W.after a e, ⟨.edit e, a, none, (V.edit σ e).cost⟩)
  | .ask l r => (σ, a, ⟨.ask l r, a, some (V.ask σ l r).val, (V.ask σ l r).cost⟩)

/-- **The first `t` requests** of an adversary, from the state `σ` for the data `a`. -/
def play (adv : Adv ε) : ℕ → V.State → α → List (Option ℕ) → List (Done α ε)
  | 0, _, _, _ => []
  | t + 1, σ, a, seen =>
    let R := serve V W σ a (adv seen)
    R.2.2 :: play adv t R.1 R.2.1 (R.2.2.ans :: seen)

/-- The same for a list of requests that is fixed in advance. -/
def playOn : V.State → α → List (Op ε) → List (Done α ε)
  | _, _, [] => []
  | σ, a, q :: qs =>
    let R := serve V W σ a q
    R.2.2 :: playOn R.1 R.2.1 qs

/-- "All answers are right." -/
def AllRight (L : List (Done α ε)) : Prop := ∀ e ∈ L, ∀ l r, e.op = .ask l r → e.ans = some (W.lis e.arr l r)

/-- The times of the updates, in order. -/
def editTimes (L : List (Done α ε)) : List ℕ := (L.filter fun e => e.op.isEdit).map Done.steps

/-- Insertions and deletions: they move other places. -/
def Edit.moves : Edit → Bool
  | .set _ _ => false
  | _ => true

/-- The times of the insertions and deletions, in order. -/
def moveTimes (L : List (Done Arr Edit)) : List ℕ := (L.filter fun e => match e.op with
  | .edit d => d.moves
  | .ask _ _ => false).map Done.steps

/-! ### Contracts

`Init` says which data are allowed at the start, `Ok` which requests; `T` is the number of requests for which the answers are promised, `δ` the probability of a wrong one; `P`, `U`, `Q` bound the preprocessing, an update on average, and a query. -/

/-- **Right on requests that are fixed in advance.** -/
structure Fixed (Init : α → Prop) (Ok : Op ε → Prop) (tapes : Finset τ) (T : ℕ) (δ P U Q : ℝ) : Prop where
  right : ∀ a, Init a → ∀ qs : List (Op ε), (∀ q ∈ qs, Ok q) → qs.length ≤ T → 1 - δ ≤ prob tapes fun ω => AllRight W (playOn V W (V.start ω a).val a qs)
  start : ∀ ω ∈ tapes, ∀ a, Init a → ((V.start ω a).cost : ℝ) ≤ P
  edits : ∀ ω ∈ tapes, ∀ a, Init a → ∀ qs : List (Op ε), (∀ q ∈ qs, Ok q) → let L := playOn V W (V.start ω a).val a qs
    ((editTimes L).sum : ℝ) ≤ (editTimes L).length * U
  asks : ∀ ω ∈ tapes, ∀ a, Init a → ∀ qs : List (Op ε), (∀ q ∈ qs, Ok q) → ∀ e ∈ playOn V W (V.start ω a).val a qs, ∀ l r, e.op = .ask l r → (e.steps : ℝ) ≤ Q

/-- **Right against every adversary that sees the answers**: the first `T` answers together, with the probability `1 - δ`; for every outcome of the random bits and every number `t` of requests the first `k` updates take at most `k U` steps, and every query at most `Q`. -/
structure Against (Init : α → Prop) (Ok : Op ε → Prop) (tapes : Finset τ) (T : ℕ) (δ P U Q : ℝ) : Prop where
  right : ∀ a, Init a → ∀ adv : Adv ε, (∀ seen, Ok (adv seen)) → ∀ t ≤ T, 1 - δ ≤ prob tapes fun ω => AllRight W (play V W adv t (V.start ω a).val a [])
  start : ∀ ω ∈ tapes, ∀ a, Init a → ((V.start ω a).cost : ℝ) ≤ P
  edits : ∀ ω ∈ tapes, ∀ a, Init a → ∀ adv : Adv ε, (∀ seen, Ok (adv seen)) → ∀ t k : ℕ, (((editTimes (play V W adv t (V.start ω a).val a [])).take k).sum : ℝ) ≤ k * U
  asks : ∀ ω ∈ tapes, ∀ a, Init a → ∀ adv : Adv ε, (∀ seen, Ok (adv seen)) → ∀ t, ∀ e ∈ play V W adv t (V.start ω a).val a [], ∀ l r, e.op = .ask l r → (e.steps : ℝ) ≤ Q

end runs

/-! ### Which data and requests -/

/-- All values that occur have the property `ok`. -/
def Vals (ok : ℤ → Prop) (a : Arr) : Prop := ∀ v, some v ∈ a → ok v

/-- Requests to an array of `N` integers. -/
def IntsOk (N : ℕ) : Op (ℕ × ℤ) → Prop
  | .edit e => e.1 < N
  | .ask l r => l ≤ r ∧ r < N

/-- Requests to an array of `N` cells. -/
def CellsOk (ok : ℤ → Prop) (N : ℕ) : Op (ℕ × Option ℤ) → Prop
  | .edit e => e.1 < N ∧ ∀ v, e.2 = some v → ok v
  | .ask l r => l ≤ r ∧ r < N

/-- Requests to a list: every place may be named, also one that does not exist; only the values are restricted. -/
def ListOk (ok : ℤ → Prop) : Op Edit → Prop
  | .edit (.ins _ c) => ∀ v, c = some v → ok v
  | .edit (.set _ c) => ∀ v, c = some v → ok v
  | _ => True

/-! ### The programs -/

section programs
variable {τ : Type}

/-- `twice`, counted. -/
def twiceS (b : ℤ) : Arr → Steps (List ℤ)
  | [] => do tick; return []
  | c :: a => do tick; let r ← twiceS b a; return b :: low b c :: r

/-- **Empty cells**, from a structure for integers, with a number `b` below all values: "slot i has two cells, a permanent ⊥ and then its value or ⊥; a query covers whole slots, and the answer is LIS − 1". -/
def botV (V : Dyn τ (List ℤ) (ℕ × ℤ)) (b : ℤ) : Dyn τ Arr (ℕ × Option ℤ) where
  State := V.State
  start ω a := do
    tick
    let A ← twiceS b a
    V.start ω A
  edit σ e := do
    tick
    V.edit σ (2 * e.1 + 1, low b e.2)
  ask σ l r := do
    tick
    let k ← V.ask σ (2 * l) (2 * r + 1)
    return k - 1

/-- The assignments of one operation, one after the other. -/
def movesV (V : Dyn τ Arr (ℕ × Option ℤ)) : V.State → Moves → Steps V.State
  | σ, [] => do tick; return σ
  | σ, m :: ms => do
    tick
    let σ' ← V.edit σ (readM m)
    movesV V σ' ms

/-- **Lists of at most `n` places**, from a structure for `slotN n` cells. -/
def gapV (V : Dyn τ Arr (ℕ × Option ℤ)) (n : ℕ) : Dyn τ Arr Edit where
  State := GapSt × V.State
  start ω xs := do
    tick
    let G ← startG n xs
    let a ← cellsG G
    let σ ← V.start ω a
    return (G, σ)
  edit S e := do
    tick
    let A ← editG S.1 e
    let σ ← movesV V S.2 A.2
    return (A.1, σ)
  ask S l r := do
    tick
    let R ← gapRange S.1 l r
    match R with
    | none => return 0
    | some pq => V.ask S.2 pq.1 pq.2

end programs

/-! ### The requests to the structure below -/

/-- A request to the cells as a request to the integers. -/
def downB (b : ℤ) : Op (ℕ × Option ℤ) → Op (ℕ × ℤ)
  | .edit e => .edit (2 * e.1 + 1, low b e.2)
  | .ask l r => .ask (2 * l) (2 * r + 1)

/-- The assignments `ms` as requests. -/
def sends (ms : Moves) : List (Op (ℕ × Option ℤ)) := ms.map fun m => .edit (readM m)

/-- The request to the array for the query `l..r`; none, if there is no place in `l..r`. -/
def asks (G : GapSt) (l r : ℕ) : List (Op (ℕ × Option ℤ)) := match (gapRange G l r).val with
  | none => []
  | some pq => [.ask pq.1 pq.2]

/-- **The requests to the array for the requests to the list.** -/
def downs : GapSt → List (Op Edit) → List (Op (ℕ × Option ℤ))
  | _, [] => []
  | G, .edit e :: qs => sends (editG G e).val.2 ++ downs (editG G e).val.1 qs
  | G, .ask l r :: qs => asks G l r ++ downs G qs

/-- The layout after the requests. -/
def layG : GapSt → List (Op Edit) → GapSt
  | G, [] => G
  | G, .edit e :: qs => layG (editG G e).val.1 qs
  | G, .ask _ _ :: qs => layG G qs

/-- The updates in a list of requests. -/
def edits {ε : Type} (qs : List (Op ε)) : ℕ := (qs.filter Op.isEdit).length

end RangeLIS.PaperText.XGap
