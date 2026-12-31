module

public import RangeLIS.Corridor.FrozenDefs

/-!
# Deterministic range-LIS by corridors: the algorithm, counted (1): blocks, runs, small helpers (definitions only)

Every function returns its steps (`RangeLIS/CostModel.lean`). What each function returns, and for which arguments:
`AlgSpec.lean`; how many steps it takes: `CostSpec.lean`; both are proved (`Val.lean`, `Good.lean`).

| File | What |
|---|---|
| `AlgDefsBase` | blocks, runs, passes over lists |
| `AlgDefsJob` | one weighted box: selector over its runs, best end, conversion |
| `AlgDefsPaths` | the record `Ops` of a level; canonical paths by bisection |
| `AlgDefsScreen` | certificates and the screening of a batch of boxes |
| `AlgDefsAnswer` | best ends and whole profiles of a batch of weighted boxes |
| `AlgDefsOps` | the procedures of all heights, by recursion on the height |
| `AlgDefsBuild`, `AlgDefsAsk` | the snapshot tree; the tree with the edits; `corridor : SnapAlg` |

**Directions.** A procedure of a block works in one of two directions. `rev = false`: heights as they are. `rev = true`: the word of
the block is `flip n w`, the height `h` is `n + 1 - h`, the boundary `z` is `n - z`, and the last child comes first.

**Choices.** (1) The tree is indexed by its height; all leaves have the same depth. (2) No overlay: a query makes
new blocks above the edited leaves (`AlgDefsAsk`). (3) Between the levels there are only plain requests (`Req`); every level builds
the selectors (`Job`) of the requests it gets, so the selector of a child request is built twice (profiles, points). (4) A path is
carried across the children in the coordinates of the opposite direction, so no run list is reversed.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

/-! ### Blocks -/

/-- A block over `cnt` consecutive leaves: the snapshot kernels in both directions, the split selectors against the blocks that follow
it under the same parent, in both directions (in the direction `rev` these are the blocks before it), the number `d` of edits, and what
is below. (`Block`) -/
structure Block (C : Type) where
  cnt : ℕ
  d : ℕ
  ker : Ker
  kerR : Ker
  sel : Split
  selR : Split
  body : C

/-- What a leaf stores: the words of the snapshot (empty, or one old point) and of the present, and the present kernels. -/
structure LeafBody where
  old : Word
  new : Word
  live : Ker
  liveR : Ker

/-- Below a block of height `j + 1` there is a list of blocks of height `j`. -/
def Body : ℕ → Type
  | 0 => LeafBody
  | j + 1 => List (Block (Body j))

abbrev Leaf : Type := Block LeafBody
abbrev Node (B : Type) : Type := Block (List B)
abbrev Blk (j : ℕ) : Type := Block (Body j)

variable {C B α β : Type}

/-- The snapshot kernel in a direction. -/
def Block.kerD (b : Block C) (rev : Bool) : Ker := if rev then b.kerR else b.ker

/-- The split selector in a direction. -/
def Block.selD (b : Block C) (rev : Bool) : Split := if rev then b.selR else b.sel

/-- The present kernel of a leaf in a direction. -/
def liveD (b : Leaf) (rev : Bool) : Ker := if rev then b.body.liveR else b.body.live

/-- The snapshot word and the present word of a block (for statements; the algorithm does not use them). -/
def wordOld : (j : ℕ) → Blk j → Word
  | 0, b => LeafBody.old b.body
  | j + 1, b => (show List (Blk j) from b.body).flatMap (wordOld j)

@[inherit_doc wordOld] def wordNew : (j : ℕ) → Blk j → Word
  | 0, b => LeafBody.new b.body
  | j + 1, b => (show List (Blk j) from b.body).flatMap (wordNew j)

/-! ### Passes over lists -/

/-- `l.reverse ++ acc`. -/
def revGo : List α → List α → Steps (List α)
  | [], acc => do tick; return acc
  | x :: l, acc => do tick; revGo l (x :: acc)

/-- The list in the other order. -/
def revL (l : List α) : Steps (List α) := revGo l []

/-- `l.zip l'`. -/
def zipL : List α → List β → Steps (List (α × β))
  | x :: l, y :: l' => do
    tick
    let r ← zipL l l'
    return (x, y) :: r
  | _, _ => do tick; return []

/-- The first `i` cells of an array, in front of `acc`. -/
def cellsA (a : Array α) (x : α) : ℕ → List α → Steps (List α)
  | 0, acc => do tick; return acc
  | i + 1, acc => do tick; cellsA a x i (a.getD i x :: acc)

/-- The last cell of a list. -/
def lastL (x : α) : List α → Steps α
  | [] => do tick; return x
  | y :: l => do tick; lastL y l

/-- The children in the order of a direction. (`View::back`) -/
def kidsD (b : Node B) (rev : Bool) : Steps (List B) := if rev then revL b.body else pure b.body

/-- Put the solved ones in the places of the open ones: every `none` takes the next cell of the second list. -/
def fill (x : α) : List (Option α) → List α → Steps (List α)
  | [], _ => do tick; return []
  | some a :: l, s => do
    tick
    let r ← fill x l s
    return a :: r
  | none :: l, a :: s => do
    tick
    let r ← fill x l s
    return a :: r
  | none :: l, [] => do
    tick
    let r ← fill x l []
    return x :: r

/-- The same after a halving: every `none` takes the next two lists, one behind the other. -/
def fill2 : List (Option (List α)) → List (List α) → Steps (List (List α))
  | [], _ => do tick; return []
  | some a :: l, s => do
    tick
    let r ← fill2 l s
    return a :: r
  | none :: l, a :: a' :: s => do
    tick
    let u ← appendL a a'
    let r ← fill2 l s
    return u :: r
  | none :: l, s => do
    tick
    let r ← fill2 l s
    return [] :: r

/-! ### Runs -/

/-- The value `val` on `lo, …, hi`. A list of runs covers an interval from left to right without gaps. (`Run`) -/
structure Run where
  lo : ℕ
  hi : ℕ
  val : ℤ

/-- The run in the coordinates of the other direction. -/
def Run.flip (n : ℕ) (r : Run) : Run := ⟨n - r.hi, n - r.lo, r.val⟩

/-- Join neighbours with the same value. (`append`) -/
def joinRuns : List Run → Steps (List Run)
  | [] => do tick; return []
  | r :: l => do
    tick
    let m ← joinRuns l
    return match m with
      | [] => [r]
      | s :: m' => if s.val = r.val then ⟨r.lo, s.hi, r.val⟩ :: m' else r :: s :: m'

/-- The sum of two lists of runs over the same interval. (`plus_runs`, without joining) -/
def plusRuns : List Run → List Run → Steps (List Run)
  | a :: as, b :: bs => do
    tick
    let r ← if a.hi < b.hi then plusRuns as (b :: bs)
      else if b.hi < a.hi then plusRuns (a :: as) bs
      else plusRuns as bs
    return ⟨max a.lo b.lo, min a.hi b.hi, a.val + b.val⟩ :: r
  | _, _ => do tick; return []
termination_by l l' => l.length + l'.length

/-- The runs of a monotone function on `lo ≤ t < hi`; `fuel ≥ hi - lo`. One binary search for every run. (`monotone_runs`; half-open
here) -/
def monoRuns (f : ℕ → Steps ℤ) : ℕ → ℕ → ℕ → Steps (List Run)
  | 0, _, _ => do tick; return []
  | fuel + 1, lo, hi => do
    tick
    if hi ≤ lo then return []
    else
      let v ← f lo
      let e ← TreeAlg.searchS (fun t => do let u ← f t; return decide (u ≠ v)) (lo + 1) hi
      let r ← monoRuns f fuel e hi
      return ⟨lo, e - 1, v⟩ :: r

/-- The better of two answers (score, end): the greater score, and the smaller end if the scores are equal. (`Pick::better`) -/
def better : Option (ℤ × ℕ) → Option (ℤ × ℕ) → Option (ℤ × ℕ)
  | none, q => q
  | some p, none => some p
  | some p, some q => if p.1 < q.1 ∨ (p.1 = q.1 ∧ q.2 < p.2) then some q else some p

end RangeLIS.Corridor.Alg
