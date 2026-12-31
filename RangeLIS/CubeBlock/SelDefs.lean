module

public import RangeLIS.CubeBlock.StoreUnit
public import RangeLIS.CubeBlock.Programs
public import RangeLIS.StaticDefs

/-!
# The shared selector of a strip: invariant, readings and tables (definitions only)

**Task.** For source `i` and column `t` find the best row `w` of the cut `P`, the greatest `f i w + A w t`, over a stretch of rows.

**State.** A binary tree over the rows `-X … Y`; a node has a stretch `a … b`, its halves are `a … m` and `m + 1 … b` with `m = (a + b) / 2`.
A `flat` stretch has no edge with a label of a point, neither of the build nor of now; its best row is known without a search (`CornerStmt`).
A `fork` has a table `θ`: for each source the first column where the later half is at least as good as the earlier one.

**Invariant** (`Ok`). At a fork, for each source `i` and each column `t` that are comparable with **all** rows of the stretch:
`θ i ≤ t ↔ Wins S i t a b`. Every clause is about **one** source and the scores of that source alone. So it makes sense, and is kept, when the
sources see different grids. That `θ i` does not grow with `i` is a consequence when all sources see one grid, and is not part of the invariant.

**Why each operation restores it.** (`x`, `y` are row edges; an edge is inside `a … b` if both its ends are.)
* `build`, bottom up: a wins-test moves only at the first column and right after a cell of a row edge inside (`EventStmt`); cells of rows without a
  label are never between two columns that see the stretch. The sweep over these columns searches in the sources: `Coherent` is needed (`LaterStmt`).
* `source i a b`: a stretch without the edges `a - 1`, `b` inside is shifted as a whole or not at all: its tests are unchanged. The others, two per
  level, get a new `θ i`, by a search in the columns with the scores of source `i` alone. No other entry is touched.
* `strip z`: let `R` be the rows below `z` and `C` the columns above it; the matrix changes on `R × C` only. `R` ends in the two row edges of `z`.
  - One of them inside (`hot`, two stretches per level): all sources anew, each by a search in the columns. Only here a flat stretch is opened.
  - None inside and no moved cell inside: the stretch misses `R`, or all its rows changed by the same amount. Nothing to do, also further down.
  - None inside but a moved cell: the stretch is in `R`, and all columns of `C` see it. Outside `C` no test changed. So `θ i` is right unless the
    test is false just before `C` and true just after `C`; these sources are an interval. For them `θ i` is the first column of `C`, or right after
    a new cell in the box of `z`, or the column after `C`: the sweep of the build, over these columns only.
* `probe` changes nothing. It clips the rows to those comparable with `i` and `t`; then each stretch of the decomposition is inside.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS CubeOuter

namespace K5

open RangeLIS RangeLIS.Steps K3

variable {μ : Type}

/-! ### The state -/

inductive Node (μ : Type) where
  | flat
  | fork (θ : μ) (l r : Node μ)

/-- What is fixed at the build. `N` is the size of the tables; the array is only read. -/
structure Base where
  X : ℤ
  Y : ℤ
  N : ℕ
  src : Array Point

structure Sel (μ : Type) where
  base : Base
  root : Node μ

def Base.point (g : Base) (i : ℤ) : Point := g.src.getD i.toNat (0, 0)

/-! ### Reading -/

/-- The last row of a flat stretch before the cut goes west. -/
def corner (o : Eyes) (a b : ℤ) : Run ℤ := do
  let x ← o.P a
  last a b fun w => do
    let y ← o.P w
    return decide (y = x)

def flatAt (o : Eyes) (i : ℕ) (t a b : ℤ) : Run ℤ := do
  let w ← corner o a b
  let x ← o.f i w
  let y ← o.A w t
  return x + y

/-- The best value of a stretch, for a source and a column that are comparable with all of it. -/
def env (M : MapOps μ) (o : Eyes) (i : ℕ) (t : ℤ) : Node μ → ℤ → ℤ → Run ℤ
  | .flat, a, b => do
    tick
    flatAt o i t a b
  | .fork θ l r, a, b => do
    tick
    let c ← M.get θ i
    if c ≤ t then env M o i t r ((a + b) / 2 + 1) b else env M o i t l a ((a + b) / 2)

/-- Is the later half at least as good? -/
def wins (M : MapOps μ) (o : Eyes) (l r : Node μ) (a b i t : ℤ) : Run Bool := do
  let x ← env M o i.toNat t l a ((a + b) / 2)
  let y ← env M o i.toNat t r ((a + b) / 2 + 1) b
  return decide (x ≤ y)

/-- The first and the last column that see all rows `a … b`. -/
def colsOf (o : Eyes) (g : Base) (a b : ℤ) : Run (ℤ × ℤ) := do
  let u ← o.P a
  let v ← o.P b
  let j ← first (-g.X) g.Y fun t => do
    let q ← o.Q t
    return decide (v + b ≤ q + t)
  let j' ← last (-g.X) g.Y fun t => do
    let q ← o.Q t
    return decide (u ≤ q)
  return (j, j')

/-- The first and the last source that reach all rows `a … b`. -/
def srcsOf (o : Eyes) (g : Base) (a b : ℤ) : Run (ℤ × ℤ) := do
  let u ← o.P a
  let v ← o.P b
  let i ← first 0 (g.src.size - 1) fun i => do
    tick
    return decide ((g.point i).1 ≤ v)
  let i' ← last 0 (g.src.size - 1) fun i => do
    tick
    return decide ((g.point i).2 ≤ u + a)
  return (i, i')

def optMax : Option ℤ → Option ℤ → Option ℤ
  | none, y => y
  | some x, none => some x
  | some x, some y => some (max x y)

/-- The best value over the rows `lo … hi` of a stretch. -/
def ask (M : MapOps μ) (o : Eyes) (i : ℕ) (t lo hi : ℤ) : Node μ → ℤ → ℤ → Run (Option ℤ)
  | .flat, a, b => do
    tick
    if max a lo ≤ min b hi then
      let x ← flatAt o i t (max a lo) (min b hi)
      return some x
    else return none
  | .fork θ l r, a, b => do
    tick
    if lo ≤ a ∧ b ≤ hi then
      let x ← env M o i t (.fork θ l r) a b
      return some x
    else if hi < a ∨ b < lo then return none
    else
      let x ← ask M o i t lo hi l a ((a + b) / 2)
      let y ← ask M o i t lo hi r ((a + b) / 2 + 1) b
      return optMax x y

def probeS (M : MapOps μ) (o : Eyes) (s : Sel μ) (i : ℕ) (t a b : ℤ) : Run (Option ℤ) := do
  tick
  let p := s.base.point i
  let u ← o.Q t
  let lo ← first (max a (-s.base.X)) (min b s.base.Y) fun w => do
    let x ← o.P w
    return decide (p.2 ≤ x + w ∧ x ≤ u)
  let hi ← last (max a (-s.base.X)) (min b s.base.Y) fun w => do
    let x ← o.P w
    return decide (p.1 ≤ x ∧ x + w ≤ u + t)
  if lo ≤ hi then ask M o i t lo hi s.root (-s.base.X) s.base.Y else return none

/-! ### Tables. `q i t` is a test that stays true for later columns; in `sweep` and `patch` also for later sources. -/

/-- The sources `i₁ … cur` get the first of the columns where their test is true, or `d`. -/
def sweep (M : MapOps μ) (q : ℤ → ℤ → Run Bool) (i₁ d : ℤ) : List ℤ → ℤ → μ → Run μ
  | [], cur, θ => do
    tick
    M.set θ i₁ cur d
  | c :: cs, cur, θ => do
    tick
    let i ← first i₁ cur fun i => q i c
    let θ ← M.set θ i cur c
    sweep M q i₁ d cs (i - 1) θ

/-- `k` sources from `i` on, one by one. -/
def anew (M : MapOps μ) (q : ℤ → ℤ → Run Bool) (j j' : ℤ) : ℕ → ℤ → μ → Run μ
  | 0, _, θ => do
    tick
    return θ
  | k + 1, i, θ => do
    tick
    let t ← first j j' fun t => q i t
    let θ ← M.set θ i i t
    anew M q j j' k (i + 1) θ

/-- The tests changed only in the columns `c₁ … c₂`: sweep over the sources whose entry can move. -/
def patch (M : MapOps μ) (q : ℤ → ℤ → Run Bool) (ev : List ℤ) (c₁ c₂ : ℤ) (I J : ℤ × ℤ) (θ : μ) : Run μ := do
  let u ← (if c₂ < J.2 then first I.1 I.2 fun i => q i (c₂ + 1) else pure I.1 : Run ℤ)
  let v ← (if J.1 < c₁ then first I.1 I.2 fun i => q i (c₁ - 1) else pure (I.2 + 1) : Run ℤ)
  sweep M q u (c₂ + 1) ev (v - 1) θ

end K5

end DynLIS.CubeBlock
