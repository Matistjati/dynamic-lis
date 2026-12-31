module

public import RangeLIS.CubeBlock.Programs
public import RangeLIS.TreeAlgDefs

/-!
# One change passes one strip: the programs

Two binary searches over the columns. The scores of one source at the cut `P` have changed on an interval of rows, or the strip itself has a
new point. Always in the state **with** the point, the score of a column changed exactly if every best row of the column lies in the set
of changed rows of that column, and this set is an interval `a … b`. So two questions decide a column: are the rows before `a` all worse than the
best row, and are the rows after `b` all worse? The first is true from some column on, the second up to some column.

* `testS`: one question at one column, with two probes. Columns that do not see the source (`p ≰ Q_t`) are sorted to the correct end.
* `locateS`: the two searches. The interval `a … b` comes from a look-up: for a column `t`, the first column `≥ t` that has changed rows,
  and these rows.
* `passS` (`WaveOps.pass`): the look-up is constant.
* `editS` (`WaveOps.edit`): the look-up reads two sorted arrays made from the moved cells. A cell of row edge `e` that moved from column `c`
  to `c' < c` makes `e + 1` the first changed row in the columns `c' < t ≤ c`; one that moved to `c' > c` makes `e` the last changed row in the
  columns `c < t ≤ c'` (`WaveShape.lean`).

Tests: `Tests/CubeWave.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

namespace K7

open RangeLIS Steps

/-- For a column: the first column from it on that has changed rows, the first of these rows, the last one. -/
abbrev Guide := ℤ × ℤ × ℤ

/-- The first integer of `lo, …, lo + len − 1` that passes, `lo + len` if none does. -/
def firstS (test : ℤ → Steps Bool) (lo : ℤ) (len : ℕ) : Steps ℤ := do
  tick
  let k ← TreeAlg.searchS (fun k => test (lo + k)) 0 len
  return lo + k

/-- Is the best of some rows below the best of all? `none`: there are no such rows. -/
def less : Option ℤ → Option ℤ → Bool
  | none, _ => true
  | some _, none => false
  | some u, some v => decide (u < v)

/-- `side = true`: are the rows before the changed ones all worse than the best? `side = false`: is some row after them as good as the best? -/
def testS (X Y : ℤ) (pr : ℤ → ℤ → ℤ → Steps (Option ℤ)) (p : Point) (q : ℤ → Steps ℤ) (look : ℤ → Steps Guide) (side : Bool) (t : ℤ) :
    Steps Bool := do
  tick
  let g ← look t
  if Y < g.1 then return true
  else
    let x ← q g.1
    if x < p.1 then return true
    else if x + g.1 < p.2 then return false
    else
      let all ← pr g.1 (-X) Y
      if side then
        let out ← pr g.1 (-X) (g.2.1 - 1)
        return less out all
      else
        let out ← pr g.1 (g.2.2 + 1) Y
        return !less out all

/-- The changed columns of one source. -/
def locateS (X Y : ℤ) (pr : ℤ → ℤ → ℤ → Steps (Option ℤ)) (p : Point) (q : ℤ → Steps ℤ) (look : ℤ → Steps Guide) : Steps Span := do
  tick
  let x ← firstS (testS X Y pr p q look true) (-X) (X + Y + 1).toNat
  let y ← firstS (testS X Y pr p q look false) (-X) (X + Y + 1).toNat
  if x < y then
    let g ← look x
    return some (g.1, y - 1)
  else return none

/-- `n` is not used: the searches run over the columns. -/
def passS (_n : ℕ) (X Y : ℤ) (pr : ℤ → ℤ → ℤ → Steps (Option ℤ)) (p : Point) (q : ℤ → Steps ℤ) (a b : ℤ) : Steps Span :=
  locateS X Y pr p q fun t => do
    tick
    return (t, a, b)

/-- Intervals of columns `start < t ≤ stop` with a row: `(stop, start, row)`, sorted by `stop`. -/
abbrev Runs := Array (ℤ × ℤ × ℤ)

def runsS (l : List (ℤ × ℤ × ℤ)) : Steps Runs := do
  tick
  let m ← lenL l
  let s ← ofPair (msort (fun a b => decide (a.1 ≤ b.1)) m l)
  toArrayL s

/-- The number of the first interval that ends at `t` or later. -/
def seekS (A : Runs) (t : ℤ) : Steps ℕ := do
  tick
  TreeAlg.searchS (fun k => do
    tick
    return decide (t ≤ (A.getD k (0, 0, 0)).1)) 0 A.size

def lookS (Y : ℤ) (A B : Runs) (t : ℤ) : Steps Guide := do
  tick
  let i ← seekS A t
  if i < A.size then
    let u := max t ((A.getD i (0, 0, 0)).2.1 + 1)
    let j ← seekS B u
    return (u, (A.getD i (0, 0, 0)).2.2 + 1, (B.getD j (0, 0, 0)).2.2)
  else return (Y + 1, 0, 0)

/-- The sources one after the other, from number `i` on. -/
def eachS (X Y : ℤ) (pr : ℕ → ℤ → ℤ → ℤ → Steps (Option ℤ)) (q : ℤ → Steps ℤ) (look : ℤ → Steps Guide) : ℕ → List Point → Steps (List Span)
  | _, [] => do
    tick
    return []
  | i, p :: ps => do
    tick
    let o ← locateS X Y (pr i) p q look
    let r ← eachS X Y pr q look (i + 1) ps
    return o :: r

/-- The two sorted arrays: where the first changed row is known, where the last one is. -/
def bothS (mv : List (ℤ × ℤ × ℤ)) : Steps (Runs × Runs) := do
  tick
  let ins ← filterL (fun m => decide (m.2.2 < m.2.1)) mv
  let ins ← mapL (fun m => (m.2.1, m.2.2, m.1)) ins
  let A ← runsS ins
  let outs ← filterL (fun m => decide (m.2.1 < m.2.2)) mv
  let outs ← mapL (fun m => (m.2.2, m.2.1, m.1)) outs
  let B ← runsS outs
  return (A, B)

def editS (_n : ℕ) (X Y : ℤ) (pr : ℕ → ℤ → ℤ → ℤ → Steps (Option ℤ)) (src : List Point) (q : ℤ → Steps ℤ) (mv : List (ℤ × ℤ × ℤ)) :
    Steps (List Span) := do
  tick
  let r ← bothS mv
  eachS X Y pr q (lookS Y r.1 r.2) 0 src

end K7

/-- The program of part 6. -/
def waveOps : WaveOps := ⟨K7.passS, K7.editS⟩

end DynLIS.CubeBlock
