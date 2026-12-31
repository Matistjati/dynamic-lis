import RangeLIS.Curve.Basic

/-!
# R3, one maximum from an old one: the programs (definitions only)

**Paper:** `lem:new-maxima`.

Source: R3 "Batch calculation from old unrestricted maxima".  Statements: `RStatements.lean`.

`D` is the change of the weighted entries `b p + M p j`.  It is known only through a `Screen`; the old optimizer only through a `Solver`.

**One depth at a time** (`batchT`).  A list of tasks is turned as a whole: each task is done, or it is split into two.  All tasks of the next depth form the next list.  So a screen is called once per depth on one ordered list, and its additive price is paid once per depth.
The four searches of R3 and R4 are of this form:

* `linesT`: "Use H1 to obtain all runs" of `D` on ordered lines `[l, r] × {x}`; a line is done if it is one point or if the screen certifies it, otherwise it is halved.
* `manyPointsT`: for a list of subproblems on ordered boxes ("Ordered boxes", the end of R3) the maxima at given columns with one extreme winner (`top = false` the least, `top = true` the greatest).  A task (`Task`) has the bracket `[l, r]`, a version `s` of the old optimizer, the stored scalar `c`, and the runs of the function that `s` has added on the
  bracket, "`D(·, y)`" for the column `y` of the parent.
* `manyRunsT` (`RRunDefs.lean`): for each subproblem all runs of the change of its maximum.
* `renewT` (`RSwapDefs.lean`): the new witnesses.

`pointsT` and `runsT` are the same with one subproblem.

**Differences against the text.**  (1) `manyPointsT` halves the interval of the columns, not the index in the list of requests; repeated columns then need no care, and the depth is that of the axis.  (2) The runs of `D(·, y)` are handed down from the parent and cut at the winner; the text
reads them again.  (3) `manyRunsT` compares the change at both ends also if the two hulls meet; it is then equal by the proof, so nothing else happens.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps

/-! ### One depth at a time -/

/-- What becomes of a task: the answer, or two tasks and what is needed to join their answers. -/
inductive Turn (α β γ : Type) where
  | done (b : β)
  | split (x y : α) (g : γ)

variable {α β γ σ : Type}

/-- The tasks of the next depth, in order. -/
def kidsT : List (Turn α β γ) → Steps (List α)
  | [] => do tick; return []
  | .done _ :: R => do tick; kidsT R
  | .split x y _ :: R => do
    tick
    let K ← kidsT R
    return x :: y :: K

/-- The answers of this depth from those of the next one. -/
def joinT (glue : γ → β → β → Steps β) : List (Turn α β γ) → List β → Steps (List β)
  | [], _ => do tick; return []
  | .done b :: R, A => do
    tick
    let r ← joinT glue R A
    return b :: r
  | .split _ _ g :: R, b :: b' :: A => do
    tick
    let c ← glue g b b'
    let r ← joinT glue R A
    return c :: r
  | .split _ _ _ :: _, _ => do tick; return []

/-- All tasks of the list, to the depth `d`. -/
def batchT (turn : List α → Steps (List (Turn α β γ))) (glue : γ → β → β → Steps β) : ℕ → List α → Steps (List β)
  | 0, _ => do tick; return []
  | _ + 1, [] => do tick; return []
  | d + 1, a :: L => do
    tick
    let R ← turn (a :: L)
    let K ← kidsT R
    let A ← batchT turn glue d K
    joinT glue R A

/-! ### All runs on ordered lines -/

/-- The rows `l … r` at the column `x`. -/
structure Line where
  l : ℤ
  r : ℤ
  x : ℤ

def Line.box (s : Line) : Box := ⟨s.l, s.r, s.x, s.x⟩

/-- One value of each line, and what the screen says about it. -/
def lineTurnT : List Line → List ℤ → List (Option ℤ) → Steps (List (Turn Line (List Piece) Unit))
  | s :: L, v :: V, t :: T => do
    tick
    let R ← lineTurnT L V T
    if s.l = s.r ∨ t.isSome then return .done [(s.l, s.r, v)] :: R
    else return .split ⟨s.l, (s.l + s.r) / 2, s.x⟩ ⟨(s.l + s.r) / 2 + 1, s.r, s.x⟩ () :: R
  | _, _, _ => do tick; return []

/-- **The values of `D` on ordered lines, as pieces.** -/
def linesT (Q : Screen) (d : ℕ) (L : List Line) : Steps (List (List Piece)) :=
  batchT (fun L => do
    let P ← mapL (fun s : Line => (s.l, s.x)) L
    let V ← Q.points P
    let B ← mapL Line.box L
    let T ← Q.test B
    lineTurnT L V T) (fun _ => appendL) d L

/-! ### The old optimizer -/

/-- "The old persistent optimizer allows unrestricted reads with both extremes and unit interval weight shifts."  `ask s j`: the maximum at `j`, its least and its greatest winner; `shift s up v w`: one more (`up`) or one less on the weights `v … w`, a new version. -/
structure Solver (σ : Type) where
  ask : σ → ℤ → Steps (ℤ × ℤ × ℤ)
  shift : σ → Bool → ℤ → ℤ → Steps σ

/-- `k` times one on `l … h`. -/
def repeatT (O : Solver σ) (up : Bool) (l h : ℤ) : ℕ → σ → Steps σ
  | 0, s => do tick; return s
  | k + 1, s => do
    tick
    let s' ← O.shift s up l h
    repeatT O up l h k s'

/-- "One stored scalar per midpoint and signed unit suffix additions for their internal jumps": at the first row of every piece, the jump from the value `u` before it is added on all rows up to `hi`.  `neg`: the jumps are taken away. -/
def jumpsT (O : Solver σ) (hi : ℤ) (neg : Bool) : σ → ℤ → List Piece → Steps σ
  | s, _, [] => do tick; return s
  | s, u, p :: P => do
    tick
    let s' ← repeatT O (if neg then decide (p.2.2 < u) else decide (u < p.2.2)) p.1 hi (p.2.2 - u).natAbs s
    jumpsT O hi neg s' p.2.2 P

/-- The value of the first piece. -/
def headV : List Piece → ℤ
  | [] => 0
  | p :: _ => p.2.2

/-! ### The maxima at given columns, with one extreme winner -/

/-- **A subproblem**: the rows `r₀ … r₁` and the columns `c₀ … c₁` of one matrix, with its own old optimizer `O` in the version `s`.  Different subproblems of a list have different numbers `id`. -/
structure Job (σ : Type) where
  id : ℕ
  O : Solver σ
  s : σ
  r₀ : ℤ
  r₁ : ℤ
  c₀ : ℤ
  c₁ : ℤ

/-- A task: the optimizer `O`, whose last row is `hi`, in the version `s`; the requested columns `xs`, all in `a … b`; the bracket `l … r` of rows; the pieces of the function that has been added to the old weights on the bracket; the stored scalar `c`. -/
structure Task (σ : Type) where
  O : Solver σ
  hi : ℤ
  xs : List ℤ
  a : ℤ
  b : ℤ
  l : ℤ
  r : ℤ
  old : List Piece
  s : σ
  c : ℤ

/-- "At the root take the entire order and `D(·, y) = 0`." -/
def Job.task (J : Job σ) (xs : List ℤ) : Task σ := ⟨J.O, J.r₁, xs, J.c₀, J.c₁, J.r₀, J.r₁, [(J.r₀, J.r₁, 0)], J.s, 0⟩

/-- The rows of the bracket at the midpoint. -/
def Task.line (v : Task σ) : Line := ⟨v.l, v.r, (v.a + v.b) / 2⟩

/-- The part of the pieces up to `q`. -/
def cutLowT (q : ℤ) (P : List Piece) : Steps (List Piece) := do
  let P' ← filterL (fun p => decide (p.1 ≤ q)) P
  mapL (fun p => (p.1, min p.2.1 q, p.2.2)) P'

/-- The part of the pieces from `q` on. -/
def cutHighT (q : ℤ) (P : List Piece) : Steps (List Piece) := do
  let P' ← filterL (fun p => decide (q ≤ p.2.1)) P
  mapL (fun p => (max p.1 q, p.2.1, p.2.2)) P'

/-- One task, whose midpoint has the pieces `P`: "add `D(π(p), x) - D(π(p), y)` to all weights, using clamping"; "the old optimum at `x` now gives the true new winner and score"; "pass the modified root to the left child on `[l, q]` and the right on `[q, r]`".  An answer is a pair of the maximum
and the winner, one for each requested column. -/
def taskT (top : Bool) (v : Task σ) (P : List Piece) : Steps (Turn (Task σ) (List (ℤ × ℤ)) Unit) := do
  let s₁ ← jumpsT v.O v.hi false v.s (headV P) P
  let s ← jumpsT v.O v.hi true s₁ (headV v.old) v.old
  let c := v.c + headV P - headV v.old
  let x := (v.a + v.b) / 2
  let o ← v.O.ask s x
  let q := if top then o.2.2 else o.2.1
  if v.xs = [] then return .done []
  else if v.a = v.b then
    let r ← mapL (fun _ => (o.1 + c, q)) v.xs
    return .done r
  else
    let x₁ ← filterL (fun j => decide (j ≤ x)) v.xs
    let x₂ ← filterL (fun j => decide (x < j)) v.xs
    let p₁ ← cutLowT q P
    let p₂ ← cutHighT q P
    return .split ⟨v.O, v.hi, x₁, v.a, x, v.l, q, p₁, s, c⟩ ⟨v.O, v.hi, x₂, x + 1, v.b, q, v.r, p₂, s, c⟩ ()

def tasksT (top : Bool) : List (Task σ) → List (List Piece) → Steps (List (Turn (Task σ) (List (ℤ × ℤ)) Unit))
  | v :: L, P :: Ps => do
    tick
    let t ← taskT top v P
    let R ← tasksT top L Ps
    return t :: R
  | _, _ => do tick; return []

/-- **The new maxima at given columns (which do not decrease) of every subproblem, each with its least (`top = false`) or greatest new winner.**  `2 ^ d` is more than the length of every axis. -/
def manyPointsT (Q : Screen) (d : ℕ) (top : Bool) (js : List (Job σ × List ℤ)) : Steps (List (List (ℤ × ℤ))) := do
  let L ← mapL (fun j : Job σ × List ℤ => j.1.task j.2) js
  batchT (fun L => do
    let S ← mapL Task.line L
    let P ← linesT Q (d + 1) S
    tasksT top L P) (fun _ => appendL) (d + 1) L

/-- The four ends of the axes, and a number `d` with `r₁ - r₀ < 2 ^ d` and `c₁ - c₀ < 2 ^ d`. -/
structure Axes where
  r₀ : ℤ
  r₁ : ℤ
  c₀ : ℤ
  c₁ : ℤ
  d : ℕ

/-- The problem on whole axes. -/
def Axes.job (X : Axes) (O : Solver σ) (s : σ) : Job σ := ⟨0, O, s, X.r₀, X.r₁, X.c₀, X.c₁⟩

/-- **One problem: the new maxima at the columns `xs`, each with one extreme winner.** -/
def pointsT (O : Solver σ) (Q : Screen) (X : Axes) (s : σ) (top : Bool) (xs : List ℤ) : Steps (List (ℤ × ℤ)) := do
  let A ← manyPointsT Q X.d top [(X.job O s, xs)]
  return A.headD []

end RangeLIS.Curve
