import RangeLIS.Curve.RDefs

/-!
# R3, all runs of the changes of the maxima: the programs (definitions only)

**Paper:** `lem:new-maxima`.

The second half of `RDefs.lean`; the explanations are there.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps

variable {σ : Type}

/-! ### All runs of the change of the maximum -/

/-- An interval `a … b` of columns of a subproblem. -/
structure Span (σ : Type) where
  J : Job σ
  a : ℤ
  b : ℤ

/-- Both ends of all intervals, as requested columns, together for the intervals of one subproblem (which are neighbours in the list). -/
def groupT : List (Span σ) → Steps (List (Job σ × List ℤ))
  | [] => do tick; return []
  | t :: L => do
    tick
    let G ← groupT L
    match G with
    | [] => return [(t.J, [t.a, t.b])]
    | g :: G' => if t.J.id = g.1.id then return (t.J, t.a :: t.b :: g.2) :: G' else return (t.J, [t.a, t.b]) :: g :: G'

/-- All members of all lists, in order. -/
def flatT {δ : Type} : List (List δ) → Steps (List δ)
  | [] => do tick; return []
  | A :: L => do
    tick
    let r ← flatT L
    appendL A r

/-- An interval `a … b` of columns, the change of the maximum at `a` and at `b`, and the least winners at `a` and at `b`, old and new. -/
structure Hulls (σ : Type) where
  J : Job σ
  a : ℤ
  b : ℤ
  ga : ℤ
  gb : ℤ
  o₁ : ℤ
  o₂ : ℤ
  n₁ : ℤ
  n₂ : ℤ

/-- The old values are read here, one by one; `W` has the new ones. -/
def hullsT : List (Span σ) → List (ℤ × ℤ) → Steps (List (Hulls σ))
  | t :: L, w :: w' :: W => do
    tick
    let o ← t.J.O.ask t.J.s t.a
    let o' ← t.J.O.ask t.J.s t.b
    let r ← hullsT L W
    return ⟨t.J, t.a, t.b, w.1 - o.1, w'.1 - o'.1, o.2.1, o'.2.1, w.2, w'.2⟩ :: r
  | _, _ => do tick; return []

/-- "Continue only on a flag or genuine nonconstancy, using actual values at singletons." -/
def runTurnT : List (Hulls σ) → List (Option ℤ) → List (Option ℤ) → Steps (List (Turn (Span σ) (List Piece) Unit))
  | h :: L, t :: T, t' :: T' => do
    tick
    let R ← runTurnT L T T'
    if h.a = h.b ∨ (t.isSome ∧ t'.isSome ∧ h.ga = h.gb) then return .done [(h.a, h.b, h.ga)] :: R
    else return .split ⟨h.J, h.a, (h.a + h.b) / 2⟩ ⟨h.J, (h.a + h.b) / 2 + 1, h.b⟩ () :: R
  | _, _, _ => do tick; return []

/-- "Coalesce equal runs." -/
def mergeT : List Piece → Steps (List Piece)
  | [] => do tick; return []
  | [p] => do tick; return [p]
  | p :: q :: P => do
    tick
    if p.2.2 = q.2.2 then mergeT ((p.1, q.2.1, p.2.2) :: P)
    else
      let r ← mergeT (q :: P)
      return p :: r
termination_by P => P.length

/-- **For every subproblem all runs of the change of its maximum.**  "For each tested interval take the two old and two new least winners at its endpoints.  Test `D` on the two winner hulls times this interval, using a separate ordered batch per date.  Test equality at the ends." -/
def manyRunsT (Q : Screen) (d : ℕ) (js : List (Job σ)) : Steps (List (List Piece)) := do
  let L ← mapL (fun J : Job σ => (⟨J, J.c₀, J.c₁⟩ : Span σ)) js
  let A ← batchT (fun L => do
      let G ← groupT L
      let W ← manyPointsT Q d false G
      let W' ← flatT W
      let H ← hullsT L W'
      let B ← mapL (fun h : Hulls σ => (⟨h.o₁, h.o₂, h.a, h.b⟩ : Box)) H
      let B' ← mapL (fun h : Hulls σ => (⟨h.n₁, h.n₂, h.a, h.b⟩ : Box)) H
      let T ← Q.test B
      let T' ← Q.test B'
      runTurnT H T T') (fun _ => appendL) (d + 1) L
  traverseL mergeT A

/-- **One problem: all runs of the change of the maximum.** -/
def runsT (O : Solver σ) (Q : Screen) (X : Axes) (s : σ) : Steps (List Piece) := do
  let A ← manyRunsT Q X.d [X.job O s]
  return A.headD []

end RangeLIS.Curve
