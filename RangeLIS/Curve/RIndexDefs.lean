import RangeLIS.Curve.RSwapDefs
import RangeLIS.Charges.Static

/-!
# R1, a direct signed comparison: the programs (definitions only)

**Paper:** `lem:signed`, `lem:history`.

Source: R1 "A direct signed comparison".  Statements: `RIndexStatements.lean`.

**A comparison from signed rectangles.**  "Suppose a matrix difference `D` is given by `u` signed constant rectangles, with all other values zero. Repetitions add."  `rectsT` builds three sweeps (`RectIndex`):
* `rows`: "A persistent sweep in `i`": the version at row `i` is the function `D(i, ·)`, with minima of it and of its negative (`Stripe`);
* `cols`: "A second sweep transposes this";
* `cnt`: "A third sweep counts the points with nonzero `δ` in rectangles by differences of prefix counts, without sign cancellation".  `mixedT`: "Each rectangle has at most four contributions … Sort and cancel equal coordinates."

`RectIndex.testT`: "For `[l, r] × [s, t]` test that the first row and first column have no internal jump, and that `(l, r] × (s, t]` contains no nonzero mixed difference."

**A sum of comparisons.**  "Build one tree halving the list. For each comparison separately test a node's hull, which is the rectangle from the first lower to the last upper corner. On success add the constant lazily to the list node. On failure descend, or flag a singleton."  `sumScreen` is this as a `Screen`.
The tree is that of the places `0 … M` of the list: `V` has the lazy sums and `F` the flags, both stores with range operations.

**Differences against the text.**  (1) A row has no list of column jumps with counts; its constancy is seen from the minima of the row and of its negative.  (2) Equal neighbours of the list of boxes get one place (`placesT`), so that the tree has at most `4 n + 1` places also if a box is repeated many times.
(3) A list of points is a list of boxes with one entry: "A singleton **point** always passes".
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Store (Cold Vec Table)
open RangeLIS.Charges (msortS lenS)
open DynLIS.CubeBlock (K3.wide)

/-! ### A persistent sweep -/

/-- The versions of a function, one after every event: `ver` has for every row the number of the last event at or before it, `tab` has the versions by number. -/
structure Sweep where
  ver : Vec
  tab : Table Stripe

/-- The events in the order of their rows; `(i, l, h, c)`: from row `i` on add `c` on `l … h`.  `e` is the number of the next event, `W` the last version. -/
def sweepGoT (hi : ℤ) : List (ℤ × Piece) → ℤ → Stripe → Sweep → Steps Sweep
  | [], _, _, A => do tick; return A
  | x :: E, e, W, A => do
    tick
    let W' ← W.addT x.2.1 x.2.2.1 x.2.2.2
    let T ← A.tab.put e W'
    let V ← A.ver.set zeroCold x.1 hi e
    sweepGoT hi E (e + 1) W' ⟨V, T⟩

/-- A list in order. -/
def sortT {α : Type} (le : α → α → Bool) (L : List α) : Steps (List α) := do
  let n ← lenS L
  msortS le n L

/-- Rows `lo … hi`, functions on `lo' … hi'`. -/
def rSweepT (lo hi lo' hi' : ℤ) (E : List (ℤ × Piece)) : Steps Sweep := do
  let E' ← sortT (fun x y => decide (x.1 ≤ y.1)) E
  let n ← lenS E'
  let W ← Stripe.zeroT lo' hi'
  let V ← Vec.start lo hi
  let T₀ ← Table.start 0 n
  let T ← T₀.put 0 W
  sweepGoT hi E' 1 W ⟨V, T⟩

/-- The version at row `i`. -/
def Sweep.atT (A : Sweep) (i : ℤ) : Steps (Option Stripe) := do
  let e ← A.ver.get zeroCold i
  A.tab.get e

/-! ### The index of a list of signed rectangles -/

/-- A signed constant rectangle. -/
abbrev Rect := Box × ℤ

def rowsT : List Rect → Steps (List (ℤ × Piece))
  | [] => do tick; return []
  | x :: L => do
    tick
    let r ← rowsT L
    return (x.1.r₁, x.1.c₁, x.1.c₂, x.2) :: (x.1.r₂ + 1, x.1.c₁, x.1.c₂, -x.2) :: r

def colsT : List Rect → Steps (List (ℤ × Piece))
  | [] => do tick; return []
  | x :: L => do
    tick
    let r ← colsT L
    return (x.1.c₁, x.1.r₁, x.1.r₂, x.2) :: (x.1.c₂ + 1, x.1.r₁, x.1.r₂, -x.2) :: r

/-- The four mixed differences of every rectangle, `(i, j, value)`. -/
def cornersT : List Rect → Steps (List (ℤ × ℤ × ℤ))
  | [] => do tick; return []
  | x :: L => do
    tick
    let r ← cornersT L
    return (x.1.r₁, x.1.c₁, x.2) :: (x.1.r₁, x.1.c₂ + 1, -x.2) :: (x.1.r₂ + 1, x.1.c₁, -x.2) :: (x.1.r₂ + 1, x.1.c₂ + 1, x.2) :: r

/-- The order of the places. -/
def before (x y : ℤ × ℤ × ℤ) : Bool := decide (x.1 < y.1 ∨ x.1 = y.1 ∧ x.2.1 ≤ y.2.1)

/-- In an ordered list: add the values at equal places, and leave out the places with the value zero. -/
def cancelT : List (ℤ × ℤ × ℤ) → Steps (List (ℤ × ℤ × ℤ))
  | [] => do tick; return []
  | [x] => do tick; if x.2.2 = 0 then return [] else return [x]
  | x :: y :: L => do
    tick
    if x.1 = y.1 ∧ x.2.1 = y.2.1 then cancelT ((x.1, x.2.1, x.2.2 + y.2.2) :: L)
    else
      let r ← cancelT (y :: L)
      if x.2.2 = 0 then return r else return x :: r
termination_by L => L.length

/-- The places with a nonzero mixed difference. -/
def mixedT (rs : List Rect) : Steps (List (ℤ × ℤ × ℤ)) := do
  let L ← cornersT rs
  let L' ← sortT before L
  cancelT L'

structure RectIndex where
  rows : Sweep
  cols : Sweep
  cnt : Sweep

/-- **The index**, for entries in the rows `r₀ … r₁` and the columns `c₀ … c₁`. -/
def rectsT (r₀ r₁ c₀ c₁ : ℤ) (rs : List Rect) : Steps RectIndex := do
  let E ← rowsT rs
  let A ← rSweepT r₀ r₁ c₀ c₁ E
  let E' ← colsT rs
  let A' ← rSweepT c₀ c₁ r₀ r₁ E'
  let N ← mixedT rs
  let E'' ← mapL (fun x : ℤ × ℤ × ℤ => (x.1, x.2.1, c₁, 1)) N
  let A'' ← rSweepT r₀ r₁ c₀ c₁ E''
  return ⟨A, A', A''⟩

/-- `D p j`. -/
def RectIndex.readT (A : RectIndex) (p j : ℤ) : Steps ℤ := do
  let W ← A.rows.atT p
  match W with
  | none => return 0
  | some W => W.getT j

/-- **The value of `D` on the box, if it has only one.** -/
def RectIndex.testT (A : RectIndex) (b : Box) : Steps (Option ℤ) := do
  let W ← A.rows.atT b.r₁
  let U ← A.cols.atT b.c₁
  let X ← A.cnt.atT b.r₁
  let Y ← A.cnt.atT b.r₂
  match W, U, X, Y with
  | some W, some U, some X, some Y => do
    let f ← W.flatT b.c₁ b.c₂
    let g ← U.flatT b.r₁ b.r₂
    let y₂ ← Y.getT b.c₂
    let y₁ ← Y.getT b.c₁
    let x₂ ← X.getT b.c₂
    let x₁ ← X.getT b.c₁
    if f = true ∧ g = true ∧ y₂ - y₁ - x₂ + x₁ = 0 then
      let v ← W.getT b.c₁
      return some v
    else return none
  | _, _, _, _ => return none

/-! ### The sum of a list of comparisons, on a list of boxes -/

/-- A comparison: a program that tests one box. -/
abbrev BoxTest := Box → Steps (Option ℤ)

/-- Every box with its place; equal neighbours have the same.  `b₀`, `i`: the box before and its place. -/
def placesT : Box → ℤ → List Box → Steps (List (ℤ × Box))
  | _, _, [] => do tick; return []
  | b₀, i, b :: L => do
    tick
    let same := b.r₁ = b₀.r₁ ∧ b.r₂ = b₀.r₂ ∧ b.c₁ = b₀.c₁ ∧ b.c₂ = b₀.c₂
    let i' := if same then i else i + 1
    let r ← placesT b i' L
    return (i', b) :: r

/-- The last place. -/
def rLastT : ℤ → List (ℤ × Box) → Steps ℤ
  | i, [] => do tick; return i
  | _, x :: L => do tick; rLastT x.1 L

def rFillT : Table Box → List (ℤ × Box) → Steps (Table Box)
  | T, [] => do tick; return T
  | T, x :: L => do
    tick
    let T' ← T.put x.1 x.2
    rFillT T' L

/-- Lazy sums and flags. -/
structure Sums where
  V : Vec
  F : Vec

/-- **One comparison on the node `x … y` of the tree.** -/
def descendT (T : Table Box) (t : BoxTest) : ℕ → ℤ → ℤ → Sums → Steps Sums
  | 0, _, _, s => do tick; return s
  | d + 1, x, y, s => do
    tick
    let a ← T.get x
    let b ← T.get y
    match a, b with
    | some a, some b => do
      let o ← t ⟨a.r₁, b.r₂, a.c₁, b.c₂⟩
      match o with
      | some c =>
        let V ← s.V.add zeroCold x y c
        return ⟨V, s.F⟩
      | none =>
        if x = y then
          let F ← s.F.set zeroCold x x 1
          return ⟨s.V, F⟩
        else
          let s' ← descendT T t d x ((x + y) / 2) s
          descendT T t d ((x + y) / 2 + 1) y s'
    | _, _ => return s

/-- All comparisons, one after the other, from the root `0 … M`. -/
def allT (T : Table Box) (d : ℕ) (M : ℤ) : List BoxTest → Sums → Steps Sums
  | [], s => do tick; return s
  | t :: ts, s => do
    tick
    let s' ← descendT T t d 0 M s
    allT T d M ts s'

def outT (s : Sums) : List (ℤ × Box) → Steps (List (Option ℤ))
  | [] => do tick; return []
  | x :: L => do
    tick
    let f ← s.F.get zeroCold x.1
    let v ← s.V.get zeroCold x.1
    let r ← outT s L
    return (if f = 0 then some v else none) :: r

/-- The sum of the comparisons on a list of boxes. -/
def sumT (ts : List BoxTest) (L : List Box) : Steps (List (Option ℤ)) := do
  match L with
  | [] => return []
  | b :: L => do
    let I ← placesT b 0 (b :: L)
    let M ← rLastT 0 I
    let T₀ ← Table.start 0 M
    let T ← rFillT T₀ I
    let V ← Vec.start 0 M
    let F ← Vec.start 0 M
    let q ← K3.wide M.toNat
    let s ← allT T (q.1 + 1) M ts ⟨V, F⟩
    outT s I

/-- **The screen of the sum of a list of comparisons.** -/
def sumScreen (ts : List BoxTest) : Screen where
  points L := do
    let B ← mapL (fun x : ℤ × ℤ => (⟨x.1, x.1, x.2, x.2⟩ : Box)) L
    let r ← sumT ts B
    mapL (fun o : Option ℤ => o.getD 0) r
  test L := sumT ts L

end RangeLIS.Curve
