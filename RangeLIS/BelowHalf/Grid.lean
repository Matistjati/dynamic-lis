module

public import RangeLIS.Corridor.Spec
public import DynLIS.Cube.WaveGrid

/-!
# Range LIS with both operations below `√n`, part 1: the doubled grid and phases (definitions only)

Statements: `GridWord.lean` (what a score has to do with the array), `GridTurn.lean` (reflection, boxes, order), `GridPhase.lean`
(one point more or less).

**The grid.** A sorted file has slots, some of them empty. An occupied slot holds an index of the array. Slot number `k` (from 0) with
index `p` is the point `(2 k + 2, 2 p + 2)`. With `S` slots and `n` indices, vertices are `(x, y)` with `0 ≤ x ≤ 2 S`, `0 ≤ y ≤ 2 n`. All
coordinates of points are even. `WaveLIS.score Z u v` is the greatest length of a chain of points of `Z` in `(u.1, v.1] × (u.2, v.2]`.

**Order.** If the occupied slots hold all indices in the order of the keys `(A[p], −p)` (`Holds`), an increasing subsequence of `A` is
the same as a chain of points: equal values stand in decreasing order of their indices.

**A phase** erases or fills one point. Between two phases the file need not hold all indices, but it always is `Proper`: no index
twice, no index outside of the array. `Legal` says that every phase of a list can be done when it is its turn.

**Reflection.** `turnV`, `turnP`: rotation by half a turn takes even vertices to even vertices, but even points to odd points.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open WaveLIS (Point score interior)

/-! ### Slots, points, words -/

/-- What index is in each slot. -/
abbrev Slots := List (Option ℕ)

/-- The indices in the file, in the order of the slots. -/
def owners (f : Slots) : List ℕ := f.filterMap id

/-- The points of the slots, the first of which has number `k`. -/
def pointsFrom : ℕ → Slots → List Point
  | _, [] => []
  | k, none :: f => pointsFrom (k + 1) f
  | k, some p :: f => (2 * (k : ℤ) + 2, 2 * (p : ℤ) + 2) :: pointsFrom (k + 1) f

/-- **The grid of a file.** -/
def gridOf (f : Slots) : List Point := pointsFrom 0 f

/-- The last column of vertices. -/
def wide (f : Slots) : ℤ := 2 * (f.length : ℤ)

/-- The word of a file, in the vocabulary of `RangeLIS/Corridor/Spec.lean`: heights `p + 1`. -/
def wordIn (f : Slots) : Corridor.Word := (owners f).map (· + 1)

/-- The length `H(i, j)` in the strip of columns `(a, b]`. -/
def strip (Z : List Point) (a b i j : ℤ) : ℤ := score Z (a, i) (b, j)

/-! ### Files that hold an array -/

/-- The key of the index `p` is less than that of `q`: by value, equal values by decreasing index. -/
def KeyLt (A : List ℤ) (p q : ℕ) : Prop := A.getD p 0 < A.getD q 0 ∨ (A.getD p 0 = A.getD q 0 ∧ q < p)

instance (A : List ℤ) (p q : ℕ) : Decidable (KeyLt A p q) := inferInstanceAs (Decidable (_ ∨ _))

/-- No index twice, and no index outside of the array. -/
def Proper (n : ℕ) (f : Slots) : Prop := (owners f).Nodup ∧ ∀ p ∈ owners f, p < n

instance (n : ℕ) (f : Slots) : Decidable (Proper n f) := inferInstanceAs (Decidable (_ ∧ _))

/-- The file holds all indices of `A`, sorted by key. -/
def Holds (A : List ℤ) (f : Slots) : Prop := (owners f).Perm (List.range A.length) ∧ (owners f).Pairwise (KeyLt A)

instance (A : List ℤ) (f : Slots) : Decidable (Holds A f) := inferInstanceAs (Decidable (_ ∧ _))

/-! ### Phases -/

/-- One point is erased (`fill = false`) or filled in: slot (from 0) and index. -/
structure Phase where
  slot : ℕ
  idx : ℕ
  fill : Bool
deriving DecidableEq, Repr

/-- The point of a phase. -/
def Phase.head (z : Phase) : Point := (2 * (z.slot : ℤ) + 2, 2 * (z.idx : ℤ) + 2)

/-- The slots after a phase. -/
def Phase.act (f : Slots) (z : Phase) : Slots := f.set z.slot (if z.fill then some z.idx else none)

/-- The phase can be done: the point is there, or its slot is empty and its index is nowhere in the file. -/
def Phase.Ok (n : ℕ) (f : Slots) (z : Phase) : Prop :=
  if z.fill then f[z.slot]? = some none ∧ z.idx < n ∧ z.idx ∉ owners f else f[z.slot]? = some (some z.idx)

instance (n : ℕ) (f : Slots) (z : Phase) : Decidable (z.Ok n f) := by unfold Phase.Ok; infer_instance

/-- The slots after a list of phases. -/
def after (f : Slots) (zs : List Phase) : Slots := zs.foldl Phase.act f

/-- Every phase can be done when it is its turn. -/
def Legal (n : ℕ) : Slots → List Phase → Prop
  | _, [] => True
  | f, z :: zs => z.Ok n f ∧ Legal n (Phase.act f z) zs

instance decLegal (n : ℕ) : ∀ (f : Slots) (zs : List Phase), Decidable (Legal n f zs)
  | _, [] => isTrue trivial
  | f, z :: zs => @instDecidableAnd _ _ _ (decLegal n (Phase.act f z) zs)

/-- Of the two states of a phase, the one without the point, and the one with it. -/
def Phase.low (f : Slots) (z : Phase) : Slots := if z.fill then f else Phase.act f z

def Phase.high (f : Slots) (z : Phase) : Slots := if z.fill then Phase.act f z else f

/-! ### Reflection and boxes -/

/-- Rotation of a vertex of the grid with last vertex `(X, Y)`. -/
def turnV (X Y : ℤ) (u : Point) : Point := (X - u.1, Y - u.2)

/-- Rotation of a point. -/
def turnP (X Y : ℤ) (z : Point) : Point := (X + 1 - z.1, Y + 1 - z.2)

/-- The points of the rotated grid, in the order of their columns. -/
def turn (X Y : ℤ) (Z : List Point) : List Point := (Z.map (turnP X Y)).reverse

/-- The points in the half-open box `(u, v]`. -/
def boxOf (u v : Point) (Z : List Point) : List Point := Z.filter (interior u v)

end RangeLIS.BelowHalf
