import RangeLIS.Curve.RBatch
import RangeLIS.Curve.SProgLists

/-!
# S5: when a list is too long to pass through the factors (definitions only)

**Paper:** `lem:compress`, `lem:patch-list`.

"Suppose on `b` ordered boxes the two-date comparison above costs `≲ 1 + d b + P` with at most `C` flags for **any** length … Then one can screen an arbitrary list … for `≲ 1 + b + d (1 + C) + P` (9).
Build a balanced binary tree on list indices.  Test surviving hulls in batches by depth, starting at the root.  A success supplies its constant to every element of the sublist.  On failure subdivide.  At a final singleton use the box operation itself or get the exact point."

* `forksT`: one depth: the hulls of all sublists in one call.
* `finishT`: "retesting them together at the end": the boxes without a constant in one call; a point gets its value, so it is never flagged.
* `packT`, `unpackT`: equal neighbours are one member with a multiplicity.  (Only points can be repeated in an ordered list.)  Then the number of members, and so the depth of the tree, is bounded by the axes and not by the length of the list.

`thinScreen Q e` is again a `Screen`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps

/-! ### Repeated boxes -/

/-- A box and how many times it stands there. -/
abbrev Pack := Box × ℕ

def Box.same (a b : Box) : Bool := decide (a.r₁ = b.r₁ ∧ a.r₂ = b.r₂ ∧ a.c₁ = b.c₁ ∧ a.c₂ = b.c₂)

/-- The box is one point. -/
def Box.isPoint (b : Box) : Bool := decide (b.r₁ = b.r₂ ∧ b.c₁ = b.c₂)

def packT : List Box → Steps (List Pack)
  | [] => do tick; return []
  | b :: L => do
    tick
    let R ← packT L
    match R with
    | [] => return [(b, 1)]
    | x :: R' => if b.same x.1 then return (b, x.2 + 1) :: R' else return (b, 1) :: x :: R'

def unpackT : List (Pack × Option ℤ) → Steps (List (Option ℤ))
  | [] => do tick; return []
  | x :: L => do
    tick
    let R ← unpackT L
    let a ← replicateL x.1.2 x.2
    appendL a R

/-! ### The tree -/

/-- A sublist with its length. -/
structure Bunch where
  items : List Pack
  len : ℕ

/-- The last member. -/
def lastT (x : Pack) : List Pack → Steps Pack
  | [] => do tick; return x
  | y :: L => do tick; lastT y L

/-- The hull: from the first corner of the first box to the last corner of the last one. -/
def hullT (t : Bunch) : Steps Box :=
  match t.items with
  | [] => do tick; return ⟨0, 0, 0, 0⟩
  | x :: L => do
    let y ← lastT x L
    return ⟨x.1.r₁, y.1.r₂, x.1.c₁, y.1.c₂⟩

/-- "A success supplies its constant to every element of the sublist.  On failure subdivide." -/
def forkT (t : Bunch) (o : Option ℤ) : Steps (Turn Bunch (List (Pack × Option ℤ)) Unit) :=
  if o.isSome ∨ t.len ≤ 1 then do
    let r ← mapL (fun x => (x, o)) t.items
    return .done r
  else do
    let a ← takeL (t.len / 2) t.items
    let b ← dropL (t.len / 2) t.items
    return .split ⟨a, t.len / 2⟩ ⟨b, t.len - t.len / 2⟩ ()

def forksT : List Bunch → List (Option ℤ) → Steps (List (Turn Bunch (List (Pack × Option ℤ)) Unit))
  | t :: L, o :: O => do
    tick
    let x ← forkT t o
    let R ← forksT L O
    return x :: R
  | _, _ => do tick; return []

/-- One depth. -/
def depthT (Q : Screen) (L : List Bunch) : Steps (List (Turn Bunch (List (Pack × Option ℤ)) Unit)) := do
  let H ← traverseL hullT L
  let O ← Q.test H
  forksT L O

/-! ### The final batch -/

/-- The new answers, in order, at the members that have none. -/
def fillT : List (Pack × Option ℤ) → List (Option ℤ) → Steps (List (Pack × Option ℤ))
  | [], _ => do tick; return []
  | (x, some c) :: A, R => do
    tick
    let r ← fillT A R
    return (x, some c) :: r
  | (x, none) :: A, o :: R => do
    tick
    let r ← fillT A R
    return (x, o) :: r
  | (_, none) :: _, [] => do tick; return []

def finishT (Q : Screen) (A : List (Pack × Option ℤ)) : Steps (List (Pack × Option ℤ)) := do
  let P ← filterL (fun x => x.2.isNone) A
  let B ← mapL (fun x => x.1.1) P
  let T ← Q.test B
  let Z ← mapL (fun b : Box => (b.r₁, b.c₁)) B
  let V ← Q.points Z
  let U ← zipT (fun (b : Box) v => if b.isPoint then some v else none) B V
  let R ← zipT (fun (u t : Option ℤ) => if u.isSome then u else t) U T
  fillT A R

/-! ### The new screen -/

def thinT (Q : Screen) (e : ℕ) (L : List Box) : Steps (List (Option ℤ)) := do
  let K ← packT L
  let m ← lenL K
  if m = 0 then return []
  else
    let A ← batchT (depthT Q) (fun _ => appendL) (e + 1) [⟨K, m⟩]
    let F ← finishT Q (A.headD [])
    unpackT F

/-- **The screen for lists of any length**; there are at most `2 ^ e` different boxes in an ordered list. -/
def thinScreen (Q : Screen) (e : ℕ) : Screen where
  points L := do
    let B ← mapL (fun x : ℤ × ℤ => (⟨x.1, x.1, x.2, x.2⟩ : Box)) L
    let A ← thinT Q e B
    mapL (fun o : Option ℤ => o.getD 0) A
  test := thinT Q e

end RangeLIS.Curve
