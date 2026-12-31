import RangeLIS.BelowHalf.LeafTermGood
import RangeLIS.BelowHalf.RouteShelf

/-!
# A leaf of the outer partition as in the text: one small piece, and its points in a search tree by slots (programs only)

a section of an earlier version of the text, paragraph *Leaves*: "Let the leaf have the interval `[α,β]`. It gets one small piece without inputs, for the slab of all slots and the heights `[α,β]`. Its points are also kept in a search tree by slots. …
After every `S` events in it we build the piece again from this tree, in `Õ(S²)` time. A query is read as in `lem:piece` (f), in `Õ(S)` time."

The program `leafT O` works with any small piece `O` (`PieceOps`), so with every one that has the contract `PieceGood`, that is `lem:piece`.  The search tree is the one of the routes (`Shelf`: a balanced tree over the slots, changed by copying a path).
It takes the place of `leafTerms`, whose points come from a log of changes.  The contract `TermGood` is proved in `HLeafGood.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below
open RangeLIS.Steps
open WaveLIS (Point)
open RangeLIS.BelowHalf.Route (Shelf)
open RangeLIS.BelowHalf.Piece (Spot PieceOps)
open RangeLIS.BelowHalf.Frame (Env TermOps leafSpot noInk)

variable {ι γ τ ν : Type}

/-- A leaf.  `q`: the slab, the heights and the size `S` of its piece; `s`: what the piece has fixed at its birth; `g`: its present state; `pts`: "its points … in a search tree by slots"; `age`: the events since the piece was built. -/
structure LeafStT (ι γ : Type) where
  q : Spot
  s : ι
  g : γ
  pts : Shelf
  age : ℕ

/-- An event in the leaf: "changes the tree … and is prepared"; the ticket is not used.  "After every `S` events in it we build the piece again from this tree." -/
def leafEventT (O : PieceOps ι γ τ ν) (x : LeafStT ι γ) (c : Point) (up : Bool) : Steps (LeafStT ι γ) := do
  tick
  let P ← x.pts.put c up
  if x.age + 1 < x.q.T then
    let r ← O.edit x.q x.s x.g c up
    return ⟨x.q, x.s, r.1, P, x.age + 1⟩
  else
    let Z ← P.list
    let r ← O.build x.q (noInk x.q) Z
    return ⟨x.q, r.1, r.2, P, 0⟩

/-- "A query is read as in `lem:piece` (f)." -/
def leafAskT (O : PieceOps ι γ τ ν) (x : LeafStT ι γ) (i j : ℤ) : Steps ℤ := do
  tick
  O.raw x.q x.s x.g i j

/-- "It gets one small piece without inputs, for the slab of all slots and the heights `[α,β]`. Its points are also kept in a search tree by slots." -/
def leafStartT (O : PieceOps ι γ τ ν) (q : Spot) (Z : List Point) : Steps (LeafStT ι γ) := do
  tick
  let r ← O.build q (noInk q) Z
  let P ← Shelf.fill q.x₀ q.x₁ Z
  return ⟨q, r.1, r.2, P, 0⟩

/-- **The leaves of the text.** -/
def leafT (O : PieceOps ι γ τ ν) : TermOps where
  State := LeafStT ι γ
  build env e := leafStartT O (leafSpot env e.term) e.pts
  edit _ x c up := leafEventT O x c up
  ask _ x i j := leafAskT O x i j

end RangeLIS.PaperText.Below
