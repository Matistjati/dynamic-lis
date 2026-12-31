import RangeLIS.PaperText.KSizeKit
import RangeLIS.PaperText.HLeafSize
import RangeLIS.PaperText.IText

/-!
# What the size theorem needs from the structures for all inputs

`SizedRoutes`, `SizedLeaves`: the numbers inside of the structures `innerT` of a small piece, in the routes and in the leaves.  Both have the library's conditions `Aged`, `Legs`, `Near`, `Slim`, since the types of the states are those of the library.
Both are proved for `innerT` in `LSizeInside.lean` (`sizedRoutes`, `sizedLeaves`, `goal`).  From these two, `LSmall.lean` proves the size theorems of the whole program, `text_stored_small_all` and `text_stored_small_events_all`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open RangeLIS.BelowHalf.Piece (Aged Near)
open RangeLIS.BelowHalf.Odds (gridN)

/-- The numbers of a small piece in a leaf after `k` events: the library's list for `innerK` (`innerSized`, `HLeafSize.lean`). -/
def LeafW (env : Env) (q : Piece.Spot) (k : ℕ) (s : Piece.Inst ShortI LegI) (g : Piece.Geo ShortI LegI) : Prop := Near (2 * leafH env.n + 2) s ∧ g.Slim (2 * leafH env.n + 2) ∧ Aged (leafH env.n) q.n k s g

/-- For the routes: as `innerK_sized` (`KSizeKit.lean`). -/
def SizedRoutes (K : Piece.Inner ShortI LegI) : Prop := ∀ (env : Env) (m : ℕ), InnerSized K (Legs env.n) (Aged (gridN env.n) (gridN env.n)) env m

/-- For the leaves: as `innerSized` (`HLeafSize.lean`). -/
def SizedLeaves (K : Piece.Inner ShortI LegI) : Prop := ∀ env : Env, env.X ≤ leafH env.n → PieceSized (pieceT K) env (LeafW env)

theorem sizedRoutes_lib : SizedRoutes Piece.innerK := innerK_sized

/-- Builds and events of `pieceT` are those of `pieceOps`. -/
theorem sizedLeaves_lib : SizedLeaves Piece.innerK := fun _ h => ⟨(innerSized h).build, (innerSized h).more, (innerSized h).edit⟩

/-- What has to be proved for the structures `innerT`; it is, in `LSizeInside.lean`. -/
def Goal : Prop := SizedRoutes innerT ∧ SizedLeaves innerT

end RangeLIS.PaperText.Below.All
