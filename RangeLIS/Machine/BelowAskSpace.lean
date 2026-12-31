import RangeLIS.Machine.BelowFinal
import RangeLIS.Machine.BlocksClaims
import RangeLIS.BelowHalf.SizeClosed
import RangeLIS.BelowHalf.SizeLayersRun

/-!
# A query of the n^(4/9) structure fits into words (1): what is assumed about the numbers and the readers

The condition of a query is taken apart by layers. In every layer, positions (sites, marks, terminals, names) are at most `Y`, values are at most `V`, and `Space σ Y V` says that both have room.
No condition on the arguments of a matrix is needed: its readers are safe for all of them.

* `Space`: the room.
* `Doms`, `Eyes`: the domains of the index of a piece (`CubeBlock`), and: all readings of the index `G` of one term are safe and at most `V`.
* `SrcSafe`: the readers of a selector (weights, first site, matrix, first argument) are safe at sites up to `Y + 2`.
* `ColdSafe`: the same for the four initial functions of a maximum; `EventSafe`: for one change.

These are definitions. For the pieces of the program they are proved from `BelowSafe.Place` (`BelowAskLeaf.lean`, `BelowSafeTicket.lean`, `BelowSpaceOf.lean`), and `BelowSpaceTest.lean` has `Place` on a real machine; for one maximum with its numbers on a machine of 1024 bits see `BelowSafeDualTest.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask

open RangeLIS RangeLIS.BelowHalf
open BlocksSafe (Far Top far_top)

variable {σ : Setting}

/-- **The room**: `Y` bounds the positions, `V` the values. The numbers of the terms of a piece are at most `6 Y ^ 3 + 1`. -/
structure Space (σ : Setting) (Y V : ℤ) : Prop where
  one : 1 ≤ Y
  le : 2 * Y + 10 ≤ V
  cube : 6 * Y ^ 3 + 2 ^ 10 ≤ Far σ
  val : 2 ^ 10 * V + 2 ^ 20 ≤ Far σ

/-- The nine domains of the operations of an index: short (build, read, event), then legs (build, both reads, event); the first of each group is for the frame. -/
structure Doms (σs σl : Type) where
  s0 : Piece.Spot → Prop
  s1 : Piece.Spot → DynLIS.CubeOuter.Win → List WaveLIS.Point → Prop
  s2 : Piece.Spot → σs → ℤ → ℤ → Prop
  s3 : Piece.Spot → σs → WaveLIS.Point → Bool → Prop
  l0 : Piece.Spot → Prop
  l1 : Piece.Spot → DynLIS.CubeOuter.Win → List WaveLIS.Point → List WaveLIS.Point → Prop
  l2 : Piece.Spot → σl → ℕ → ℤ → Prop
  l3 : Piece.Spot → σl → ℕ → ℤ → Prop
  l4 : Piece.Spot → σl → WaveLIS.Point → Bool → Prop

section Eyes

variable {σs σl : Type}

/-- **Readings of the index of one term**: safe, and at most `V`. -/
structure Eyes (σ : Setting) (K : Piece.Inner σs σl) (q : Piece.Spot) (D : Doms σs σl) (V : ℤ) (G : Piece.TermGeo σs σl) : Prop where
  s : ∀ z x, C.RangeLIS.BelowHalf.Piece.TermGeo.eyeS.Safe σ σs σl K q G z x D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4
  a : ∀ k z p, C.RangeLIS.BelowHalf.Piece.TermGeo.eyeA.Safe σ σs σl K q G k z p D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4
  b : ∀ k p x, |p| ≤ Far σ → C.RangeLIS.BelowHalf.Piece.TermGeo.eyeB.Safe σ σs σl K q G k p x D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4
  sn : ∀ z x, |(G.eyeS K q z x).val| ≤ V
  an : ∀ k z p, |(G.eyeA K q k z p).val| ≤ V
  bn : ∀ k p x, |(G.eyeB K q k p x).val| ≤ V

/-- **The indices of a piece**: those of the installation and the present ones. -/
structure Views (σ : Setting) (K : Piece.Inner σs σl) (q : Piece.Spot) (D : Doms σs σl) (V : ℤ) (s : Piece.Inst σs σl) (g : Piece.Geo σs σl) : Prop where
  birth : ∀ (i : ℤ) B, (s.birth.get i).val = some B → Eyes σ K q D V B.2
  geo : ∀ (i : ℤ) G, (g.get i).val = some G → Eyes σ K q D V G

end Eyes

/-- **The readers of a selector**, for names up to `Y` and sites up to `Y + 2`. -/
structure SrcSafe (Y : ℤ) (d0 : ℤ → ℤ → Prop) (d1 : ℤ → Prop) (d2 : ℤ → ℤ → Prop) (d3 : ℤ → Prop) : Prop where
  F : ∀ i z, |i| ≤ Y → |z| ≤ Y + 2 → d0 i z
  low : ∀ i, |i| ≤ Y → d1 i
  M : ∀ z x, |z| ≤ Y + 2 → d2 z x
  adm : ∀ z, |z| ≤ Y + 2 → d3 z

/-- **The initial functions of a maximum**: `b` weights, `G` maxima, `u` witnesses, `z` gaps. -/
structure ColdSafe (Y : ℤ) (d0 d1 : ℤ → Prop) (d2 : ℤ → ℤ → Prop) (d3 : ℤ → Prop) (d4 : ℤ → ℤ → Prop) (d5 : ℤ → Prop) (d6 : ℤ → ℤ → Prop) (d7 : ℤ → Prop) (d8 : ℤ → ℤ → Prop) : Prop where
  adm : ∀ z, |z| ≤ Y + 2 → d0 z
  b : ∀ z, |z| ≤ Y + 2 → d1 z
  b' : ∀ l h, d2 l h
  G : ∀ x, d3 x
  G' : ∀ l h, d4 l h
  u : ∀ z, |z| ≤ Y + 2 → d5 z
  u' : ∀ l h, d6 l h
  z : ∀ z, |z| ≤ Y + 2 → d7 z
  z' : ∀ l h, |l| ≤ Y + 2 → |h| ≤ Y + 2 → d8 l h

/-- **One change of a maximum**: its readers are safe, and its numbers are at most `V`. Without `hullN`, `Dual.edit` is not always safe (`BelowSafeDualFalse.lean`). -/
structure EventSafe (Y V : ℤ) (E : Dual.Event) (e0 e1 : ℤ → Prop) (e2 : ℤ → ℤ → Prop) : Prop where
  rows : ∀ z, |z| ≤ Y + 2 → e0 z
  cols : ∀ x, e1 x
  hull : ∀ l h, |l| ≤ Y + 2 → |h| ≤ Y + 2 → e2 l h
  rowsN : ∀ z, |(E.rows z).val.1| ≤ V ∧ |(E.rows z).val.2| ≤ V
  colsN : ∀ x, |(E.cols x).val.2| ≤ V
  wt : ∀ w, E.wt = some w → |w.1| ≤ V ∧ |w.2| ≤ V
  hullN : ∀ l h, |l| ≤ Y + 2 → |h| ≤ Y + 2 → |(E.hull l h).val.1| ≤ V + 1 ∧ |(E.hull l h).val.2| ≤ V + 1

/-- The numbers of a maximum over the sites `lo … hi`. -/
structure BaseIn (Y : ℤ) (B : Dual.Base) : Prop where
  lo : |B.lo| ≤ Y
  hi : |B.hi| ≤ Y
  x0 : |B.x0| ≤ Y
  x1 : |B.x1| ≤ Y

/-- A selector with its readers: numbers and safety. -/
structure SelOk (Y W M₀ : ℤ) (S : Sel.Src) (B : Sel.Frame) (T : Sel.Tree) (d0 : ℤ → ℤ → Prop) (d1 : ℤ → Prop) (d2 : ℤ → ℤ → Prop) (d3 : ℤ → Prop) : Prop where
  small : S.Small W M₀ Y
  frame : B.In Y S
  tree : T.In (Y + 2)
  thin : T.Thin (2 * Y + 3)
  safe : SrcSafe Y d0 d1 d2 d3

end RangeLIS.Machine.Below.Ask
