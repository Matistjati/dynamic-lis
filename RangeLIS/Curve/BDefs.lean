import RangeLIS.Curve.BLog
import RangeLIS.Curve.SPatchDefs
import RangeLIS.Curve.TAdoptDefs
import RangeLIS.BelowHalf.PieceEditDefs

/-!
# B4, one ordinary term of a small triangle: the programs (definitions only)

**Paper:** `lem:small`, `lem:small-lists`.

Source: B4 "Immediate small triangles".  Statements: `BStatements.lean`.

| text | here |
|---|---|
| the numbers `S`, `M`, "`Q_s = ⌊S/M⌋`" | `Site`, `Site.quota`; `Site.L`: the slope of the steep extensions |
| "Leaves have at most `S` birth points and low spans have length below `2S`. For these ordinary terms use paper 2, short transfers and legs, part (a), `k = 0`" | `ordBuildT`: the short transfer of paper 2 (`K.shorts`) on the span of the term |
| "an `O(S)`-product description of each real patch. Preprocess the patch by paper 2, ends, and store it on that event" | `ordEventT`: the products, cut to the term, go into a `Mask`; the new state and the mask are one version of the log |
| "Direct reads of ordinary scores … remain available at all dates" | `Ordi.readT` |
| "S4 gives the raw screens even on histories of many changes" | `Ordi.screen`: `maskScreen` of S4 on the masks of the events between the two dates, in any order of the dates |

`K : Kit σs σl` are the imported programs of paper 2 (`innerT` of paper 2, `lem:general`), as in `BelowHalf/PieceDefs.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open RangeLIS.BelowHalf (Term Kind)
open RangeLIS.BelowHalf.Piece (Spot winOf rects rectOf)
open RangeLIS.BelowHalf.Store (Mask)

/-- The imported programs of paper 2: the short transfer of a slab, and the legs of one layer. -/
abbrev Kit := RangeLIS.BelowHalf.Piece.Inner

/-- A term of the partition with its number and the points of its span. -/
abbrev Item := RangeLIS.BelowHalf.Entry

/-- **The numbers of a small triangle**: `n` bounds all sizes, `S` is the assignment scale, `M` the number of bins of B2, `ws` the random words; the slab `(a, b]`, the labels `d … e`; `L`: the slope of the steep extensions; `η`: at most the part `1/η` of the drawn layers misses a pair (only the statements use it); `deep`, `span`: halvings that are enough for the slots and for the labels, computed once. -/
structure Site where
  n : ℕ
  S : ℕ
  M : ℕ
  ws : List ℕ
  a : ℤ
  b : ℤ
  d : ℤ
  e : ℤ
  L : ℤ
  η : ℕ
  deep : ℕ
  span : ℕ

/-- `Q_s = ⌊S/M⌋`: the life of a small triangle, and the width of a bin. -/
def Site.quota (q : Site) : ℕ := q.S / q.M

/-- The numbers as the imported programs want them; they do not look at the bins, the words and the names. -/
def Site.spot (q : Site) : Spot := ⟨q.n, q.S, 2, q.ws, q.a, q.b, q.d, q.e, 0, 0⟩

/-- What happens between two dates: nothing here, or a point comes (`true`) or goes. -/
abbrev Act := Option (Bool × Point)

variable {σs σl : Type}

/-! ### An ordinary term -/

/-- One version: the state, and the event that led to it with its mask; no mask at the birth. -/
structure OrdVer (σs : Type) where
  st : σs
  up : Bool
  cut : Option Mask

/-- A leaf or a low rectangle through its life. -/
structure Ordi (σs : Type) where
  t : Term
  log : Log (OrdVer σs)

/-- The birth at the date `s₀`. -/
def ordBuildT (K : Kit σs σl) (q : Site) (s₀ : ℕ) (e : Item) : Steps (Ordi σs) := do
  let st ← (K.shorts q.spot).build (winOf e.term 0) e.pts
  let L ← Log.start q.n s₀ ⟨st, true, none⟩
  return ⟨e.term, L⟩

/-- One event on the span; `s`: the date after it. -/
def ordEventT (K : Kit σs σl) (q : Site) (s : ℕ) (up : Bool) (z : Point) (o : Ordi σs) : Steps (Ordi σs) := do
  let v ← o.log.top
  match v with
  | none => return o
  | some v => do
    let r ← (K.shorts q.spot).event v.st z up
    let rs ← rects (fun k b => return rectOf o.t z.2 k b) 0 r.2.2
    let D ← Mask.build q.n o.t.l o.t.h o.t.v o.t.w rs
    let L ← o.log.push s ⟨r.2.1, up, some D⟩
    return ⟨o.t, L⟩

/-- The score of the pair `(x, j)` of the term at the date `s`. -/
def Ordi.readT (K : Kit σs σl) (q : Site) (o : Ordi σs) (s : ℕ) (x j : ℤ) : Steps ℤ := do
  let v ← o.log.at_ s
  match v with
  | none => return 0
  | some v => (K.shorts q.spot).read v.st x j

/-- The mask of an event as S4 takes it, from its ends in every column; `turn`: the event is undone. -/
def cutPatch (turn up : Bool) (D : Mask) : Patch where
  up := xor turn up
  lo j := do let x ← D.cols.ends j; return x.1
  hi j := do let x ← D.cols.ends j; return x.2 - 1

/-- The masks of the listed versions. -/
def patchesOfT (turn : Bool) : List (OrdVer σs) → Steps (List Patch)
  | [] => do tick; return []
  | v :: L => do
    tick
    let r ← patchesOfT turn L
    match v.cut with
    | none => return r
    | some D => return cutPatch turn v.up D :: r

/-- The masks between the dates `v` and `s`; if `s < v`, they are undone. -/
def Ordi.patchesT (o : Ordi σs) (v s : ℕ) : Steps (List Patch) := do
  let L ← o.log.between (min v s) (max v s)
  patchesOfT (decide (s < v)) L

/-- **The screen of an ordinary term**: the change of its scores from the date `v` to the date `s`. -/
def Ordi.screen (o : Ordi σs) (v s : ℕ) : Screen where
  points L := do
    let ps ← o.patchesT v s
    (maskScreen ps).points L
  test L := do
    let ps ← o.patchesT v s
    (maskScreen ps).test L

end RangeLIS.Curve.Little
