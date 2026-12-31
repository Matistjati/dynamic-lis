import RangeLIS.Curve.USKeys
import RangeLIS.Curve.USUnits
import RangeLIS.Curve.TRawDefs

/-!
# A flat term and its selector (definitions only)

**Paper:** `lem:joint`, `lem:layer-solvers`.

A flat term is one that is not a high cell: a leaf or a small crossing of a small triangle (B4, B5), or the low crossing of a large generation (D5).
R2: "For a restricted search in the finite extensions clip to physical sites first"; P1: a restricted solver "where `v` is its own direct matrix reference", for an ordinary term "the latest date with stored entries".

* `flatPickT`: the selector at the reference `v`.  A crossing (`x₁ ≤ p₀`) reads the stored entries only (`crossT`, `crossSelT` of T1); a leaf takes the points in its span as compressed rows (`buildShort`).
* `Flat`: the log of all versions of one term; `flatBirthT`, `Flat.moveT` (after an event in the span), `Flat.feedT` (a new family).
* Below the diagonal, `x > j`, the matrix is continued with the slope `ext` (`beyondT`), so that all pairs of the box exist.

The columns `p₀ … p₁` of the slab `X` are the exits `c₁ … c₂` of the term.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps WaveLIS
open RangeLIS.Curve.Little (Log)
open RangeLIS.BelowHalf.Sel (Src Frame Tree shortSrc buildShort)

/-- An own version of a flat term: the reference `v`, its slab, the restricted oracle, the switches above it, and the matrix at `v` with its steep extension. -/
structure FlatVer where
  v : ℕ
  X : Slab
  pick : Pick
  J : Sw
  a : Entry

/-- The searches of one flat term. -/
structure Flat where
  L : Log FlatVer

/-- Entries on `x ≤ j`, continued with the slope `L`. -/
def beyondT (L : ℤ) (r : Entry) : Entry := fun x j => if x ≤ j then r x j else return -L * (x - j)

/-- A selector with clips as a restricted oracle. -/
def treePick (S : Src) (B : Frame) (T : Tree) (low : ℤ → Steps ℤ) : Pick := fun i j s t => do
  let r ← T.read S B i j s t
  sitesT low i s t r

/-- **The selector**: `f` reads the weights, `low` the clips of the term, `r` the entries at the reference, `pts` the points in the span at this date. -/
def flatPickT (X : Slab) (f : Entry) (low : ℤ → Steps ℤ) (r : Entry) (pts : Steps (List Point)) : Steps Pick :=
  let B : Frame := ⟨X.i₀, X.i₁, X.x₀, X.x₁, X.p₁⟩
  if X.x₁ ≤ X.p₀ then do
    let c ← crossT r X.x₀ X.x₁ X.p₀ X.p₁
    let T ← crossSelT f low r X.i₀ X.i₁ X.x₀ X.x₁ X.p₀ X.p₁ c.1
    return treePick (crossSrc f low r X.p₀) B T low
  else do
    let Z ← pts
    let T ← buildShort (shortSrc f low r X.p₀) B Z
    return treePick (shortSrc f low r X.p₀) B T low

/-- A version with the new reference `v`. -/
def flatVerT (v : ℕ) (X : Slab) (f : Entry) (low : ℤ → Steps ℤ) (r : Entry) (pts : Steps (List Point)) (ext : ℤ) : Steps FlatVer := do
  let C ← flatPickT X f low r pts
  return ⟨v, X, C, .nil, beyondT ext r⟩

/-- **The birth** at the key `k` with the reference `v`; at most `N` later versions. -/
def flatBirthT (N k v : ℕ) (X : Slab) (f : Entry) (low : ℤ → Steps ℤ) (r : Entry) (pts : Steps (List Point)) (ext : ℤ) : Steps Flat := do
  let x ← flatVerT v X f low r pts ext
  let L ← Log.start N k x
  return ⟨L⟩

/-- **After an event in the span**, at the key `k`: a new version if the reference `last` is later than the one in use.  `r v`, `pts v`: entries and points at the date `v`. -/
def Flat.moveT (c : Flat) (k : ℕ) (last : Steps ℕ) (f : Entry) (low : ℤ → Steps ℤ) (r : ℕ → Entry) (pts : ℕ → Steps (List Point)) (ext : ℤ) : Steps Flat := do
  let x ← c.L.top
  let v ← last
  match x with
  | none => return c
  | some x => if v ≤ x.v then return c else do
    let y ← flatVerT v x.X f low (r v) (pts v) ext
    let L ← c.L.push k y
    return ⟨L⟩

/-- **A new family** at the key `k`: `V` has the changes of the weights of this term, `f` reads the new weights. -/
def Flat.feedT (c : Flat) (k : ℕ) (f : Entry) (V : List Shift) : Steps Flat := do
  let x ← c.L.top
  match x with
  | none => return c
  | some x => do
    let J ← jointSetT x.pick x.X f x.a x.J V []
    let L ← c.L.push k { x with J := J }
    return ⟨L⟩

/-- The reference in use; for statements about prices. -/
def Flat.ref (c : Flat) : ℕ := (c.L.top.val.map FlatVer.v).getD 0

end RangeLIS.Curve.Quest
