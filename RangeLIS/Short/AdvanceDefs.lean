import RangeLIS.Short.AdvanceCell
import RangeLIS.Short.ClaimsDesk
import RangeLIS.Short.LegRectsScores

/-!
# Short proof: the programs of `LegKit` (definitions only)

**Paper:** the desk of a leg calculation; `lem:static-scores` at the birth, `lem:cold-desk`, `lem:advance`.

| text | here |
|---|---|
| "The initial values of the store are the static scores of the birth" | `ASt.born c i z`: score from the source `i` to `(c, z)`; for lem:fixed of the transfer |
| "we write it as `≲ 1+k` changes … into the store of this profile" | `ASt.gain`: a store for each name and cut that has ever changed; `ASt.prof` |
| "the live maxima of the terms that stay" | `ASt.terms`: for each term, by group, first site and first end, its cells (`TRec`) |
| "For each source `i` alone we follow `ΔF^f_i` on the whole range from its first cut on, by lem:group-intervals with one interval and without neighbours" | `groupsT`; the program for lem:group-intervals is the parameter `gi` |
| the change at the first cut: "helpers … for the starting legs" | `rowRunsT`, by halving with the exact test of the finished helper |
| "something changes for name `i` only if the term is marked or if `ΔF^{f-1}_i` jumps inside of `Ξ`" | `marksT` (scores change, weights stay), then `jumpsT` (weights change, one jump after the other); so no term has to be recognised a second time |
| "In a high term it renews the first live maximum of each layer and returns `Δw_i` by runs … With this change of the weights … it renews the second one" | `moveLayerT` |
| "For each marked layer we build the two structures of lem:one-column again" | `edgesT` |
| "At the last cut the changes of all `p` sources are `≲ p(1+k)` signed rectangles. Lemma signed prepares them" | `rectsOfT`, `lastSide` |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.BelowHalf (Dual.Base Dual.Roots)
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.BelowHalf.Sel (Tree Two Frame Frame2 shortSrc legSrc)
open RangeLIS.Curve.Ind (Place)
open DynLIS.CubeBlock.K3 (wide)
open OldRow (Old)

/-- Versions: the roots of the four stores, and the missing constant. -/
abbrev AVer := Dual.Roots × ℤ

/-! ### The state -/

/-- One layer: the two live maxima, and (D3). -/
structure LRec where
  one : Cel
  two : Cel
  lo : ℤ → ℤ → ℤ → Steps (ℤ × ℤ)
  hi : ℤ → ℤ → ℤ → Steps (ℤ × ℤ)

/-- One term. -/
inductive TRec
  | ord (K : Cel)
  | high (Rs : List LRec)

/-- **The state of the desk.**  `p = 2 ^ d` is more than all numbers of names, heights and cuts. -/
structure ASt where
  C : CalcData
  I : Ind.Place
  d : ℕ
  p : ℕ
  born : (c i z : ℤ) → Steps ℤ
  gain : Dic Vec
  terms : Dic TRec
  last : Side

namespace ASt
variable (s : ASt)

/-- The number of the name `i` at the cut `f`. -/
def rowKey (f : ℕ) (i : ℤ) : ℕ := f * s.p + (i - s.C.fst s.C.t).toNat
/-- The number of the term in the group `f` with the first site `x` and the first end `z`. -/
def termKey (f : ℕ) (t : Pass.Term) : ℕ := (f * s.p + (t.X₀ - s.I.d).toNat) * s.p + (t.C₀ - s.I.d).toNat

/-- **The profiles at the date of the last save.** -/
def prof (f : ℕ) : Entry := fun i z => do
  let u ← s.born (s.C.cut f) i z
  let o ← s.gain.getT (2 * s.d) (s.rowKey f i)
  match o with
  | none => return u
  | some v => do
    let w ← v.get zeroCold z
    return u + w

/-- The same, minus the value at `X₀`. -/
def norm (f : ℕ) (X₀ : ℤ) : Entry := fun i x => do
  let a ← s.prof f i x
  let b ← s.prof f i X₀
  return a - b

def getTerm (f : ℕ) (t : Pass.Term) : Steps (Option TRec) := s.terms.getT (3 * s.d) (s.termKey f t)

end ASt

/-! ### The desk -/

/-- A version that is never seen. -/
def noVer : AVer := (⟨(Vec.start 0 0).val, (Vec.start 0 0).val, (Vec.start 0 0).val, (Vec.start 0 0).val⟩, 0)

def noCol : ℤ → ℤ → ℤ → Steps (ℤ × ℤ) := fun _ _ _ => return (0, 0)

/-- The weights of the second live maximum: the first one is asked. -/
def firstMaxT (E : Old AVer) : Entry := fun i p => do
  let v ← E.start i
  let r ← (E.live i).ask v p
  return r.1

/-- The first live maximum of a layer. -/
def LRec.siteOld (R : LRec) (l : LayerView) (X₀ : ℤ) (F : Entry) : Old AVer := R.one.old X₀ F l.fst.old F
/-- The second one. -/
def LRec.pivotOld (R : LRec) (l : LayerView) (X₀ : ℤ) (F : Entry) : Old AVer := R.two.old X₀ F l.snd.old (firstMaxT (R.siteOld l X₀ F))

namespace ASt
variable (s : ASt)

/-- The term `j` of the group `f`, as the view has it now and as it is stored. -/
def findT (G : GView) (f j : ℕ) : Steps (Option (TermView × TRec)) := do
  let o ← G.term j
  match o with
  | none => return none
  | some τ => do
    let r ← s.getTerm f τ.box
    return r.map fun r => (τ, r)

/-- The layer `q`. -/
def layT (G : GView) (f j q : ℕ) : Steps (Option (Pass.Term × LayerView × LRec)) := do
  let o ← s.findT G f j
  match o with
  | some (τ, .high Rs) => match τ.body with
    | .high ls => do
      let l ← dropL q ls
      let R ← dropL q Rs
      match l, R with
      | l :: _, R :: _ => return some (τ.box, l, R)
      | _, _ => return none
    | .ord _ => return none
  | _ => return none

/-- **The desk**: `G` are the present views. -/
def desk (G : ℕ → GView) : Desk AVer where
  prof := s.prof
  live f j := lateOld noVer do
    let o ← s.findT (G f) f j
    match o with
    | some (τ, .ord K) => match τ.body with
      | .ord a => return some (K.old τ.box.X₀ (s.prof (f - 1)) a.old (s.prof (f - 1)))
      | .high _ => return none
    | _ => return none
  site f j q := lateOld noVer do
    let o ← s.layT (G f) f j q
    match o with
    | some (t, l, R) => return some (R.siteOld l t.X₀ (s.prof (f - 1)))
    | none => return none
  pivot f j q := lateOld noVer do
    let o ← s.layT (G f) f j q
    match o with
    | some (t, l, R) => return some (R.pivotOld l t.X₀ (s.prof (f - 1)))
    | none => return none
  edge f j q last x u v := do
    let o ← s.layT (G f) f j q
    match o with
    | some (_, _, R) => if last then R.hi x u v else R.lo x u v
    | none => return (0, 0)

end ASt

/-! ### The birth -/

/-- The static scores of the sources, extended. -/
def bornLegT (I : Ind.Place) (Om : ℤ) (Z src : List PaperText.Below.Pt) (i₀ : ℤ) : Steps ((c i z : ℤ) → Steps ℤ) := do
  let R ← LegRects.scoresT Z src I.a I.b I.d I.e
  let A ← toArrayL src
  return fun c i z =>
    let v := A.getD (i - i₀).toNat (0, 0)
    if v.2 ≤ z then LegRects.legRead R A.size I.a c I.d i₀ i z else return -Om * (v.2 - z)

/-- The static scores of the transfer, extended. -/
def bornTransT (Om : ℤ) (Z : List PaperText.Below.Pt) : Steps ((c i z : ℤ) → Steps ℤ) := do
  let A ← transferT Z
  return fun c x z => if x ≤ z then A.readT x c z else return -Om * (x - z)

def idleLast : Side := ⟨fun _ _ => return 0, fun _ _ => return 0, calmScreen, fun _ => return some 0⟩

/-- **The birth**: no term is prepared. -/
def aBirth (n : ℕ) (trans : Bool) (C : CalcData) (I : Ind.Place) (Z src : List PaperText.Below.Pt) (i₀ : ℤ) : Steps ASt := do
  let q ← wide (n + 1)
  let b ← if trans then bornTransT (Om n) Z else bornLegT I (Om n) Z src i₀
  return ⟨C, I, q.1, (2 * q.2).toNat, b, .nil, .nil, idleLast⟩

/-! ### New terms -/

/-- The live maxima of an ordinary term, all names; `f`: the normalised profiles, `a` the scores. -/
def coldCelT (d : ℕ) (t : Pass.Term) (i₀ i₁ : ℤ) (rows : List ℤ) (f a : Entry) : Steps Cel := do
  let es ← edgesOf rows
  let S := shortSrc f (fun _ => return t.X₀) a t.C₀
  let B : Frame := ⟨i₀, i₁, t.X₀, t.X₁, t.C₁⟩
  let T ← Tree.build S B es
  let pick := steepPickT (fun i z s s' => T.read S B i z s s') (fun z => return z) f a
  return ⟨i₀, d, fun i => soloBase (pick i) (f i) a t.X₀ t.X₁ t.C₀ t.C₁, .nil⟩

/-- The two structures of lem:one-column of a layer. -/
def colsT (t : Pass.Term) (W : ℤ) (a c : Entry) : Steps ((ℤ → ℤ → ℤ → Steps (ℤ × ℤ)) × (ℤ → ℤ → ℤ → Steps (ℤ × ℤ))) := do
  let U ← buildCol a (fun p => c p t.C₀) t.X₀ t.X₁ 1 W t.C₀
  let V ← buildCol a (fun p => c p t.C₁) t.X₀ t.X₁ 1 W t.C₁
  return (pickCol a (fun p => c p t.C₀) t.X₀ t.X₁ 1 W t.C₀ U, pickCol a (fun p => c p t.C₁) t.X₀ t.X₁ 1 W t.C₁ V)

/-- The live maxima of one layer. -/
def coldLRecT (d : ℕ) (t : Pass.Term) (i₀ i₁ : ℤ) (es : List ℤ) (f : Entry) (l : LayerView) : Steps LRec := do
  tick
  let W : ℤ := l.ps.size
  let a := l.fst.old
  let c := l.snd.old
  if W < 1 then return ⟨⟨i₀, d, fun i => soloBase (fun _ _ _ => return (0, 0)) (f i) a 0 0 0 0, .nil⟩, ⟨i₀, d, fun i => soloBase (fun _ _ _ => return (0, 0)) (f i) a 0 0 0 0, .nil⟩, noCol, noCol⟩
  else do
    let h : ℤ → Steps ℤ := fun p => return (l.mk' p).2
    let S := legSrc f (fun _ => return t.X₀) a c h 1 W t.C₀
    let B : Frame2 := ⟨i₀, i₁, t.X₀, t.X₁, 1, W, t.C₁⟩
    let T ← Two.build S B es
    let pick := steepPickT (fun i p s s' => T.one.read S.src1 B.one i p s s') h f a
    let w := coldFirstT pick t f a
    let E ← colsT t W a c
    return ⟨⟨i₀, d, fun i => soloBase (pick i) (f i) a t.X₀ t.X₁ 1 W, .nil⟩,
      ⟨i₀, d, fun i => soloBase (pivotPickT (fun j q q' => T.two.read (S.src2 B T.one) B.two i j q q') h (w i) c) (w i) c 1 W t.C₀ t.C₁, .nil⟩, E.1, E.2⟩

/-- The cells of the term `τ` of the group `f`. -/
def coldRecT (s : ASt) (f : ℕ) (τ : TermView) : Steps TRec :=
  match τ.body with
  | .ord a => do
    let K ← coldCelT s.d τ.box (s.C.fst (f - 1)) s.C.i₁ τ.rows (s.norm (f - 1) τ.box.X₀) a.old
    return .ord K
  | .high ls => do
    let es ← edgesOf τ.rows
    let Rs ← traverseL (coldLRecT s.d τ.box (s.C.fst (f - 1)) s.C.i₁ es (s.norm (f - 1) τ.box.X₀)) ls
    return .high Rs

/-- **lem:cold-desk** for the term `τ` of the group `f`.  A group that no name passes needs nothing. -/
def aCold (s : ASt) (f : ℕ) (τ : TermView) : Steps ASt := if s.C.i₁ < s.C.fst (f - 1) then do tick; return s else do
  let r ← coldRecT s f τ
  let T ← s.terms.putT r (3 * s.d) (s.termKey f τ.box)
  return { s with terms := T }

end RangeLIS.Short
