import RangeLIS.Short.AdvanceDefs

/-!
# Short proof: the program of lem:advance, and the kit (definitions only)

The table text → programs is in `AdvanceDefs.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.BelowHalf (Dual.Roots)
open RangeLIS.BelowHalf.Store (Vec)

/-! ### Changing the cells of one term -/

/-- The scores to read and the screen of their change: `b = false`, the scores change now; `b = true`, they have changed. -/
def Side.mode (s : Side) (b : Bool) : Entry × Screen := if b then (s.new, calmScreen) else (s.old, s.diff)

/-- One name in one layer: the first maximum, then the second one with the change of the first as a change of the weights. -/
def moveLayerT (b : Bool) (i : ℤ) (ws : List (Bool × ℤ × ℤ)) (l : LayerView) (R : LRec) : Steps LRec :=
  if l.ps.size = 0 then do tick; return R else do
    let r ← R.one.renewT i (l.fst.mode b).1 (l.fst.mode b).2 ws
    let us ← unitsT l.ps.size 0 r.2
    let r' ← R.two.renewT i (l.snd.mode b).1 (l.snd.mode b).2 us
    return ⟨r.1, r'.1, R.lo, R.hi⟩

def layersT (b : Bool) (i : ℤ) (ws : List (Bool × ℤ × ℤ)) : List LayerView → List LRec → Steps (List LRec)
  | l :: ls, R :: Rs => do
    tick
    let R' ← moveLayerT b i ws l R
    let r ← layersT b i ws ls Rs
    return R' :: r
  | _, _ => do tick; return []

/-- One name in one term. -/
def recT (b : Bool) (i : ℤ) (ws : List (Bool × ℤ × ℤ)) (τ : TermView) (r : TRec) : Steps TRec :=
  match τ.body, r with
  | .ord a, .ord K => do
    let r ← K.renewT i (a.mode b).1 (a.mode b).2 ws
    return .ord r.1
  | .high ls, .high Rs => do
    let Rs' ← layersT b i ws ls Rs
    return .high Rs'
  | _, r => return r

namespace ASt
variable (s : ASt)

/-- The list `js` of terms of the group `f`: each record is changed by `m`. -/
def eachT (G : GView) (f : ℕ) (m : TermView → TRec → Steps TRec) : List ℕ → Dic TRec → Steps (Dic TRec)
  | [], T => do tick; return T
  | j :: js, T => do
    tick
    let o ← G.term j
    match o with
    | none => eachT G f m js T
    | some τ => do
      let r ← T.getT (3 * s.d) (s.termKey f τ.box)
      match r with
      | none => eachT G f m js T
      | some r => do
        let r' ← m τ r
        let T' ← T.putT r' (3 * s.d) (s.termKey f τ.box)
        eachT G f m js T'

/-- **The scores of the marked terms change**, for the name `i`. -/
def marksT (G : GView) (f : ℕ) (i : ℤ) (T : Dic TRec) : Steps (Dic TRec) := do
  let M ← G.marked
  s.eachT G f (recT false i []) M T

/-- A jump by `c` behind the site `x`: the weights of the sites `x + 1 … X₁` change, if `x` is a site, too. -/
def jumpT (i x c : ℤ) (τ : TermView) (r : TRec) : Steps TRec :=
  if τ.box.X₀ ≤ x ∧ x < τ.box.X₁ then do
    let ws ← replicateL c.natAbs (decide (0 < c), x + 1, τ.box.X₁)
    recT true i ws τ r
  else return r

/-- **The weights change**, one jump of `ΔF^{f-1}_i` after the other. -/
def jumpsT (G : GView) (f : ℕ) (i : ℤ) : List Piece → Dic TRec → Steps (Dic TRec)
  | r :: r' :: P, T => do
    tick
    let js ← G.sites r.2.1
    let T ← if r'.2.2 = r.2.2 then pure T else s.eachT G f (jumpT i r.2.1 (r'.2.2 - r.2.2)) js T
    jumpsT G f i (r' :: P) T
  | _, T => do tick; return T

/-- The store of a profile; a new one if it has never changed. -/
def vecT : Option Vec → Steps Vec
  | some v => return v
  | none => Vec.start s.I.d s.I.e

/-- The changes of the profile at the cut `f` go into the store. -/
def gainT (f : ℕ) (i : ℤ) (P : List Piece) (V : Dic Vec) : Steps (Dic Vec) := do
  let o ← V.getT (2 * s.d) (s.rowKey f i)
  let v ← s.vecT o
  let v ← addRunsT zeroCold 1 v P
  V.putT v (2 * s.d) (s.rowKey f i)

end ASt

/-! ### One name -/

/-- The pieces of the change of the row `i` on `lo … hi`, in front of `acc`, by an exact test. -/
def rowRunsT (t : BoxTest) (i : ℤ) : ℕ → ℤ → ℤ → List Piece → Steps (List Piece)
  | 0, lo, hi, acc => do
    tick
    let o ← t ⟨i, i, lo, hi⟩
    return (lo, hi, o.getD 0) :: acc
  | e + 1, lo, hi, acc => do
    tick
    let o ← t ⟨i, i, lo, hi⟩
    match o with
    | some c => return (lo, hi, c) :: acc
    | none => do
      let r ← rowRunsT t i e ((lo + hi) / 2 + 1) hi acc
      rowRunsT t i e lo ((lo + hi) / 2) r

/-- A program for lem:group-intervals. -/
abbrev Intervals := Station AVer → List Quest → Steps (List (List Piece))

namespace ASt
variable (s : ASt)

/-- What the group `f` is asked. -/
def station (n k : ℕ) (X : Parts) (f : ℕ) : Station AVer := ⟨n, s.C, s.I.d, s.I.e, s.desk X.group, X.group f, f, k⟩

/-- **One name `i` through the groups `f, f + 1, …`**, `m` of them.  `P`: the change of its profile at the cut `f - 1`, if it has one.  The desk is the old one all the time; `V`, `T` are the new stores. -/
def groupsT (gi : Intervals) (n k : ℕ) (X : Parts) (i : ℤ) : (m f : ℕ) → Option (List Piece) → Dic Vec → Dic TRec → Steps (Option (List Piece) × Dic Vec × Dic TRec)
  | 0, _, P, V, T => do tick; return (P, V, T)
  | m + 1, f, none, V, T => do
    tick
    if s.C.fst f ≤ i then do
      let P ← rowRunsT (X.enter f).flat i s.d s.I.d s.I.e []
      let V ← s.gainT f i P V
      groupsT gi n k X i m (f + 1) (some P) V T
    else groupsT gi n k X i m (f + 1) none V T
  | m + 1, f, some P, V, T => do
    tick
    let R ← gi (s.station n k X f) [⟨i, s.I.d, s.I.e, none, none, P⟩]
    let T ← s.marksT (X.group f) f i T
    let T ← s.jumpsT (X.group f) f i P T
    let V ← s.gainT f i (R.headD []) V
    groupsT gi n k X i m (f + 1) (some (R.headD [])) V T

end ASt

/-- The pieces with a change, as signed rectangles in the row `i`, in front of `acc`. -/
def rectsOfT (i : ℤ) : List Piece → List Rect → Steps (List Rect)
  | [], acc => do tick; return acc
  | r :: P, acc => do
    tick
    let R ← rectsOfT i P acc
    if r.2.2 = 0 then return R else return ((⟨i, i, r.1, r.2.1⟩, r.2.2) : Rect) :: R

namespace ASt
variable (s : ASt)

/-- The names `i, i + 1, …`, `m` of them; `rs`: the changes of the last profiles. -/
def namesT (gi : Intervals) (n k : ℕ) (X : Parts) : (m : ℕ) → (i : ℤ) → Dic Vec → Dic TRec → List Rect → Steps (Dic Vec × Dic TRec × List Rect)
  | 0, _, V, T, rs => do tick; return (V, T, rs)
  | m + 1, i, V, T, rs => do
    tick
    let r ← s.groupsT gi n k X i s.C.t 1 none V T
    let rs ← rectsOfT i (r.1.getD []) rs
    namesT gi n k X m (i + 1) r.2.1 r.2.2 rs

/-! ### The rest -/

/-- (D3) of a layer, for the new legs. -/
def colsNewT (t : Pass.Term) (l : LayerView) (R : LRec) : Steps LRec :=
  if l.ps.size = 0 then do tick; return R else do
    let E ← colsT t l.ps.size l.fst.new l.snd.new
    return { R with lo := E.1, hi := E.2 }

def colsAllT (t : Pass.Term) : List LayerView → List LRec → Steps (List LRec)
  | l :: ls, R :: Rs => do
    tick
    let R' ← colsNewT t l R
    let r ← colsAllT t ls Rs
    return R' :: r
  | _, _ => do tick; return []

def edgeRecT (τ : TermView) (r : TRec) : Steps TRec :=
  match τ.body, r with
  | .high ls, .high Rs => do
    let Rs' ← colsAllT τ.box ls Rs
    return .high Rs'
  | _, r => return r

/-- The marked layers of the groups `f, …`, `m` of them, if a name passes the group. -/
def edgesT (X : Parts) : (m f : ℕ) → Dic TRec → Steps (Dic TRec)
  | 0, _, T => do tick; return T
  | m + 1, f, T => if s.C.i₁ < s.C.fst (f - 1) then do tick; edgesT X m (f + 1) T else do
    tick
    let M ← (X.group f).marked
    let T' ← s.eachT (X.group f) f edgeRecT M T
    edgesT X m (f + 1) T'

/-- **lem:advance**: with the old views, the finished helpers and the number `k` of events. -/
def advance (gi : Intervals) (n : ℕ) (X : Parts) (k : ℕ) : Steps ASt := do
  let i₀ := s.C.fst s.C.t
  let T ← s.edgesT X s.C.t 1 s.terms
  let r ← s.namesT gi n k X (s.C.i₁ + 1 - i₀).toNat i₀ s.gain T []
  let A ← rectsT i₀ s.C.i₁ s.I.d s.I.e r.2.2
  let s' : ASt := { s with gain := r.1, terms := r.2.1, last := idleLast }
  let s₀ : ASt := { s with last := idleLast }
  return { s' with last := ⟨s₀.prof s.C.t, s'.prof s.C.t, sumScreen [A.testT], A.testT⟩ }

end ASt

/-! ### The kit -/

/-- **The desk of a leg calculation**, from a program for lem:group-intervals. -/
def legKitOf (gi : Intervals) : LegKit where
  St := ASt
  τ := AVer
  desk := ASt.desk
  birth := aBirth
  cold _ s _ _ f _ τ := aCold s f τ
  advance n s _ _ X k := s.advance gi n X k
  last := ASt.last

/-- **The kit**, with the program of lem:group-intervals. -/
def legKit : LegKit := legKitOf groupIntervalsT

end RangeLIS.Short
