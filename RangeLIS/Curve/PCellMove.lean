import RangeLIS.Curve.PCellBirth

/-!
# D4, one high cell: events, adoptions, private captures, retirement (definitions only)

**Paper:** `lem:high-step`.

| text | here |
|---|---|
| D6, "In a subsequent event update physical children before their parent" | `Flank.hitT`: the groups of the roles over the slot (`Nest.atT`), then the logs |
| "A single physical event updates a bounded number of these groups per layer, irrespective of how many paths share them" | one call `A.act … (.event v)` for each such role |
| D4, "Every `H` events of the cell, move the actual profiles from the preceding adoption to this date" | `eventT`: `age + 1 = H` |
| "Use the incident group's unchanged frozen family until **all** new profiles are available" | `Flank.movesT` reads the old flank only; the groups are told afterwards (`exposesT`) |
| "update the affected group solvers on the new ordered inputs" | `(.expose L)` with the changes `L` at the entrance of the role; every group starts a new period, also with `L = []` |
| "Install the resulting signed interval changes … by persistent range additions" | `addsT` |
| "At the final cut retain both direct leg profiles and the per-pivot changes. Use R1 on each leg … and T2's extra edge trees" | `Ver.V`, `Ver.index`, `treesT` |
| (30), "A private capture inside the period performs just the calculations for all sources from the preceding adoption … without altering any standing state" | `grabT`: readers, no new state |
| D4, "T3 at retirement uses static scores with the old vertices" | `closeT` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.BelowHalf.Route (Shelf)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Little (Log)

variable {A : Maker}

/-! ### An event at the groups -/

/-- The event `v` at the groups of these roles. -/
def Flank.hitsT (F : Flank A) (D : ℕ) (v : Ev) : List Role → Table (Kid A) → Steps (Table (Kid A))
  | [], K => do tick; return K
  | r :: R, K => do
    tick
    let k ← K.get r.id
    match k with
    | none => F.hitsT D v R K
    | some k => do
      let s ← A.act (F.lend r) k.st D (.event v)
      let K' ← K.put r.id ⟨r, s⟩
      F.hitsT D v R K'

/-- One event on the span, in the orientation of the flank. -/
def Flank.hitT (F : Flank A) (b D : ℕ) (v : Ev) : Steps (Flank A) := do
  let R ← F.net.atT b v.c.1
  let K ← F.hitsT D v R F.kids
  let E ← F.evs.push D v.c.1
  return { F with kids := K, evs := E }

/-! ### An adoption -/

/-- The changes `W`, one list for each cut from number `k` on, on top of those since the birth. -/
def addsT (P : Array Stripe) : ℕ → List (List Piece) → Steps (List Stripe)
  | _, [] => do tick; return []
  | k, L :: W => do
    tick
    match P[k]? with
    | none => return []
    | some X => do
      let Y ← X.addAllT 1 L
      let r ← addsT P (k + 1) W
      return Y :: r

/-- **All sources of the leg, one after the other**: from the adoption date `π` to the date `D`.  Returned: the new profiles, and for each name its changes at every cut. -/
def Flank.movesT (F : Flank A) (b π D : ℕ) : List ℤ → Table (Array Stripe) → Steps (Table (Array Stripe) × List (ℤ × List (List Piece)))
  | [], T => do tick; return (T, [])
  | i :: I, T => do
    tick
    let W ← F.passT b π D i
    let o ← T.get i
    let l ← addsT (o.getD #[]) 0 W
    let P ← toArrayL l
    let T' ← T.put i P
    let r ← F.movesT b π D I T'
    return (r.1, (i, W) :: r.2)

/-- The pieces with a change, on `c₀ … c₁`. -/
def usedT (c₀ c₁ : ℤ) (P : List Piece) : Steps (List Piece) := do
  let L ← filterL (fun p : Piece => decide (p.2.2 ≠ 0 ∧ p.1 ≤ c₁ ∧ c₀ ≤ p.2.1)) P
  mapL (fun p : Piece => (max p.1 c₀, min p.2.1 c₁, p.2.2)) L

/-- The last list. -/
def endT : List Piece → List (List Piece) → Steps (List Piece)
  | P, [] => do tick; return P
  | _, Q :: L => do tick; endT Q L

/-- The changes at the last cut on the exits in use, written by `f` in the coordinates of the cell. -/
def Flank.finalT (F : Flank A) (f : ℤ → Piece → Shift) : List (ℤ × List (List Piece)) → Steps (List Shift)
  | [] => do tick; return []
  | x :: X => do
    tick
    let P ← endT [] x.2
    let Q ← usedT F.c₀ F.c₁ P
    let l ← mapL (f x.1) Q
    let r ← F.finalT f X
    appendL l r

/-- The runs `P` of a change as jumps: for each run that begins with another value than `v` the suffix from its start to `e`, with the difference.  "It supplies only `O(H)` unit intervals". -/
def stepsT (e i : ℤ) : ℤ → List Piece → Steps (List Shift)
  | _, [] => do tick; return []
  | v, p :: P => do
    tick
    let r ← stepsT e i p.2.2 P
    if p.2.2 = v then return r else return (i, p.1, e, p.2.2 - v) :: r

/-- The changes of one name at the entrances of its roles, each in front of the list of the role. -/
def sendT (e i : ℤ) : List Role → List (List Piece) → Table (List Shift) → Steps (Table (List Shift))
  | r :: R, P :: W, T => do
    tick
    let l ← stepsT e i 0 P
    let o ← T.get r.id
    let o' ← appendL l (o.getD [])
    let T' ← T.put r.id o'
    sendT e i R W T'
  | _, _, T => do tick; return T

/-- For each role the changes of its next family, the lowest name first. -/
def Flank.sendsT (F : Flank A) : List (ℤ × List (List Piece)) → Table (List Shift) → Steps (Table (List Shift))
  | [], T => do tick; return T
  | x :: X, T => do
    tick
    let T' ← F.sendsT X T
    sendT F.J.e x.1 (F.way x.1).roles x.2 T'

/-- **"then expose its new family"**: every group starts a new period at the date `D`. -/
def Flank.exposesT (F : Flank A) (D : ℕ) (S : Table (List Shift)) : List Role → Table (Kid A) → Steps (Table (Kid A))
  | [], K => do tick; return K
  | r :: R, K => do
    tick
    let k ← K.get r.id
    let l ← S.get r.id
    match k with
    | none => F.exposesT D S R K
    | some k => do
      let s ← A.act (F.lend r) k.st D (.expose (l.getD []))
      let K' ← K.put r.id ⟨r, s⟩
      F.exposesT D S R K'

/-- The date of the last adoption until `t`. -/
def Flank.sinceT (F : Flank A) (t : ℕ) : Steps ℕ := do
  let i ← F.log.find t
  let v ← F.log.get i
  return (v.map Prod.fst).getD 0

/-- **One adoption of one leg** at the date `D`; `f`, `ix`: the changes and their R1 index in the coordinates of the cell. -/
def Flank.adoptT (F : Flank A) (b D : ℕ) (f : ℤ → Piece → Shift) (ix : List Shift → Steps RectIndex) : Steps (Flank A) := do
  let v ← F.log.top
  match v with
  | none => return F
  | some v => do
    let π ← F.sinceT D
    let I ← F.namesT
    let M ← F.movesT b π D I v.prof
    let V ← F.finalT f M.2
    let X ← ix V
    let L ← F.log.push D ⟨M.1, V, some X⟩
    let F' : Flank A := { F with log := L }
    let R ← rolesT F.net []
    let S₀ ← Table.start F.kids.lo F.kids.hi
    let S ← F.sendsT M.2 S₀
    let K ← F'.exposesT D S R F.kids
    return { F' with kids := K }

namespace Layer

variable (L : Layer A) (fx : Fix) (z : Box)

def hitT (D : ℕ) (v : Ev) : Steps (Layer A) := do
  let one ← L.one.hitT fx.b D (v.turn fx.sd.X fx.sd.n)
  let two ← L.two.hitT fx.b D v
  return { L with one := one, two := two }

/-- **One adoption of a layer**: both legs, their indices, the edge trees. -/
def adoptT (D : ℕ) : Steps (Layer A) := do
  let one ← L.one.adoptT fx.b D (fun i P => (-i, fx.sd.n - P.2.1, fx.sd.n - P.1, P.2.2)) fun V => do
    let R ← Little.rectsA V
    rectsT z.r₁ z.r₂ 0 L.lay.last R
  let two ← L.two.adoptT fx.b D (fun i P => (i, P)) fun V => do
    let R ← Little.rectsC V
    rectsT 0 L.lay.last z.c₁ z.c₂ R
  let L' : Layer A := { L with one := one, two := two }
  let v ← treesT z L.lay (L'.readA fx D) (L'.readC fx D)
  let T ← L.trees.push D v
  return { L' with trees := T }

/-- The changes of both legs in the last version. -/
def turnedT : Steps (List Shift × List Shift) := do
  let a ← L.one.log.top
  let c ← L.two.log.top
  return ((a.map Ver.V).getD [], (c.map Ver.V).getD [])

end Layer

/-! ### The cell -/

/-- **One event on the span**: the groups, the points, the clock; then a due adoption. -/
def eventT (D : ℕ) (v : Ev) (c : Cell A) : Steps (Cell A) := do
  let L ← traverseL (fun l => l.hitT c.fx D v) c.lays
  let s ← c.pts.top
  let s' ← match s with
    | none => Shelf.fill c.fx.I.a c.fx.I.b []
    | some s => s.put v.c v.ins
  let P ← c.pts.push D s'
  let c' : Cell A := { c with lays := L, pts := P }
  if c.age + 1 < c.H then return { c' with age := c.age + 1, turned := none }
  else do
    let L' ← traverseL (fun l => l.adoptT c.fx c.dom D) L
    let V ← traverseL (fun l => l.turnedT) L'
    return { c' with lays := L', age := 0, turned := some V }

/-- The points of the span at the date `t`. -/
def ptsT (c : Cell A) (t : ℕ) : Steps (List Point) := do
  let s ← c.pts.at_ t
  match s with
  | none => return []
  | some s => s.list

/-- **The retirement** at the date `D`: the solvers of T3 for the present points and the old pivots. -/
def closeT (D : ℕ) (c : Cell A) : Steps (Cell A) := do
  let Z ← ptsT c D
  let F ← traverseL (fun l : Layer A => do
    let P ← mapL id l.lay.ps.toList
    fixedT c.fx.I.a c.fx.I.b c.dom.r₁ c.dom.c₂ c.dom.r₁ c.dom.r₂ c.dom.c₁ c.dom.c₂ Z P) c.lays
  return { c with fin := F }

/-! ### Private direct work -/

/-- The changes at the last cut from `π` to `t`, one function for each name. -/
def Flank.catchT (F : Flank A) (b π t : ℕ) : List ℤ → Table Stripe → Steps (Table Stripe)
  | [], T => do tick; return T
  | i :: I, T => do
    tick
    let W ← F.passT b π t i
    let P ← endT [] W
    let X₀ ← Stripe.zeroT F.J.d F.J.e
    let X ← X₀.addAllT 1 P
    let T' ← T.put i X
    F.catchT b π t I T'

/-- **The leg at any date `t`**, on names × exits: the passages from the preceding adoption. -/
def Flank.grabT (F : Flank A) (b t : ℕ) : Steps Entry := do
  let π ← F.sinceT t
  let I ← F.namesT
  let T₀ ← Table.start F.n₀ F.n₁
  let T ← F.catchT b π t I T₀
  return fun i x => do
    let u ← F.scoreT π F.J.b i x
    let X ← T.get i
    match X with
    | none => return u
    | some X => do
      let w ← X.getT x
      return u + w

/-- **(30), the private capture of one layer**: both legs, extended. -/
def Layer.grabT (L : Layer A) (fx : Fix) (t : ℕ) : Steps (Entry × Entry) := do
  let a ← L.one.grabT fx.b t
  let c ← L.two.grabT fx.b t
  return (extA (fun x p => a (-p) (fx.sd.n - x)) L.lay.htT (slope fx), extC c L.lay.htT (slope fx))

end RangeLIS.Curve.Ind.Tall
