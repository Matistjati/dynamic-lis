import RangeLIS.Curve.BTriDefs
import RangeLIS.Curve.ESelDefs

/-!
# E3, first change: the selector of E2 on the small high cells of the exterior — the programs (definitions only)

**Paper:** `lem:right`, `lem:pick`.

Source: E2 and E3: "On an exterior small triangle use E2."  Statements: `ERightStatements.lean`.

The small triangle itself is that of B4 (`Tri` of `BTriDefs.lean`): its programs run unchanged.  Beside it each high cell gets one selector for each layer.

| text | here |
|---|---|
| "the current leg scores" of E2, "as in B4" | `legsOf`: the readers of the version of B4, not extended |
| "the two sets of changing intervals per pivot at a geometry event, as in B4" | `spreadT`: the lists `VA`, `VC` of the version (`LayVer`), one interval for each pivot |
| "Take `D = ⌈Λ/S⌉`" | `Fast.D`; `Λ` by the ranks of B2 (`layersS`) |
| "existing divider `max X < μ ≤ min Z`" | `μ = min Z` |
| the selector starts with the generation | `fastBuildT` is a part of the birth, `quickBuildT` |
| "Rebuild on every `D`-th incident event" | `fastEventT`, after the event of B4 on the same cell |
| a question at any date of the life | `Fast.nearT`: the versions of the legs and of the selector as of that date |

At a retirement nothing is done: the next generation gets its own selectors.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Few

open Steps WaveLIS
open RangeLIS.BelowHalf (layersS incidentS)
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.Curve.Little
open RangeLIS.Curve.Rates (Geo Legs Selector buildT eventT)

variable {σs σl : Type}

/-! ### One layer -/

/-- The numbers of a layer; its pivots are `1 … r`. -/
def geoOf (t : BelowHalf.Term) (l : Lay) : Geo := ⟨t.l, t.h, t.v, t.w, t.v, l.ps.size⟩

/-- The readers of one version of the legs. -/
def legsOf (K : Kit σs σl) (q : Site) (l : Lay) (st : σl) : Legs where
  h k := l.htT (k - 1)
  A x k := (K.legs q.spot).readF st (k - 1).toNat x
  C k j := (K.legs q.spot).readB st (k - 1).toNat j

/-- One interval for each of the `n` pivots from number `p` on, out of the changes of a leg in the order of the pivots; `(1, 0)`: no change. -/
def spreadT : ℕ → ℤ → List Shift → Steps (List (ℤ × ℤ))
  | 0, _, _ => do tick; return []
  | n + 1, p, [] => do
    tick
    let r ← spreadT n (p + 1) []
    return (1, 0) :: r
  | n + 1, p, v :: V => do
    tick
    if v.1 = p then
      let r ← spreadT n (p + 1) V
      return (v.2.1, v.2.2.1) :: r
    else
      let r ← spreadT n (p + 1) (v :: V)
      return (1, 0) :: r

/-! ### One high cell -/

/-- The selectors of a high cell through its life: one version for the birth and one for each event on the span, each with one selector for each layer. -/
structure Fast where
  D : ℕ
  log : Log (List Selector)

def startsT (K : Kit σs σl) (q : Site) (t : BelowHalf.Term) (D : ℕ) : List Lay → List (LayVer σl) → Steps (List Selector)
  | l :: B, v :: V => do
    tick
    let s ← buildT D (legsOf K q l v.st) (geoOf t l)
    let r ← startsT K q t D B V
    return s :: r
  | _, _ => do tick; return []

/-- **The birth**, for the cell `c` that has just been built from `e`. -/
def fastBuildT (K : Kit σs σl) (q : Site) (s₀ : ℕ) (e : Item) (c : High σl) : Steps Fast := do
  let r ← layersS q.M q.ws e.pts
  let D := (r.1 + q.S - 1) / q.S
  let v ← c.log.top
  let l ← startsT K q e.term D c.lays (v.getD [])
  let L ← Log.start q.n s₀ l
  return ⟨D, L⟩

def turnsT (K : Kit σs σl) (q : Site) (t : BelowHalf.Term) (D : ℕ) : List Lay → List (LayVer σl) → List Selector → Steps (List Selector)
  | l :: B, v :: V, s :: S => do
    tick
    let a ← spreadT l.ps.size 0 v.VA
    let c ← spreadT l.ps.size 0 v.VC
    let s' ← eventT D (legsOf K q l v.st) (geoOf t l) s a c
    let r ← turnsT K q t D B V S
    return s' :: r
  | _, _, _ => do tick; return []

/-- **One event on the span**; `c`: the cell after it, `s`: the date after it. -/
def fastEventT (K : Kit σs σl) (q : Site) (s : ℕ) (c : High σl) (E : Fast) : Steps Fast := do
  let v ← c.log.top
  let u ← E.log.top
  match u with
  | none => return E
  | some u => do
    let u' ← turnsT K q c.t E.D c.lays (v.getD []) u
    let L ← E.log.push s u'
    return ⟨E.D, L⟩

/-- **The question to layer `γ` at the date `s`**: the largest sum over its eligible pivots. -/
def Fast.nearT (K : Kit σs σl) (q : Site) (c : High σl) (E : Fast) (s γ : ℕ) (x j : ℤ) : Steps (Option ℤ) := do
  let l ← c.layT γ
  let v ← c.log.at_ s
  let u ← E.log.at_ s
  let v ← nthT (v.getD []) γ
  let u ← nthT (u.getD []) γ
  match l, v, u with
  | some l, some v, some u => u.askT E.D (legsOf K q l v.st) (geoOf c.t l) x j
  | _, _, _ => return none

/-! ### One small triangle -/

/-- A small triangle of the exterior: that of B4, and the selectors of its high cells by the numbers of the terms. -/
structure Quad (σs σl : Type) where
  tri : Tri σs σl
  fast : Table Fast

def fastsT (K : Kit σs σl) (q : Site) (s₀ : ℕ) (C : Table (Little.Cell σs σl)) : List Item → Table Fast → Steps (Table Fast)
  | [], T => do tick; return T
  | e :: es, T => do
    tick
    let c ← C.get e.id
    match c with
    | some (.high c) => do
      let E ← fastBuildT K q s₀ e c
      let T' ← T.put e.id E
      fastsT K q s₀ C es T'
    | _ => fastsT K q s₀ C es T

/-- The selectors of a new triangle. -/
def addT (K : Kit σs σl) (q : Site) (s₀ : ℕ) (D : Tri σs σl) : Steps (Table Fast) := do
  let es ← itemsT D.part []
  let T ← Table.start D.cells.lo D.cells.hi
  fastsT K q s₀ D.cells es T

/-- **The birth of a small triangle of the exterior.** -/
def quadBuildT (K : Kit σs σl) (q : Site) (s₀ : ℕ) (Z : List Point) : Steps (Quad σs σl) := do
  let D ← triBuildT K q s₀ Z
  let F ← addT K q s₀ D
  return ⟨D, F⟩

def fastsEventT (K : Kit σs σl) (q : Site) (s : ℕ) (C : Table (Little.Cell σs σl)) : List Item → Table Fast → Steps (Table Fast)
  | [], T => do tick; return T
  | e :: es, T => do
    tick
    let c ← C.get e.id
    let E ← T.get e.id
    match c, E with
    | some (.high c), some E => do
      let E' ← fastEventT K q s c E
      let T' ← T.put e.id E'
      fastsEventT K q s C es T'
    | _, _ => fastsEventT K q s C es T

/-- The selectors after an event; `D`: the triangle after it. -/
def moveT (K : Kit σs σl) (q : Site) (s : ℕ) (z : Point) (D : Tri σs σl) (F : Table Fast) : Steps (Table Fast) := do
  let es ← incidentS z.2 D.part
  fastsEventT K q s D.cells es F

/-- **One event.** -/
def quadEventT (K : Kit σs σl) (q : Site) (s : ℕ) (up : Bool) (z : Point) (D : Quad σs σl) : Steps (Quad σs σl) := do
  let D' ← triEventT K q s up z D.tri
  let F ← moveT K q s z D' D.fast
  return ⟨D', F⟩

/-- `n` numbers from `γ` on. -/
def numsT : ℕ → ℕ → Steps (List ℕ)
  | 0, _ => do tick; return []
  | n + 1, γ => do
    tick
    let r ← numsT n (γ + 1)
    return γ :: r

/-- The layers of a high term: `Door.layers`. -/
def Quad.layersT (D : Quad σs σl) (e : Item) : Steps (List ℕ) := do
  let c ← D.tri.cells.get e.id
  match c with
  | some (.high c) => do
    let n ← lenL c.lays
    numsT n 0
  | _ => return []

/-- **One layer of a high term at one pair at the date `s`**: `Door.near`. -/
def Quad.nearT (K : Kit σs σl) (q : Site) (D : Quad σs σl) (e : Item) (s γ : ℕ) (x j : ℤ) : Steps (Option ℤ) := do
  let c ← D.tri.cells.get e.id
  let E ← D.fast.get e.id
  match c, E with
  | some (.high c), some E => E.nearT K q c s γ x j
  | _, _ => return none

end RangeLIS.Curve.Few
