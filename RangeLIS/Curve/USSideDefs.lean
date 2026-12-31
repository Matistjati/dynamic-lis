import RangeLIS.Curve.RLayerDefs
import RangeLIS.Curve.OTermDefs
import RangeLIS.Curve.GDefs

/-!
# The searches of the terms, as one group offers them (definitions only)

**Paper:** `lem:joint`, `lem:layer-solvers`.

Source: P1, "a restricted solver for `f_i^u + M_v` where `v` is its own direct matrix reference"; R2, R5.  `GDefs.lean` asks for them as `Side` and `LayerS`; this file makes these from the versions that R2, R5 and O3 keep.  Theorems: `USSide.lean`, `USLayer.lean`, `USLent.lean`.

* **Own versions**: a restricted oracle with the switches of R2, `ownSide`; for a layer a `LayerSolver`, `ownLayer`.
* **Lent versions** (the artificial names of an opening): `Low.Ver`, one name for each version, `lentSide`, `lentLayer`.

**Normalization** ("subtracting the value at the first usable site"): every version belongs to the weights `f_i(x) - f_i(x₀)`, `x₀` the first site of the term; so a change that is uniform on the term needs no new version.  The readers here get the family `f` itself and add the scalar `f_i(x₀)` at the reading.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.BelowHalf.Store (Vec Table)
open RangeLIS.BelowHalf.Dual (Roots)

/-- The weights of a term, zero at its first site. -/
def rooted (x₀ : ℤ) (f : Mat) : Mat := fun i x => f i x - f i x₀

def rootedT (x₀ : ℤ) (f : Entry) : Entry := fun i x => do
  let u ← f i x
  let v ← f i x₀
  return u - v

/-! ### Own versions -/

/-- **R2 for many names**: the oracle `C` of the birth, the switches `J`; `f` reads the family, `a` the matrix at the reference; `Q` is the change since the reference. -/
def ownSide (C : Pick) (X : Slab) (f a : Entry) (J : Sw) (Q : Screen) : One.Side (Vec × Sw) where
  ask i q s t := jointAskT C X f a J i q s t
  line i s t q q' := lineSolver C X f a J i s t q q'
  start _ s t _ _ := lineStart s t
  change := Q

/-- A version of a live maximum of a layer: the name, its scalar, the roots. -/
abbrev LiveVer := ℤ × ℤ × Roots

/-- **R4, the live maxima of all names.** -/
def ownLive (K : Birth) (c : Entry) : Solver LiveVer where
  ask s j := do
    let r ← (live (K.base s.1) c).ask s.2.2 j
    return (r.1 + s.2.1, r.2)
  shift s up v v' := do
    let R ← (live (K.base s.1) c).shift s.2.2 up v v'
    return (s.1, s.2.1, R)

/-- The version of the name `i`; `R₀` if there is none. -/
def ownVerT (K : Birth) (s : LayerSolver) (f : Entry) (R₀ : Roots) (i : ℤ) : Steps LiveVer := do
  let u ← f i K.X.x₀
  let R ← s.L.get i
  return (i, u, R.getD R₀)

/-- **R5, one layer** with the number `m`: `Qa`, `Qc` are the changes of the two legs since the reference. -/
def ownLayer (m : ℕ) (K : Birth) (s : LayerSolver) (f a c : Entry) (R₀ : Roots) (Qa Qc : Screen) : One.LayerS LiveVer (Vec × Sw) :=
  ⟨m, K.X.p₀, K.X.p₁, ownSide K.pick K.X f a s.J Qa, ownLive K c, ownVerT K s f R₀, Qc⟩

/-! ### Lent versions -/

/-- **One version for each name.**  `V i`: the version of the name `i` with the weights `f_i(x) - f_i(x₀)`; `a`: the matrix at the opening on the slab `X`, which has one name. -/
def lentSide (X : Slab) (V : ℤ → Steps (Vec × Sw)) (f a : Entry) (Q : Screen) : One.Side (Vec × Sw) where
  ask i q s t := do
    let W ← V i
    let u ← f i X.x₀
    let r ← Low.oneAskT a X W q s t
    return (r.1 + u, r.2)
  line i s t q q' := lineSolver (fun _ q s t => do
    let W ← V i
    let r ← Low.oneAskT a X W q s t
    return r.2) X (fun _ x => f i x) a .nil 0 s t q q'
  start _ s t _ _ := lineStart s t
  change := Q

/-- A version of the second product of a lent layer: its scalar and the version. -/
abbrev LentVer := ℤ × Low.Layered.Two

def lentLive (T : Low.Layered) : Solver LentVer where
  ask s j := do
    let r ← T.twoSolver.ask s.2 j
    return (r.1 + s.1, r.2)
  shift s up v v' := do
    let R ← T.twoSolver.shift s.2 up v v'
    return (s.1, R)

def lentVerT (T : Low.Layered) (V : ℤ → Steps Low.Ver) (f : Entry) (i : ℤ) : Steps LentVer := do
  let u ← f i T.x₀
  let s ← V i
  let t ← T.twoStart s
  return (u, t)

/-- **One layer from an opening.** -/
def lentLayer (m : ℕ) (T : Low.Layered) (V : ℤ → Steps Low.Ver) (f : Entry) (Qa Qc : Screen) : One.LayerS LentVer (Vec × Sw) :=
  ⟨m, T.p₀, T.p₁, lentSide T.slab (fun i => do let s ← V i; return s.one) f T.a Qa, lentLive T, lentVerT T V f, Qc⟩

end RangeLIS.Curve
