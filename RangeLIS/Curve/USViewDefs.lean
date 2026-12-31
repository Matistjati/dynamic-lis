import RangeLIS.Curve.USLent
import RangeLIS.Curve.USFlatDefs
import RangeLIS.Curve.TKitCell
import RangeLIS.Curve.CTools

/-!
# All searches for the incoming family: the programs (definitions only)

**Paper:** `lem:joint`, `lem:layer-solvers`.

P1: "For each term in use at that date have a restricted solver for `f_i^u + M_v` where `v` is its own direct matrix reference", with the two bullets on `v`.

| text | here |
|---|---|
| "For real names it is a leg adoption" (high) "or … the latest date with stored entries" (ordinary) | `Bank.layer`, `Bank.flat`: the own version as of a key, with its reference `v` |
| "For artificial names it is the opening `u` for a term already alive at `u`" | `Bank.loan π`: the versions of O3 from the opening at `π`; reference `π` |
| "and its birth for a later term" | `Bank.layer`, `Bank.flat` again; reference: the birth |
| "Its raw screen … between any dates within the term" | `legScreen l l.A v t` (T2), `T.across C v t` |

`viewT` is the field `view` of `NameTool`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.BelowHalf.Dual (Roots)
open RangeLIS.Curve.Ind (Lent LogKit TermKit Slot)

/-! ### Values for "nothing" -/

def noVec : Vec := ⟨0, 0, 0, .cold⟩
def noRoots : Roots := ⟨noVec, noVec, noVec, noVec⟩
def noVer : Low.Ver := ⟨(noVec, .nil), none⟩

/-! ### What the state keeps -/

/-- What an opening leaves: the terms of the block, the number of a term and a layer in it, the versions of all names. -/
structure Loan where
  slot : ℕ → Term × ℕ × Slot
  seat : Term → ℕ → Steps ℕ
  vers : Low.Versions Low.Ver

/-- An own version of a layer: what is fixed at its birth, the reference `v`, and the solver of R5.  Without a solver every name is as at the birth: O4, "There is no loop over names". -/
structure LayVer where
  K : Birth
  v : ℕ
  s : Option LayerSolver

/-- **The searches in the state of a group**: `layer g C γ k`, `flat g C k`: the own version as of the key `k`. -/
structure Bank where
  loan : ℕ → Steps (Option Loan)
  layer : Gen → Term → ℕ → ℕ → Steps (Option LayVer)
  flat : Gen → Term → ℕ → Steps (Option FlatVer)

/-- **One layer in an own version**; `Qa`, `Qc`: the changes of the legs since the reference. -/
def ownLayerT (m : ℕ) (x : LayVer) (f a c : Entry) (Qa Qc : Screen) : One.LayerS LiveVer (Vec × Sw) := match x.s with
  | some s => ownLayer m x.K s f a c noRoots Qa Qc
  | none => ⟨m, x.K.X.p₀, x.K.X.p₁, ownSide x.K.pick x.K.X f a .nil Qa, ownLive x.K c, fun i => do
      let u ← f i x.K.X.x₀
      let R ← RangeLIS.BelowHalf.Dual.start (x.K.base i)
      return (i, u, R), Qc⟩

/-! ### Versions of either kind -/

/-- A version of the second product of a layer: an own one or a lent one. -/
abbrev TwoVer := LiveVer ⊕ LentVer

/-- A solver on the versions of its kind; a version of the other kind gets no answer. -/
def Solver.via {α β : Type} (O : Solver α) (p : β → Option α) (e : α → β) : Solver β where
  ask s j := match p s with
    | some a => O.ask a j
    | none => return (0, 0, 0)
  shift s up v v' := match p s with
    | some a => do
      let a' ← O.shift a up v v'
      return e a'
    | none => return s

/-- The same layer for versions of both kinds. -/
def viaS {α β τ : Type} (p : β → Option α) (e : α → β) (Y : One.LayerS α τ) : One.LayerS β τ :=
  ⟨Y.name, Y.p₀, Y.p₁, Y.first, Solver.via Y.old p e, fun i => do let s ← Y.live i; return e s, Y.last⟩

/-- No side: never used in a right state. -/
def noSide : One.Side (Vec × Sw) := ⟨fun _ _ _ _ => return (0, 0, 0), fun _ _ _ _ _ => ⟨fun _ _ => return (0, 0, 0), fun s _ _ _ => return s⟩, fun _ _ _ _ _ => return (noVec, .nil), calmScreen⟩

/-- No layer: never used in a right state. -/
def hollow (m : ℕ) (l : StandLayer) : One.LayerS TwoVer (Vec × Sw) :=
  ⟨m, l.p₀, l.p₁, noSide, ⟨fun _ _ => return (0, 0, 0), fun s _ _ _ => return s⟩, fun _ => return .inl (0, 0, noRoots), calmScreen⟩

/-! ### The terms -/

variable (T : TermKit) (B : Bank) (q : Lent) (Λ : ℤ) (π t : ℕ)

/-- The incoming family of the period `π` with its steep continuation. -/
def inFam : Entry := steepT q.low Λ (q.read π)

/-- The version `m` of the name `i` in the loan `ln`. -/
def lentOf (ln : Loan) (m : ℕ) (i : ℤ) : Steps Low.Ver := do
  let s ← ln.vers.getT i m
  return s.getD noVer

/-- **One layer** at the date `t`; `ln`: the loan, for a term that was alive at the opening. -/
def layerT (ln : Option Loan) (g : Gen) (C : Term) (γ : ℕ) (l : StandLayer) : Steps (One.LayerS TwoVer (Vec × Sw)) := do
  tick
  match ln with
    | some ln => do
      let m ← ln.seat C γ
      match (ln.slot m).2.2 with
      | .inr Q => return viaS Sum.getRight? .inr (lentLayer (T.tag C γ) Q (lentOf ln m) (inFam q Λ π) (legScreen l l.A π t) (legScreen l l.C π t))
      | .inl _ => return hollow (T.tag C γ) l
    | none => do
      let x ← B.layer g C γ (keyOf π t)
      match x with
      | some x => return viaS Sum.getLeft? .inl (ownLayerT (T.tag C γ) x (inFam q Λ π) (l.rA x.v) (l.rC x.v) (legScreen l l.A x.v t) (legScreen l l.C x.v t))
      | none => return hollow (T.tag C γ) l

/-- All layers of a cell, from the number `γ` on. -/
def layersT (ln : Option Loan) (g : Gen) (C : Term) : ℕ → List StandLayer → Steps (List (One.LayerS TwoVer (Vec × Sw)))
  | _, [] => do tick; return []
  | γ, l :: E => do
    let Y ← layerT T B q Λ π t ln g C γ l
    let r ← layersT ln g C (γ + 1) E
    return Y :: r

/-- **One other term** at the date `t`. -/
def flatT (ln : Option Loan) (g : Gen) (C : Term) : Steps (One.LowS (Vec × Sw)) := do
  tick
  let no : One.LowS (Vec × Sw) := ⟨C.name, C.dom, noSide⟩
  match ln with
  | some ln => do
    let m ← ln.seat C 0
    match (ln.slot m).2.2 with
    | .inl Q => return ⟨C.name, C.dom, lentSide Q.slab (fun i => do let s ← lentOf ln m i; return s.one) (inFam q Λ π) Q.a (T.across C π t)⟩
    | .inr _ => return no
  | none => do
    let x ← B.flat g C (keyOf π t)
    match x with
    | some x => return ⟨C.name, C.dom, ownSide x.pick x.X (inFam q Λ π) x.a x.J (T.across C x.v t)⟩
    | none => return no

/-- The loan for a term of the generation `g`: only if `g` was alive at the opening. -/
def loanFor (L : LogKit) (ln : Option Loan) (g : Gen) : Steps (Option Loan) := match ln with
  | none => return none
  | some ln => do
    let d ← L.date g.birth
    return if d ≤ π then some ln else none

/-- The high cells of a list of terms. -/
def cellsT (L : LogKit) (ln : Option Loan) : List (Gen × Term) → Steps (List (One.CellS TwoVer (Vec × Sw)))
  | [] => do tick; return []
  | x :: Xs => do
    tick
    let r ← cellsT L ln Xs
    if T.high x.2 then do
      let u ← loanFor π L ln x.1
      let Ys ← layersT T B q Λ π t u x.1 x.2 0 (T.stand x.2)
      return ⟨x.2.dom, Ys⟩ :: r
    else return r

/-- The other terms of a list. -/
def flatsT (L : LogKit) (ln : Option Loan) : List (Gen × Term) → Steps (List (One.LowS (Vec × Sw)))
  | [] => do tick; return []
  | x :: Xs => do
    tick
    let r ← flatsT L ln Xs
    if T.high x.2 then return r
    else do
      let u ← loanFor π L ln x.1
      let Z ← flatT T B q Λ π t u x.1 x.2
      return Z :: r

/-- **All terms in use at the date `t` of the period `π`.** -/
def viewT (L : LogKit) (d e : ℤ) : One.View TwoVer (Vec × Sw) where
  d := d
  e := e
  high j := do
    let ln ← B.loan π
    let Xs ← L.near t j
    cellsT T B q Λ π t L ln Xs
  low j := do
    let ln ← B.loan π
    let Xs ← L.near t j
    flatsT T B q Λ π t L ln Xs

end RangeLIS.Curve.Quest
