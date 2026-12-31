import RangeLIS.Short.CellsDefs
import RangeLIS.Short.FixedNow
import RangeLIS.Short.TimeGroup

/-!
# Short proof, the program of a group, part 1: one unit

**Paper:** `sec:sizes`, `sec:periods` (procedures *Event* and *Save*), `lem:suspend`.  The order of work is that of `ClockDefs.lean`; here everything is computed and counted.

| words of the text | here |
|---|---|
| a unit: leaf unit, crossing unit, starting unit | `UPart`; its programs are `Makers.maker kind` |
| "Suspend builds the structure of lem:fixed for the date `τ₀` … Then it gives it all events since `τ₀` that concern the unit … Later events go only to this structure" | `UPart.suspendT`, `tellT` |
| the points at `τ₀` and at a replacement | `nowT` (sort by slots), from the points before and the list of events |
| "In its place stands one ordinary term" | `soleG`: the structure for a fixed date as a program with one term; its rows for lem:cold-desk are found at the birth, at the date `τ₀` |
| "If `k_c = 0`, nothing has changed" | `UPart.view` is the still view then |

A part that supplies one matrix is treated as a group without terms (`plainG`), so that all units have one form.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve (revT)
open Fixed (nowT)

/-! ### Every part as a group -/

/-- A view without terms. -/
def plainView (s : Side) : GView where
  all := do tick; return []
  term _ := do tick; return none
  ends _ := do tick; return []
  sites _ := do tick; return []
  marked := do tick; return []
  legs := s

/-- A part with one matrix, as a group without terms: its matrix are the starting legs. -/
def plainG (A : SMaker) : GMaker where
  State := A.State
  birth := A.birth
  act s D c := do
    let s ← A.act s D c
    return (s, [])
  view s := plainView (A.side s)

/-- The structure for a fixed date with its one term.  `hit`: an event has concerned it since the last save. -/
structure Sole (A : SMaker) where
  s : A.State
  hit : Bool
  box : Pass.Term
  leaf : Bool
  rows : List ℤ
  points : ℕ

/-- The rectangle of a suspended unit: all pairs of a leaf unit, the pairs of a crossing at `mid`. -/
def soleBox (G : Given) : Pass.Term := if G.mid ≤ G.I.d then ⟨G.I.d, G.I.e, G.I.d, G.I.e⟩ else ⟨G.I.d, G.mid - 1, G.mid, G.I.e⟩

/-- **A suspended unit of the height tree**: one ordinary term with the name 0. -/
def soleG (A : SMaker) : GMaker where
  State := Sole A
  birth G := do
    let s ← A.birth G
    let rows ← rowsT (soleBox G).X₁ G.Z
    let m ← lenL G.Z
    return ⟨s, false, soleBox G, decide (G.mid ≤ G.I.d), rows, m⟩
  act x D c := do
    let s ← A.act x.s D c
    return ({ x with s := s, hit := match c with | .event _ => true | .finish => x.hit | .renew => false }, [])
  view x :=
    { all := do tick; return [0]
      term := fun j => do tick; return if j = 0 then some ⟨x.box, x.leaf, .ord (A.side x.s), x.rows, 1, x.points⟩ else none
      ends := fun z => do tick; return if x.box.C₀ ≤ z ∧ z ≤ x.box.C₁ then [0] else []
      sites := fun z => do tick; return if x.box.X₀ ≤ z ∧ z ≤ x.box.X₁ then [0] else []
      marked := do tick; return if x.hit then [0] else []
      legs := idleSide }

/-- The programs of each kind of unit. -/
def Makers.maker (A : Makers) : Kind → GMaker
  | .leaf => A.leaf
  | .cross => A.cross
  | .leg => plainG A.leg
  | .bottom => plainG A.bottom
  | .fixLeg => plainG A.fixLeg
  | .fixTrans => soleG A.fixTrans

/-! ### One unit -/

variable (A : Makers)

/-- **A unit.**  `κ`, `s`: the programs that work now, and their state.  `base`: the points at the birth, or at `τ₀` if it is suspended; `old`, `new`: its events before and since the last save, the newest one first; `age`: the number of its events until it is suspended. -/
structure UPart where
  kind : Kind
  G : Given
  sus : Bool
  base : List PaperText.Below.Pt
  old : List (ℕ × Ev)
  new : List (ℕ × Ev)
  age : ℕ
  k : ℕ
  κ : Kind
  s : (A.maker κ).State

variable {A}

namespace UPart

/-- The kind of the structure in its place. -/
def fixOf (κ : Kind) : Kind := match κ with
  | .leg | .bottom => .fixLeg
  | _ => .fixTrans

/-- Is the event inside its heights? -/
def Hears (U : UPart A) (v : Ev) : Prop := U.G.I.d < v.c.2 ∧ v.c.2 ≤ U.G.I.e
instance (U : UPart A) (v : Ev) : Decidable (U.Hears v) := by unfold Hears; infer_instance

/-- What it offers. -/
def view (U : UPart A) : GView := if U.k = 0 then ((A.maker U.κ).view U.s).still else (A.maker U.κ).view U.s

/-- Birth. -/
def birthT (A : Makers) (κ : Kind) (G : Given) : Steps (UPart A) := do
  let s ← (A.maker κ).birth G
  return ⟨κ, G, false, G.Z, [], [], 0, 0, κ, s⟩

/-- A structure is told events. -/
def tellT (B : GMaker) : B.State → List (ℕ × Ev) → Steps B.State
  | s, [] => do tick; return s
  | s, v :: l => do
    tick
    let r ← B.act s v.1 (.event v.2)
    tellT B r.1 l

/-- *Suspend*, with the date `τ₀` of the last save. -/
def suspendT (τ₀ : ℕ) (U : UPart A) : Steps (UPart A) := do
  let log ← mapL Prod.snd U.old
  let Z ← nowT U.base log
  let s ← (A.maker (fixOf U.kind)).birth { U.G with I := { U.G.I with D₀ := τ₀ }, Z := Z }
  let l ← revT U.new []
  let s ← tellT _ s l
  return { U with sus := true, base := Z, old := [], κ := fixOf U.kind, s := s }

/-- One command for the programs that work now, with the names of its new terms. -/
def actT (U : UPart A) (D : ℕ) (c : Cmd) : Steps (UPart A × List ℕ) := do
  let r ← (A.maker U.κ).act U.s D c
  return ({ U with s := r.1 }, r.2)

/-- After a suspension all terms are new. -/
def soleT (τ₀ : ℕ) (U : UPart A) : Steps (UPart A × List ℕ) := do
  let U ← U.suspendT τ₀
  let js ← U.view.all
  return (U, js)

/-- *Event*, for a unit that the event concerns. -/
def eventT (R : Rule) (τ₀ D : ℕ) (v : Ev) (U : UPart A) : Steps (UPart A × List ℕ) := do
  tick
  let r ← U.actT D (.event v)
  let U' : UPart A := { r.1 with new := (D, v) :: U.new, k := U.k + 1, age := if U.sus then U.age else U.age + 1 }
  if U.sus = false ∧ R.expire U'.age U'.G.x then U'.soleT τ₀ else return (U', r.2)

/-- *Save*, lines 1 to 4, for a unit with an event in the period. -/
def finishT (R : Rule) (τ₀ D : ℕ) (U : UPart A) : Steps (UPart A × List ℕ) := do
  tick
  if U.sus = false ∧ R.tired U.age U.G.x then
    let r ← U.soleT τ₀
    let q ← r.1.actT D .finish
    return (q.1, r.2)
  else U.actT D .finish

/-- *Save*, lines 6 and 7, for a unit that survives, with an event in the period. -/
def renewT (D : ℕ) (U : UPart A) : Steps (UPart A × List ℕ) := do
  tick
  let r ← U.actT D .renew
  let l ← appendL U.new U.old
  return ({ r.1 with old := l, new := [], k := 0 }, r.2)

/-- Its points now, if it is suspended. -/
def pointsT (U : UPart A) : Steps (List PaperText.Below.Pt) := do
  let log ← mapL Prod.snd U.new
  nowT U.base log

end UPart

end RangeLIS.Short.Clock
