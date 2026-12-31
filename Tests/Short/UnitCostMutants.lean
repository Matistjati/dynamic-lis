import Tests.Short.UnitCostTest

/-!
# Mutants of the group program that do polynomially more work

Each of them gives the right answers.  Each must be refused by the check of `UnitCostTest.lean`, on lives of two sizes, and the excess of the worst command must grow with the size; else this file does not compile.

| mutant | extra work |
|---|---|
| `resave` | a save after every event: all sweeps on the path for one event |
| `never` | no suspension: units grow old (their price is the model of `UnitCostTest.lean`) |
| `rebuild` | each unit that hears an event is built again: `1 + m` for each |
| `gather` | all terms of the group are read at each event |
| `walk` | the event visits all units and not one path |
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock.CostTest

open Steps Test
open RangeLIS.PaperText.Below (Ev)

namespace Mut

variable {A : Makers}

/-- The program with more work after each event. -/
def more (B : GMaker) (w : B.State → Ev → Steps Unit) : GMaker := { B with
  act := fun s D c => do
    let r ← B.act s D c
    let _ ← (match c with
      | .event v => w r.1 v
      | _ => pay 0)
    return r }

/-- The heard units are built again. -/
def rebuildT (v : Ev) : UTree A → Steps Unit
  | .leaf U => do
    tick
    if U.Hears v then
      let Z ← U.pointsT
      let _ ← UPart.birthT A U.kind { U.G with Z := Z }
      return ()
    else return ()
  | .cross U lo hi => do
    tick
    if U.Hears v then
      let Z ← U.pointsT
      let _ ← UPart.birthT A U.kind { U.G with Z := Z }
      rebuildT v lo
      rebuildT v hi
    else return ()

/-- `UTree.eventT` without its stop at units that do not hear the event. -/
def walkT (R : Rule) (τ₀ D : ℕ) (v : Ev) : UTree A → List ℕ → Steps (UTree A × List ℕ)
  | .leaf U, acc => do
    tick
    if U.Hears v then
      let r ← U.eventT R τ₀ D v
      let acc ← r.1.namesT r.2 acc
      return (.leaf r.1, acc)
    else return (.leaf U, acc)
  | .cross U lo hi, acc => do
    tick
    let r ← (if U.Hears v then U.eventT R τ₀ D v else return (U, []) : Steps (UPart A × List ℕ))
    let acc ← r.1.namesT r.2 acc
    let l ← walkT R τ₀ D v lo acc
    let h ← walkT R τ₀ D v hi l.2
    return (UTree.cross r.1 l.1 h.1, h.2)

def rebuild : GMaker := more right fun s v => rebuildT v s.tree
def gather : GMaker := more right fun s _ => do
  let _ ← s.view.all
  return ()
def walk : GMaker := { right with
  act := fun s D c => match c with
    | .event v => do
      let t ← walkT (paper u) s.save D v s.tree []
      match s.start with
      | none => return ({ s with tree := t.1 }, t.2)
      | some U =>
        let U ← UState.startActT (paper u) s.G s.save D U c
        return ({ s with tree := t.1, start := some U }, t.2)
    | _ => right.act s D c }
def never : GMaker := groupWith (fun _ => Test.never) (dear u)

end Mut

/-- Fail unless the mutant is refused on both lives, and its worst excess grows by half at least. -/
def refuse (name : String) (A : GMaker) (r r' : Life) : IO Unit := do
  let q := bill A u r
  let q' := bill A u r'
  let w := max q.eventOver q.saveOver; let w' := max q'.eventOver q'.saveOver
  IO.println s!"{name}: refused {q.refused} of {q.cmds}, {q'.refused} of {q'.cmds} commands; worst excess {w}, {w'}"
  if q.refused = 0 ∨ q'.refused = 0 then throw (IO.userError s!"MUTANT {name} IS ACCEPTED")
  if 2 * w' < 3 * w then throw (IO.userError s!"MUTANT {name}: the excess does not grow")

#eval refuse "resave" right (lifeN 64 2 0 1 1 false) (lifeN 128 2 0 1 1 false)
#eval refuse "never" Mut.never (lifeN 64 2 1 1 16 false) (lifeN 128 2 1 1 32 false)
#eval refuse "rebuild" Mut.rebuild (lifeN 64 2 0 1 16 false) (lifeN 128 2 0 1 32 false)
#eval refuse "gather" Mut.gather (lifeN 64 2 0 1 16 false) (lifeN 128 2 0 1 32 false)
#eval refuse "walk" Mut.walk (lifeN 64 2 0 1 16 false) (lifeN 128 2 0 1 32 false)

end RangeLIS.Short.Clock.CostTest
