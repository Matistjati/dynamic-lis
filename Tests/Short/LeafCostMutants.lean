import Tests.Short.LeafCostTest

/-!
# Mutants of the leaf unit that do polynomially more work

They give right answers.  Each must be refused by the bound of `LeafCostTest.lean` at two sizes, with an excess that grows; else this file does not compile.

| mutant | extra work |
|---|---|
| `rebuild` | the triangle is built anew at each event: `1 + m` |
| `again` | each term that sees the event is built anew: all its points |
| `pairs` | after an event the old and the present scores of all pairs are read: `n²` reads |
| `table` | the same at a save, in the place of the rectangles |
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf.CostTest

open Steps
open RangeLIS.Curve.Little (Kit Item triBuildT cellBuildT)

def eachT {α : Type} (f : α → Steps Unit) : List α → Steps Unit
  | [] => return ()
  | x :: l => do
    tick
    let _ ← f x
    eachT f l

/-- The present points in the order of the slots. -/
def pointsOf {σs σl : Type} (s : St σs σl) : List PaperText.Below.Pt := s.tri.pts.list.val.mergeSort fun c c' => c.1 ≤ c'.1

def rebuild : More := fun K s c => match c with
  | .event _ => do { let _ ← triBuildT K s.q s.now (pointsOf s); return () }
  | _ => return ()
def again : More := fun K s c => match c with
  | .event v => eachT (fun e => do { let _ ← cellBuildT K s.q s.now { e with pts := (pointsOf s).filter fun c => sees e [c.2] }; return () }) ((terms s).filter fun e => sees e [v.c.2])
  | _ => return ()
/-- All pairs `x ≤ z` of heights, at the last save and now. -/
def readsT {σs σl : Type} (K : Kit σs σl) (s : St σs σl) : Steps Unit :=
  eachT (fun x : ℕ => eachT (fun z : ℕ => do { let _ ← s.tri.readT K s.q s.u x z; let _ ← s.tri.readT K s.q s.now x z; return () }) ((List.range (s.q.e.toNat + 1)).drop x)) (List.range (s.q.e.toNat + 1))
def pairs : More := fun K s c => match c with
  | .event _ => readsT K s
  | _ => return ()
def table : More := fun K s c => match c with
  | .finish => readsT K s
  | _ => return ()

def refuse (name : String) (more : More) (x y : ℕ × ℕ) (len : ℕ) : IO Unit := do
  let q := bill more x.1 x.2 len
  let q' := bill more y.1 y.2 len
  IO.println s!"{name}: {q.show}\n  {q'.show}"
  if q.refused = 0 ∨ q'.refused = 0 then throw (IO.userError s!"MUTANT {name} IS ACCEPTED")
  if 2 * q'.worst < 3 * q.worst then throw (IO.userError s!"MUTANT {name}: the excess does not grow")

#eval refuse "rebuild" rebuild (4, 6) (4, 10) 1
#eval refuse "again" again (4, 6) (4, 10) 1

end RangeLIS.Short.Leaf.CostTest
