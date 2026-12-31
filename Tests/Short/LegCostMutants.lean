import Tests.Short.LegCostTest

/-!
# Mutants of a leg calculation that do polynomially more work

They give right answers.  Each must be refused by the bound of `LegCostTest.lean` at two sizes, with an excess that grows with `n`, `S` and `g`; else this file does not compile.

| mutant | extra work |
|---|---|
| `everyone` | an event is told to all `g` groups, and not to the one of its slab |
| `rise` | the desk advances at every event, and not once in a period |
| `cold` | at a save all terms are prepared, and not only the new ones |
| `anew` | the calculation is built anew at every save |
-/

set_option autoImplicit false

namespace RangeLIS.Short.FanCost

open Steps

def everyone : More := fun s c => match c with
  | .event v => do
    let _ ← stepsT (fun f => match s.seats[f]? with
      | some x => do { let _ ← grp.act x.s 0 (.event v); return () }
      | none => return ()) ((List.range s.C.t).filter fun f => ¬ (concerned s.C v).contains f)
    return ()
  | _ => return ()
def rise : More := fun s c => match c with
  | .event _ => do { let _ ← kit.advance s.G.sd.n s.st s.C s.G.I s.parts s.k; return () }
  | _ => return ()
def cold : More := fun s c => match c with
  | .renew => do
    let xs ← stepsT (fun x : Seat grp => do { let js ← (grp.view x.s).all; return { x with new := js } }) s.seats.toList
    let _ ← coldsT (fun st f j τ => kit.cold s.G.sd.n st s.C s.G.I f j τ) 1 xs s.st
    return ()
  | _ => return ()
def anew : More := fun s c => match c with
  | .renew => do { let _ ← legBirth kit grp s.G; return () }
  | _ => return ()

def refuse (name : String) (q q' : Bill) : IO Unit := do
  IO.println s!"{name}: {q.show}\n  {q'.show}"
  if q.refused = 0 ∨ q'.refused = 0 then throw (IO.userError s!"MUTANT {name} IS ACCEPTED")
  if 2 * q'.worst < 3 * q.worst then throw (IO.userError s!"MUTANT {name}: the excess does not grow")

/-- Two sizes. -/
def two (name : String) (w : More) : IO Unit := refuse name (bill w (givenN 32 8 4 4 0) 3 12) (bill w (givenN 256 16 16 16 0) 3 12)

#eval two "everyone" everyone
#eval two "rise" rise
#eval two "cold" cold
#eval two "anew" anew

end RangeLIS.Short.FanCost
