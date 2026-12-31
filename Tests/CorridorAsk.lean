module

public import Tests.Lib.CorridorQueries
public meta import Tests.Lib.CorridorQueries

/-!
# Whole queries of the corridor algorithm against brute force (see `Tests/Lib/CorridorQueries.lean`)

Arrays of up to 4 cells with every change of up to two cells and every window (from 2 cells on a share of the arrays); random arrays of 5
to 12 cells with up to 4 changed cells.
-/

@[expose] public section

open Smoke.Corridor

def run (name : String) (t : QTally) (caught : List ℕ := []) : IO Unit := do
  IO.println s!"{name}: {t.str}"
  unless t.wrong = 0 ∧ 0 < t.queries do throw (IO.userError "FAILED: a wrong answer")
  for i in caught do if t.wrongOf.getD i 0 = 0 then throw (IO.userError s!"FAILED: variant {i} is not caught")

#eval run "all, n = 0, K = 2" (queriesAll 0 2 0 1 false)
#eval run "all, n = 1, K = 2" (queriesAll 1 2 0 1 true)
#eval run "half, n = 2, K = 3, with the variants" (queriesAll 2 3 1 2 true) [0]
#eval run "a share, n = 2, K = 2" (queriesAll 2 2 5 16 false)
#eval run "a share, n = 3, K = 3" (queriesAll 3 3 27 64 false)
#eval run "a share, n = 4, K = 3" (queriesAll 4 3 1 256 false)
#eval run "random, n = 5 to 12, K = 3" (queriesRnd 1 6 5 12 3 false)
#eval run "random, n = 5 to 12, the real fan-out" (queriesRnd 3 40 5 12 0 false)
