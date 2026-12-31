module

public import Tests.Lib.CorridorContracts
public meta import Tests.Lib.CorridorContracts

/-!
# The contracts of `RangeLIS/Corridor/AlgSpec.lean` on real blocks (see `Tests/Lib/CorridorContracts.lean`)
-/

@[expose] public section

open Smoke.Corridor

def shown (name : String) (L : Log) : IO Unit := do
  IO.println name
  for s in L.report do IO.println s
  unless L.bad = 0 do throw (IO.userError "FAILED: a contract is false")

#eval shown "trees, fan-out 2 and 3, 0 to 9 cells" (contractRun 1 60 0 9 2 false ++ contractRun 2 60 0 9 3 false)
#eval shown "levels, fan-out 3, 1 to 5 cells" (contractRun 3 12 1 5 3 true)
