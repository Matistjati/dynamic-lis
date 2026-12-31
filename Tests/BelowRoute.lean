module

public import Tests.Lib.BelowRouteRuns
public meta import Tests.Lib.BelowRouteRuns

/-!
# Parts 8 and 9: high, low and leaf terms against brute force

The runs are in `Tests/Lib/BelowRouteRuns.lean`. Fails if a vector, a point list or an answer is wrong (`bad`), if installations, captures or marks did not occur, if a piece gets older than
`T` allows, or if one of the planted errors is not noticed: a reflected family that never changes (wrong answers), no new installations (a piece that is too old).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route.TermTests

def need (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError s!"FAILED: {msg}"

#eval show IO Unit from do
  let h := rep 8 fun s C => high 0 5 3 0 10 4 12 s (high 0 6 2 2 11 3 12 s C)
  IO.println s!"high terms: {repr h}"
  need (h.bad = 0) "a high term"
  need (h.age = 2) "high: a piece older than its T = 3, or none of the greatest age"
  need (1000 ≤ h.marked ∧ 20 ≤ h.fresh ∧ 10 ≤ h.atEnd) "high: not exercised"
  let a := rep 2 fun s C => high 1 5 3 0 10 4 12 s C
  let b := rep 2 fun s C => high 2 5 3 0 10 4 12 s C
  IO.println s!"planted: reflected family not changed, {a.bad} wrong; no new installations, age {b.age}"
  need (0 < a.bad) "NOT NOTICED: the reflected family is not changed"
  need (3 ≤ b.age) "NOT NOTICED: no new installations"
  let l := rep 8 fun s C => low 5 4 2 0 4 10 4 14 s (low 6 6 3 1 7 11 6 14 s (low 6 2 1 2 5 12 3 12 s C))
  let g := (rep 12 fun s C => low 5 4 4 0 4 10 10 24 s C)
  IO.println s!"low terms: {repr l}; T = 4: greatest age {g.age}, {g.bad} wrong"
  need (l.bad = 0 ∧ g.bad = 0) "a low term"
  need (l.age ≤ 5 ∧ g.age = 3) "low: age"
  need (1000 ≤ l.asked ∧ 20 ≤ l.fresh ∧ 100 ≤ l.drops) "low: not exercised"
  let f := rep 6 fun s C => leaf 5 3 2 9 10 s C
  IO.println s!"leaves: {repr f}"
  need (f.bad = 0 ∧ f.age = 2 ∧ 500 ≤ f.asked) "a leaf"
  need ((cutsOf 4 10 0 [2, 4, 7, 10]).val = [2, 4, 7, 8, 10] ∧ (cutsOf 4 8 0 []).val = [4, 8] ∧ (cutsOf 3 10 0 [0, 3]).val = [3, 6, 9, 10]) "cuts"

#eval IO.println "BELOW Route OK"

end RangeLIS.BelowHalf.Route.TermTests
