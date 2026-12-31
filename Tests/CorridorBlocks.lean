module

public import Tests.Lib.CorridorParts
public meta import Tests.Lib.CorridorParts

/-!
# Tests of the procedures of single blocks of the corridor algorithm (see `Tests/Lib/CorridorParts.lean`)

1. The algorithm and its wrong variants on every box of random nodes.
2. `screen`, `points`, `profiles`, `join` and the paths on the blocks of random edited trees, with counters of the cases that must
   occur; the variant that backtracks to the least predecessor returns wrong paths. Its scores are right: for the scores the rule for
   ties does not matter as long as all paths follow the same one.
-/

@[expose] public section

open Smoke.Corridor

/-! ### 1. Every box of random nodes -/

#eval show IO Unit from do
  let (c, w) := boxRun 9 3 3
  IO.println s!"nodes, boxes, not constant, undecided {c}; wrong certificates: algorithm {w.getD 0 0}, diagonal corners {w.getD 1 0}, \
    least predecessor {w.getD 2 0}, no snapshot certificate {w.getD 3 0}, no corner stage {w.getD 4 0}"
  unless w.getD 0 0 = 0 ∧ 0 < w.getD 1 0 do throw (IO.userError "FAILED")

/-! ### 2. The procedures -/

#eval show IO Unit from do
  let T := partRun .none 1 4 4 6 3
  for (t, h) in T.toList.zipIdx do if t.blocks ≠ 0 then IO.println s!"height {h}: {t.str}"
  let a := T.foldl Tally.add {}
  let two := (T.getD 1 {}).add (T.getD 2 {})
  unless a.bad = 0 ∧ a.overD = 0 do throw (IO.userError "FAILED: a wrong answer")
  unless 0 < (T.getD 2 {}).blocks ∧ 0 < two.none ∧ 0 < two.apart ∧ 0 < two.runsIn ∧ 0 < two.runsOut ∧ 0 < two.tieEnd ∧ 0 < two.tiePred do
    throw (IO.userError "FAILED: a case did not occur")
  let l := (partRun .least 1 1 4 5 3).foldl Tally.add {}
  IO.println s!"least predecessor: wrong paths {l.badPath}, wrong answers {l.badPoint + l.badProf + l.badScreen}"
  unless 0 < l.badPath do throw (IO.userError "FAILED: the least predecessor is not caught")
