module

public import Tests.Lib.BelowNamesRuns
public meta import Tests.Lib.BelowNamesRuns

/-!
# Part 7, the names: long sequences of shifts, tickets and births against brute force

What is compared, and which worlds: `Tests/Lib/BelowNamesPlay.lean`. Fails if an output or a reported change is wrong, if a case did not occur, or if one of fourteen planted errors in the
operations on names (`Tests/Lib/BelowNamesWrong.lean`) is not noticed.
-/

@[expose] public section

open RangeLIS.BelowHalf.Piece RangeLIS.BelowHalf.Piece.Cases

#eval runAll [(5, 3, 1, 2, 5, 8, 1, 14, [0, 1]), (3, 2, 1, 2, 5, 10, 1, 14, [0]), (7, 2, 2, 2, 5, 6, 2, 12, [40])]
  ["birth: an old ticket is used", "shift: both ends inside one term", "shift: has the first site", "shift: no output changes", "shift: one site", "shift: outputs change",
  "shift: two terms, one end each", "state: a term of its own", "state: at most two sites", "state: first weight below zero", "state: outputs differ from the fresh name",
  "state: ties between sites", "ticket: nothing changes", "ticket: outputs change", "ticket: several terms change", "ticket: terms change, no output does",
  "state: a high term of its own", "edit: a mark goes"]

#eval show IO Unit from do for b in List.range' 1 14 do caught s!"{b}, {Off.names.getD b ""}" (Off.ops b quick) (List.range 8)

#eval IO.println "BELOW Names OK"
