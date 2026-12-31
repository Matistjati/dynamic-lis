module

public import Tests.Lib.BelowLeafRuns
public meta import Tests.Lib.BelowLeafRuns

/-!
# The leaves with a base and a log, against brute force

What is compared, and the five planted errors: `Tests/Lib/BelowLeafRuns.lean`.
-/

@[expose] public section

#eval RangeLIS.BelowHalf.LeafTests.checkAll [(12, 3, 2, 9, 26, 6), (9, 1, 2, 7, 24, 3), (9, 1, 2, 2, 24, 10)] 80 2

#eval IO.println "BELOW Leaf OK"
