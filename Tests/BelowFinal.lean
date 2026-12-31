module

public import Tests.Lib.BelowFinalRuns
public meta import Tests.Lib.BelowFinalRuns

/-!
# The program of `RangeLIS.Headline.BelowHalf` itself, on small arrays

What runs here and what not: `Tests/Lib/BelowFinalRuns.lean`. The low and high terms, and more than one epoch, do not.
-/

@[expose] public section

open RangeLIS.BelowHalf.Frame.Tests

#eval checkRun 5 96
#eval checkStop 5 96

#eval IO.println "BELOW Final OK"
