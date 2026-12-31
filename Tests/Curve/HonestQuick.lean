import Tests.Curve.HonestTrials

/-!
 Quick check of the high cell without a native build: the same history without an error (all `wrong 0`) and with planted error 2 (`frozen` must have wrong answers).

**Paper:** `lem:setup`.
-/

#eval RangeLIS.Curve.Ind.Comp.Try.highRun 4 12 4 3 2 0 2 3
#eval RangeLIS.Curve.Ind.Comp.Try.highRun 4 12 4 3 2 2 2 3
