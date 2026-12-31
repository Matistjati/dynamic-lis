import Tests.Curve.STest

/-!
 The numbers of `STest.lean`: `lake env lean --run STestRun.lean BUG TIMES SEED`.

**Paper:** `thm:two-dates`.
-/

open RangeLIS.Curve.SRun in
def main (a : List String) : IO Unit := do
  let n := a.map String.toNat!
  let r := run (n.getD 0 0) (n.getD 1 0) (n.getD 2 0)
  IO.println s!"bug {n.getD 0 0}: one by one {repr r.1}; lists {repr r.2.1}; wrong point lists {r.2.2}; fixed example {fixed (n.getD 0 0)}"
