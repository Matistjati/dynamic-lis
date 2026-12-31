import Tests.Curve.STestRaw

/-!
 The numbers of `STestRaw.lean`: `lake env lean --run STestRawRun.lean BUG TIMES SEED`.

**Paper:** `thm:two-dates`.
-/

open RangeLIS.Curve.SRun in
def main (a : List String) : IO Unit := do
  let n := a.map String.toNat!
  let r := runRaw (n.getD 0 0) (n.getD 1 0) (n.getD 2 0)
  IO.println s!"bug {n.getD 0 0}: products {r.2.2.1}; one by one {repr r.1}; lists {repr r.2.1}; raw factor {repr r.2.2.2}; fixed example {fixedRaw (n.getD 0 0)}"
