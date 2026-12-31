import Tests.Curve.HonestHigh

/-!
 The executable of `HonestHigh`.

**Paper:** `lem:setup`.
-/

/-- `S n w evs H bad part from to` -/
def main (a : List String) : IO Unit := do
  match a.map String.toNat! with
  | [S, n, w, evs, H, bad, part, lo, hi] => for s in [lo : hi] do RangeLIS.Curve.Ind.Comp.Try.highRun S n w evs H bad part s
  | _ => IO.println "S n w evs H bad part from to"
