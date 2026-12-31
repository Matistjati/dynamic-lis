import Tests.Curve.HonestAns

/-!
 The executable of `HonestAns`.

**Paper:** `lem:setup`.
-/

/-- `S n evs m ex bad near from to` -/
def main (a : List String) : IO Unit := do
  match a.map String.toNat! with
  | [S₀, n, evs, m, ex, bad, near, lo, hi] => for s in [lo : hi] do RangeLIS.Curve.Ind.Comp.Try.answers S₀ n evs m ex bad s (near ≥ 1) (near == 2) (near == 3)
  | _ => IO.println "S n evs m ex bad near from to"
