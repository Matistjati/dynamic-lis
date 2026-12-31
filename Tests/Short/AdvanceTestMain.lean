import Tests.Short.AdvanceTestHard

/-! # Short proof: the native test.  Arguments: `μ N n periods seed`; one line of counters. -/

open RangeLIS.Short.AdvanceTest in
def main (args : List String) : IO Unit := do
  let a := args.map String.toNat!
  let g (i : ℕ) := a.getD i 0
  let (b, t, w) := ((hard (g 0) (g 1) (g 2) (g 3)).run (7919 * g 4 + 13)).1
  IO.println s!"mu {g 0} seed {g 4} bad {t.bad} last {b} profs {t.profs} asks {t.asks} edges {t.edges} changed {t.changed} firstMoved {w.firstMoved} lastMoved {w.lastMoved} endGone {w.endGone} ties {w.ties} sameSlot {w.sameSlot} atCut {w.atCut} stay {w.stay} replaced {w.replaced} manyEvents {w.manyEvents} touch {w.touch} steps {t.steps}"
