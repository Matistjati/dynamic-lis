import Tests.Curve.TRunCell

open RangeLIS.Curve.TRun
def main : IO Unit := do
  IO.println s!"lostT, changedT: {repr (many 4000 10 0 1)}\n{repr (many 1500 24 0 2)}"
  for b in [1, 2, 3, 4, 5, 6, 7, 8] do
    let c := many 1500 14 b 3
    IO.println s!"mutant {b}: wrong answers in {c.wrong} runs, wrong lists in {c.badList} runs of {c.runs}"
  IO.println s!"cellT, twoT: {repr (manyCells 4000 0 4)}"
  for b in [11, 12, 13, 14] do
    let c := manyCells 1500 b 5
    IO.println s!"mutant {b}: wrong boxes {c.wrong} of {c.boxes}, wrong pairs {c.wrongPairs} of {c.pairs}"
