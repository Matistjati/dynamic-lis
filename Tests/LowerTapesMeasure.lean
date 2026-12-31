module

public import RangeLIS.LowerWhole.TapesMeasureDefs
public import Tests.LowerTapes
public meta import RangeLIS.LowerWhole.TapesMeasureDefs
public meta import Tests.LowerTapes

/-!
# Cylinders of the geometric example

A request for the first answer needs two heads including preprocessing.
A certificate also needs a spare bit. The counts at lengths three and four
distinguish this criterion from simply reading the timeout output.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole.Tapes.FairTape

open Tests

def stream := geometric.trace 0 a true (writeOps [(1, 1)])

def coded (x : ℕ) : Tape := fun i => x.testBit i

def counts (m : ℕ) :=
  let samples := (List.range (2 ^ m)).map fun i => stream (segment m (coded i))
  (samples.countP (fun r => decide (r.2 < m) && r.1 == [1]),
    (samples.map Prod.snd).sum)

set_option linter.hashCommand false

#guard segment 4 (coded 3) == [true, true, false, false]
#guard segment 4 (coded 3) != [false, false, true, true]
#guard stream (segment 2 (coded 3)) == ([1], 2)
#guard counts 2 == (0, 8)
#guard counts 3 == (2, 22)
#guard counts 4 == (8, 52)
#guard counts 4 != (11, 52)
#guard stream (segment 7 (fun _ => false)) == ([0], 7)
#guard stream (segment 7 (fun _ => true)) == ([1], 2)

end RangeLIS.Lower.Whole.Tapes.FairTape
