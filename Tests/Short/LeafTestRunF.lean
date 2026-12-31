import Tests.Short.LeafTest

/-! Runs of `LeafTest.lean` with the mutant (one event too few in the claim about marks). -/

open RangeLIS.Short.Leaf.Test

#eval (run 14 6 1599651 4 true {}).show
#eval (run 14 6 23770 4 true {}).show
