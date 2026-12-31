import Tests.Short.LeafTest

/-! Runs of `LeafTest.lean`. -/

open RangeLIS.Short.Leaf.Test

#eval (run 16 6 31689 4 false {}).show
#eval (run 16 6 39608 4 false {}).show
