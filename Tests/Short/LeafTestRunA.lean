import Tests.Short.LeafTest

/-! Runs of `LeafTest.lean`. -/

open RangeLIS.Short.Leaf.Test

#eval (run 14 6 7932 4 false {}).show
#eval (run 14 6 15851 4 false {}).show
#eval (run 14 6 23770 4 false {}).show
