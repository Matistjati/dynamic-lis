import Tests.Short.LeafTest

/-! Runs of `LeafTest.lean`. -/

open RangeLIS.Short.Leaf.Test

#eval (run 18 8 47527 4 false {}).show
#eval (run 18 8 55446 4 false {}).show
