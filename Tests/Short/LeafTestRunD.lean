import Tests.Short.LeafTest

/-! Runs of `LeafTest.lean`. -/

open RangeLIS.Short.Leaf.Test

#eval (run 12 4 63365 5 false {}).show
#eval (run 12 4 71284 5 false {}).show
#eval (run 12 4 79203 5 false {}).show
