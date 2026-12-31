import Tests.Short.LeafCostMutants

/-! # The mutants `pairs` and `table` of the leaf unit (a second file, so that both run at the same time) -/

namespace RangeLIS.Short.Leaf.CostTest

#eval refuse "pairs" pairs (8, 12) (8, 20) 1
#eval refuse "table" table (8, 12) (8, 20) 2

end RangeLIS.Short.Leaf.CostTest
