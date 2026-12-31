import Tests.Short.SweepCostTest

/-!
# The real sweep is accepted and its mutants are refused

See SweepCostTest.lean.  Larger sizes run natively: AdvanceCostMain.lean.
-/

set_option autoImplicit false

namespace RangeLIS.Short.SweepTest.CostTest

#eval accept 12 1 7
#eval accept 12 2 8
#eval accept 24 2 7
#eval accept 24 3 9
#eval refuse "units" units 12 2 12 3 7
#eval refuse "raises" raises 12 2 24 2 7
#eval refuse "ends" ends 12 2 24 2 7

end RangeLIS.Short.SweepTest.CostTest
