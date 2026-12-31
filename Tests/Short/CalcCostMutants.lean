import Tests.Short.CalcCostTest

/-!
# The mutants of the calculation are refused

The programs `alone` and `wide` of CalcCostTest.lean cost about `N · J` more, where the right program pays `N + J` for the runs (`N` pairs, `J` jumps).  From the first size to the second one `N` and `J` double, and the excess must grow by more than that (`refuse` asks for the factor 3/2; the numbers are printed).
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul.CostTest

#eval accept [costs right 16 4 8 4 1, costs right 16 4 8 4 8, costs right 32 4 16 8 32]
#eval accept [costs right 128 2 32 32 128, costs right 128 2 64 64 256, costs right 96 3 48 48 192]
#eval refuse "alone" (costs alone 128 2 32 32 128) (costs alone 128 2 64 64 256)
#eval refuse "wide" (costs wide 128 2 32 32 128) (costs wide 128 2 64 64 256)

end RangeLIS.Short.Calcul.CostTest
