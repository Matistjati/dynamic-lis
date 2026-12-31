import Tests.Short.QueryTest

open RangeLIS.Short.Query.Test
#eval (some' .lost 0 16).wrong
#eval (some' .late 0 16).wrong
#eval (some' .stay 0 16).wrong
