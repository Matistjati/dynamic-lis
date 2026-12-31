module

public import RangeLIS.Corridor.ValCertsCount

/-!
# Certificates (imports all)

`nodeCertsStmt`, `agreeStmt`; for the cost parts `V5.nodeCerts_count`, `V5.agree_count`, and `V5.panes_ordered`, which says that both
families of panes may be given to `certs`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V5

theorem agree_good : AgreeStmt := agreeStmt factsStmt

end RangeLIS.Corridor.Alg.V5
