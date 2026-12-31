import RangeLIS.Machine.RcMake
import RangeLIS.Machine.FinalProg

/-!
# The two programs as a table

`tab` is a table with the 13054 different pairs of `Top.initV` and `Top.progV`, made by the meta program of `RcMake.lean` and checked by the kernel (`tab_good`, `init_rep`, `prog_rep`). `table`: the heap of `tab` is a
`Table` for the two programs of the first theorem.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.First

set_option Elab.async false
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
run_meta TableMake.run `RangeLIS.Ram.First ``Machine.Top.initV ``Machine.Top.progV

/-- **The table of the two programs.** -/
theorem table : Rc.Table tab.heap (.ptr initAt) (.ptr progAt) Machine.Top.init Machine.Top.prog :=
  Rc.Tab.table tab_good (by rw [Machine.Top.init, Machine.Top.tree_val]; exact init_rep) (by rw [Machine.Top.prog, Machine.Top.tree_val]; exact prog_rep)

/-- It has at most `20000` pairs. -/
theorem tab_size : tab.heap.size ≤ 20000 := by
  rw [Rc.Tab.heap, List.size_toArray, ← Rc.Tab.size_eq]
  exact Nat.le_of_ble_eq_true (by decide +kernel)

end RangeLIS.Ram.First
