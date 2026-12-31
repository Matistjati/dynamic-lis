import RangeLIS.Machine.RcMake
import RangeLIS.Machine.CubeFinalProg

/-!
# The two programs of the second theorem as a table

`tab` is a table with the different pairs of `CubeRoom.initU` and `CubeRoom.progV`, made by the meta program of `RcMake.lean` and checked by the kernel (`tab_good`, `init_rep`, `prog_rep`). `table`: the heap of
`tab` is a `Table` for the two programs `CubeFinal.init`, `CubeFinal.prog`.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Second

set_option Elab.async false
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
run_meta TableMake.run `RangeLIS.Ram.Second ``Machine.CubeRoom.initU ``Machine.CubeRoom.progV

/-- **The table of the two programs.** -/
theorem table : Rc.Table tab.heap (.ptr initAt) (.ptr progAt) Machine.CubeFinal.init Machine.CubeFinal.prog :=
  Rc.Tab.table tab_good (by rw [Machine.CubeFinal.init_val]; exact init_rep) (by rw [Machine.CubeFinal.prog_val]; exact prog_rep)

/-- It has at most `100000` pairs. -/
theorem tab_size : tab.heap.size ≤ 100000 := by
  rw [Rc.Tab.heap, List.size_toArray, ← Rc.Tab.size_eq]
  exact Nat.le_of_ble_eq_true (by decide +kernel)

end RangeLIS.Ram.Second
