import RangeLIS.Machine.RcMake
import RangeLIS.Machine.BelowRoomInit

/-!
# The two programs of the third theorem as a table

The programs `BelowRoom.initV K e a c` and `BelowRoom.progV K e a c` contain four numbers; everything else in them is fixed. `tab` is one table with four marks in their places, made by the meta program of `RcMake.lean` and
checked by the kernel (`tab_good`, `init_rep`, `prog_rep`). `table`: for all `K e a c`, the heap of `tab.fill (mark K e a c)` is a `Table` for the two programs.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Third

open RangeLIS.Machine.BelowRoom (initV progV)

set_option Elab.async false
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
run_meta TableMake.runWith `RangeLIS.Ram.Third ``initV ``progV

/-- **The table of the two programs**, with the four numbers filled in. -/
theorem table {K e a c : ℕ} {I P : Final.Tree} (hI : I.val = initV K e a c) (hP : P.val = progV K e a c) : Rc.Table (tab.fill (Rc.mark K e a c)).heap (.ptr initAt) (.ptr progAt) I P :=
  Rc.Tab.table ((Rc.Tab.good_fill _ _ _ _).trans tab_good) (hI ▸ init_rep K e a c) (hP ▸ prog_rep K e a c)

/-- It has at most `200000` pairs. -/
theorem tab_size (f : ℤ → ℤ) : (tab.fill f).heap.size ≤ 200000 := by
  rw [Rc.Tab.heap_fill, Rc.Tab.heap, List.size_toArray, ← Rc.Tab.size_eq]
  exact Nat.le_of_ble_eq_true (by decide +kernel)

end RangeLIS.Ram.Third
