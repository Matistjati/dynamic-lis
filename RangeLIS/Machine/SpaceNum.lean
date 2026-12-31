import RangeLIS.Machine.FinalProg
import RangeLIS.Machine.SpaceAssign

/-!
# How many pairs the programs have

The space bound of `SpaceMain.lean` contains the numbers of pairs of the two programs and of three of their parts. Each is at most `10 ^ 9`. The kernel computes them; this is quick, although
the programs have 25 million pairs, because equal parts are computed only once.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.Space

open V RangeLIS.Corridor

/-- `V.pairs` by the recursor, so that the kernel can compute it for the programs. -/
noncomputable def pairsK (v : V) : ℕ := V.rec (fun _ => 0) (fun _ _ x y => Nat.add (Nat.add x y) 1) v

theorem pairsK_eq : ∀ v : V, pairsK v = v.pairs
  | int _ => rfl
  | pair a b => by
    change Nat.add (Nat.add (pairsK a) (pairsK b)) 1 = _
    rw [pairsK_eq a, pairsK_eq b]; rfl

theorem init_pairs : Top.initV.pairs ≤ 10 ^ 9 := by rw [← pairsK_eq]; decide +kernel
theorem prog_pairs : Top.progV.pairs ≤ 10 ^ 9 := by rw [← pairsK_eq]; decide +kernel
theorem order_pairs : (C.RangeLIS.Machine.orderT.code (lK := stateK)).pairs ≤ 10 ^ 9 := by rw [← pairsK_eq]; decide +kernel
theorem take_pairs : takeC.pairs ≤ 10 ^ 9 := by rw [← pairsK_eq]; decide +kernel
theorem go_pairs : (LaterRule.goC stateK).pairs ≤ 10 ^ 9 := by rw [← pairsK_eq]; decide +kernel

theorem tree_pairs : ∀ t : Final.Tree, t.val.pairs = t.pairs
  | .num _ => rfl
  | .pair a b => by simp only [Final.Tree.val, V.pairs, Final.Tree.pairs, tree_pairs a, tree_pairs b]

theorem init_small : Top.init.pairs ≤ 10 ^ 9 := by rw [Top.init, ← tree_pairs, Top.tree_val]; exact init_pairs
theorem prog_small : Top.prog.pairs ≤ 10 ^ 9 := by rw [Top.prog, ← tree_pairs, Top.tree_val]; exact prog_pairs

end RangeLIS.Machine.Space
