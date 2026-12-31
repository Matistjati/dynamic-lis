import RangeLIS.Machine.CubeRoomReal

/-!
# The two programs of the second theorem, as trees of `Statement.lean`

`init` and `prog` have the values `initU` (`CubeFinalInit.lean`) and `progV` (`CubeRoomDefs.lean`). All their numbers are at most `2 ^ 1000` (`init_fits`, `prog_fits`); the kernel computes this. So they fit into
the words of the theorem, which have at least 2016 bits.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.CubeFinal

open V

/-- The value as a tree. -/
def tree : V → Final.Tree
  | int z => .num z
  | pair a b => .pair (tree a) (tree b)

theorem tree_val : ∀ v : V, (tree v).val = v
  | int _ => rfl
  | pair a b => congrArg₂ pair (tree_val a) (tree_val b)

/-- All numbers in it are at most `2 ^ 1000`. By the recursor, so that the kernel can compute it: the trees are large, but only few of their parts are different. -/
noncomputable def numsOk (v : V) : Bool := V.rec (fun z => Nat.ble z.natAbs (2 ^ 1000)) (fun _ _ x y => Bool.rec false y x) v

theorem tree_fits {L : ℕ} (hL : 1001 ≤ L) : ∀ v : V, numsOk v = true → (tree v).Fits L
  | int z, h => (Nat.le_of_ble_eq_true h).trans_lt (Nat.pow_lt_pow_right (by norm_num) hL)
  | pair a b, h => by
    change (Bool.rec false (numsOk b) (numsOk a) : Bool) = true at h
    cases ha : numsOk a <;> rw [ha] at h
    · cases h
    · exact ⟨tree_fits hL a ha, tree_fits hL b h⟩

/-- Preprocessing: `(array, (B, d))` to the state. -/
noncomputable def init : Final.Tree := tree CubeRoom.initU
/-- An assignment: `(state, operation)` to `(state, length)`. -/
noncomputable def prog : Final.Tree := tree CubeRoom.progV

theorem init_val : init.val = CubeRoom.initU := tree_val _
theorem prog_val : prog.val = CubeRoom.progV := tree_val _

theorem init_fits {L : ℕ} (hL : 1001 ≤ L) : init.Fits L := tree_fits hL _ (by decide +kernel)
theorem prog_fits {L : ℕ} (hL : 1001 ≤ L) : prog.Fits L := tree_fits hL _ (by decide +kernel)

end RangeLIS.Machine.CubeFinal
