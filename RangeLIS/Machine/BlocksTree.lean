import RangeLIS.Machine.Body
import RangeLIS.Machine.HandKer
import RangeLIS.Machine.HandProd
import RangeLIS.CubeOuter.CutDefs
import RangeLIS.CubeBlock.StoreUnit

/-!
# Shared translation (1): search trees, static LIS by ranks, binary search

The files `Blocks*.lean` translate the block indices of `RangeLIS/CubeBlock` and what they stand on, once, so that every program that uses them can import the result. The program for the whole array
(`CubeOrder.lean`) is one. Import `Blocks.lean`, and do not translate these functions again: Lean refuses two declarations with one name.

This is made by a program, `auto` (`Auto.lean`). Each certificate assumes its condition `Safe`: the numbers fit. That `Safe` holds is proved elsewhere (`BlocksSafe*.lean`), not here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false

/-! `Ordnode` (`Bool.and` and `TreeAlg.searchS` are in `Shared.lean`) -/
auto Ordnode.balanceL Ordnode.balanceR Ordnode.delta Ordnode.ratio Ordnode.singleton Ordnode.size
/-! `RangeLIS.SqrtAlgDefs` -/
auto RangeLIS.SqrtAlg.eraseS RangeLIS.SqrtAlg.glueS RangeLIS.SqrtAlg.insertS RangeLIS.SqrtAlg.rankS RangeLIS.SqrtAlg.splitMaxS RangeLIS.SqrtAlg.splitMinS RangeLIS.SqrtAlg.succS
/-! `RangeLIS.CubeOuter.CutDefs` -/
auto DynLIS.CubeOuter.O2.byKey DynLIS.CubeOuter.O2.byKeyR DynLIS.CubeOuter.O2.oneLayer DynLIS.CubeOuter.O2.push DynLIS.CubeOuter.O2.ranks
/-! `RangeLIS.CubeBlock.StoreUnit` -/
auto DynLIS.CubeBlock.K3.first DynLIS.CubeBlock.K3.last
