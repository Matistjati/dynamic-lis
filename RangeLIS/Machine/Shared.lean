import RangeLIS.Machine.Auto
import RangeLIS.TreeAlgDefs
import RangeLIS.Renew

/-!
# Translations that several programs use

`auto` (`Auto.lean`) translates what a function calls when it meets it first. If two programs in files that do not import each other call the same function, both files get a translation of it, and Lean refuses to
import both files. The functions of this kind that the program of the first theorem (`TypeRec.lean`, `RecWorst.lean`), the merge-sort tree (`HandTree.lean`), the block indices (`BlocksTree.lean`) and the program of the second theorem
(`CubeOrder.lean`) share are translated here, once. When Lean says "environment already contains `RangeLIS.Machine.C…`", add the function to this list.

No claims beyond the certificates; their conditions `Safe` are proved where they are used.
-/

set_option autoImplicit false

auto Bool.and Option.getD RangeLIS.TreeAlg.searchS RangeLIS.log2S RangeLIS.Renew.cells
