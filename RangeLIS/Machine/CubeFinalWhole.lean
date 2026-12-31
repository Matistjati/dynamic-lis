import RangeLIS.Machine.CubeFinalJoin

/-!
# The second theorem

`whole_lis : WholeLIS`: the LIS of the whole array after every assignment, in `n^(1/3)` steps up to logarithms, with a proved running time on the machine of `Statement.lean`. No hypotheses. What the statement says, and what
it does not say, is written at `WholeLIS` in `CubeFinalStmt.lean`.

The proof:
1. The structure with counted steps, `cubeSpace` (`RangeLIS/CubeSpace`): on a tape that supports the arrays of the run every answer is right and every assignment costs `n^(1/3) polylog` counted steps.
2. Its programs for the machine are made by the translator, with a proof that one counted step takes at most a constant times `L` machine steps, **if** all numbers fit into words and each ordered job costs at most `lim`.
3. These conditions hold on a good tape: `start_ok`, `step_ok` (`CubeFinalJoin.lean`).
4. On each good tape the two programs run within the times and the space: `one_run` (`CubeFinal.lean`), by induction over the assignments (`run_ok`). The space: `CubeRoom.cube_play`.
5. At least the part `1 - n^(-e)` of all tapes is good: `good_tapes` (`CubeFinalTape.lean`). So `wholeLIS_of`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeFinal

/-- **The second theorem.** -/
theorem whole_lis : WholeLIS := wholeLIS_of start_ok step_ok

end RangeLIS.Machine.CubeFinal
