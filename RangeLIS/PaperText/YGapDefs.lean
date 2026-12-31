import RangeLIS.PaperText.MWhole

/-!
# The whole array with assignments that may empty a position: the program

The programs of `thm_cube_text` and `thm_cube_amortised_text` take integers only, so no assignment can empty a position. Here is the reduction that allows it. It uses the program as it is.

**The reduction.** Let `⊥ = -(U+1)`, which is smaller than every value. The program for `n` positions and values up to `U` in absolute value runs the old one for `n+1` positions and values up to `U+1`. Position 1 of the new array
always holds `⊥`. Position `h+1` holds the value of the position `h`, or `⊥` if `h` is empty. So every new position holds an integer, also if `h` is empty at the start, and emptying a position is the assignment of `⊥`. A strictly increasing subsequence has at
most one `⊥`, and one can always put the `⊥` of position 1 in front of one that has none. So the length for the new array is the length for the old one plus 1 (`lis_front`, `YGapLis.lean`).

**What is counted**: making the new array in preprocessing (`frontS`: one step for each position), and one step more for each assignment, for the change of its arguments and of the report.
-/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

/-! ## Arrays and adversaries, when an assignment may empty a position -/

/-- An adversary: a function from the lengths reported so far (the oldest first) to the next assignment `(h, y)`: `A[h] := y`, where `y = none` empties the position. -/
def IsAdvE (n U : ℕ) (adv : List ℕ → ℕ × Option ℤ) : Prop := ∀ r, 1 ≤ (adv r).1 ∧ (adv r).1 ≤ n ∧ ∀ v, (adv r).2 = some v → |v| ≤ U

/-- The array after `i` assignments, if the reported lengths are `r` (as `arrAt`). -/
def arrAtE (A : Arr) (adv : List ℕ → ℕ × Option ℤ) (r : List ℕ) : ℕ → Arr
  | 0 => A
  | i+1 => Function.update (arrAtE A adv r i) (adv (r.take i)).1 (adv (r.take i)).2

namespace Whole

variable (P : Whole.Parts) (c : Par) (hS : 1 ≤ c.S) (Q : ℕ)

/-- One assignment of `cubeRun`, with its report. -/
noncomputable def cubeAssign (x : Array ℕ) (a : ℕ × ℤ) (T : TSt c Q (cubeScores P c hS) (cubeDict P c)) : Steps (TSt c Q (cubeScores P c hS) (cubeDict P c) × ℕ) :=
  assignT (cubeBuilder P c hS Q) (rndOf Q x) (4 * c.S * Q + c.S + 2) a T

theorem cubeRun_succ (T : CubeState P c hS Q) (adv : List ℕ → ℕ × ℤ) (i : ℕ) : cubeRun P c hS Q T adv (i+1) = (do
    let r ← cubeRun P c hS Q T adv i
    let s ← cubeAssign P c hS Q T.1 (adv r.2) r.1
    return (s.1, r.2 ++ [s.2])) := by
  unfold cubeRun cubeAssign; rw [textRun]

theorem cubeRun_zero (T : CubeState P c hS Q) (adv : List ℕ → ℕ × ℤ) : cubeRun P c hS Q T adv 0 = pure (T.2, []) := by
  unfold cubeRun; rw [textRun]

end Whole

namespace Gap

/-- `⊥`, smaller than every value. -/
def bot (U : ℕ) : ℤ := -((U : ℤ) + 1)

/-- What the new array holds for the content `o` of a position. -/
def fill (U : ℕ) (o : Option ℤ) : ℤ := o.getD (bot U)

/-- The new array: `⊥` at position 1, and the content of `h` at position `h+1`. -/
def front (U : ℕ) (A : Arr) : Arr := fun h => if h ≤ 1 then some (bot U) else some (fill U (A (h-1)))

/-- The assignment for the new array. -/
def move (U : ℕ) (a : ℕ × Option ℤ) : ℕ × ℤ := (a.1 + 1, fill U a.2)

/-- The adversary of the new array: it sees the lengths that are larger by 1. -/
def advF (U : ℕ) (adv : List ℕ → ℕ × Option ℤ) (r : List ℕ) : ℕ × ℤ := move U (adv (r.map (· - 1)))

/-- Append the cells for `k` more positions to `b`. The next position is `b.size - 1`. -/
def pushS (U : ℕ) (a : Array (Option ℤ)) : ℕ → Array (Option ℤ) → Steps (Array (Option ℤ))
  | 0, b => do
    tick
    return b
  | k+1, b => do
    tick
    pushS U a k (b.push (some (fill U a[b.size - 1]!)))

/-- **The new array**, from the stored array `a` (cell `h` for position `h`, cell 0 is not used): `⊥` in front, and then one step for each position. -/
def frontS (U n : ℕ) (a : Array (Option ℤ)) : Steps (Array (Option ℤ)) := do
  tick
  pushS U a n #[none, some (bot U)]

variable (P : Whole.Parts) (n U Q : ℕ)

/-- The parameters of the program that is used: `n+1` positions, values up to `U+1`. -/
noncomputable abbrev par : Par := cubePar (n + 1) (U + 1)

theorem par_one : 1 ≤ (par n U).S := cubePar_one _ _

/-! ## Every single assignment -/

/-- **Preprocessing.** -/
noncomputable def preW (ω : Coins (par n U).M Q) (a : Array (Option ℤ)) : Steps (Whole.CubeStateW P (par n U) (par_one n U) Q) := do
  let b ← frontS U n a
  Whole.cubePreW P (par n U) (par_one n U) Q ω b

/-- **One assignment** `A[h] := y`, `a = (h, y)`, with its report. If `y = none`, position `h` becomes empty. -/
noncomputable def assignW (x : Array ℕ) (a : ℕ × Option ℤ) (T : WSt (par n U) Q (Whole.cubeScores P (par n U) (par_one n U)) (Whole.cubeDict P (par n U))) :
    Steps (WSt (par n U) Q (Whole.cubeScores P (par n U) (par_one n U)) (Whole.cubeDict P (par n U)) × ℕ) := do
  tick
  let r ← Whole.cubeAssignW P (par n U) (par_one n U) Q x (move U a) T
  return (r.1, r.2 - 1)

/-- **The run**: the state and the list of the reports after `i` assignments of the adversary. -/
noncomputable def runW (T : Whole.CubeStateW P (par n U) (par_one n U) Q) (adv : List ℕ → ℕ × Option ℤ) :
    ℕ → Steps (WSt (par n U) Q (Whole.cubeScores P (par n U) (par_one n U)) (Whole.cubeDict P (par n U)) × List ℕ)
  | 0 => return (T.2, [])
  | i+1 => do
    let r ← runW T adv i
    let s ← assignW P n U Q T.1 (adv r.2) r.1
    return (s.1, r.2 ++ [s.2])

/-! ## The amortised program -/

/-- **Preprocessing.** -/
noncomputable def pre (ω : Coins (par n U).M Q) (a : Array (Option ℤ)) : Steps (Whole.CubeState P (par n U) (par_one n U) Q) := do
  let b ← frontS U n a
  Whole.cubePre P (par n U) (par_one n U) Q ω b

/-- **One assignment** with its report. If `y = none`, position `h` becomes empty. -/
noncomputable def assign (x : Array ℕ) (a : ℕ × Option ℤ) (T : TSt (par n U) Q (Whole.cubeScores P (par n U) (par_one n U)) (Whole.cubeDict P (par n U))) :
    Steps (TSt (par n U) Q (Whole.cubeScores P (par n U) (par_one n U)) (Whole.cubeDict P (par n U)) × ℕ) := do
  tick
  let r ← Whole.cubeAssign P (par n U) (par_one n U) Q x (move U a) T
  return (r.1, r.2 - 1)

/-- **The run.** -/
noncomputable def run (T : Whole.CubeState P (par n U) (par_one n U) Q) (adv : List ℕ → ℕ × Option ℤ) :
    ℕ → Steps (TSt (par n U) Q (Whole.cubeScores P (par n U) (par_one n U)) (Whole.cubeDict P (par n U)) × List ℕ)
  | 0 => return (T.2, [])
  | i+1 => do
    let r ← run T adv i
    let s ← assign P n U Q T.1 (adv r.2) r.1
    return (s.1, r.2 ++ [s.2])

end Gap

end RangeLIS.PaperText.Cube
