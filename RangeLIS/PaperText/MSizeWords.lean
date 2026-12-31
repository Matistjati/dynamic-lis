import RangeLIS.PaperText.CSmallBackWords
import RangeLIS.PaperText.MWhole

/-!
# Every number in the state of the program of the text (`partsT`): the list

It is the list of `CSmallWords.lean` and `CSmallBackWords.lean`, with the structures of `scoresT` for the scores. **`Whole.Sizes.state B σ`**: all numbers in the state `σ` of `Whole.cubePre partsT`, `Whole.cubeRun partsT`
are at most `B` (integers: between `-B` and `B`). **`Whole.Sizes.stateW B D σ`**: the same for `Whole.cubePreW partsT`, `Whole.cubeRunW partsT`, and the numbers `unpaid` of the jobs are at most `D`.

The parts that do not depend on the scores (trees, windows, copies, the log, a piece of work) are taken from there, with their remarks: what is in the list, what is not (lengths of lists and arrays, numbers that exist only during
an operation, the parameters), and the one condition that says less than the others (`Nums.eye`).

New is only `legs`: the state of a layer with the legs `legsT` is the library's type `K9.Face Nums.LegS`, **without a search tree of the positions beside it**. `Nums.face` is the library's list for it: the pivots, and for both sides the
sources, the static scores, the present points, the strips with their stores and cuts, the selectors, and the stores of the changes. Every pattern has a name for each field, and a name that is not used is an error.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option warningAsError true

namespace RangeLIS.PaperText.Cube.Whole.Sizes

open RangeLIS.PaperText.Cube.Sizes
open DynLIS.CubeBlock (Nums.face Nums.LegS K9.Face)
open DynLIS.CubeOuter (Words.tree Words.row)

/-- The state of a layer in `scoresT`. -/
abbrev LegsN : Type := Option (K9.Face Nums.LegS)

variable (B : ℕ)

/-- (F2): the pivots with both sides. -/
def legs : LegsN → Prop
  | none => True
  | some s => Nums.face B B s

section
variable (c : Par) (hS : 1 ≤ c.S) (Q : ℕ)

/-- A block: the copy, the keys, the age. -/
def slot : Slot Q (cubeScores partsT c hS) (cubeDict partsT c) → Prop
  | ⟨G, ks, age⟩ => copy B (short B) (legs B) G ∧ Words.tree B ks ∧ age ≤ B

/-- The array, the trees of the tails, the blocks. -/
def tst : TSt c Q (cubeScores partsT c hS) (cubeDict partsT c) → Prop
  | ⟨A, tl, cp⟩ => (∀ (h : ℕ) (v : ℤ), A[h]? = some (some v) → |v| ≤ B) ∧ (∀ t ∈ tl, Words.tree B t) ∧ ∀ s ∈ cp, slot B c hS Q s

/-- **All numbers of the state**: the random numbers, and the rest. -/
def state : CubeState partsT c hS Q → Prop
  | (x, T) => (∀ r ∈ x, r ≤ B) ∧ tst B c hS Q T

end

/-! ### Copies in the background -/

variable (D : ℕ∞)

/-- A logged event: roots of trees of tails, and the interval or the point. -/
def item {c : Par} : Item (cubeDict partsT c) → Prop
  | .ext t t' a b _up => Words.tree B t ∧ Words.tree B t' ∧ a ≤ B ∧ b ≤ B
  | .loc t p _up => Words.tree B t ∧ pair B p

section
variable (c : Par) (hS : 1 ≤ c.S) (Q : ℕ)

/-- A job: the present piece of work, the log, the counter of the local events. -/
def job : JobW Q (cubeScores partsT c hS) (cubeDict partsT c) → Prop
  | ⟨cur, log, cnt⟩ => piece D (slot B c hS Q) cur ∧ ring B (item B) log ∧ cnt ≤ B

/-- The array, the trees of the tails, the present copies, the trees of the cells, the jobs. -/
def wst : WSt c Q (cubeScores partsT c hS) (cubeDict partsT c) → Prop
  | ⟨A, tl, cp, rw, jb⟩ => (∀ (h : ℕ) (v : ℤ), A[h]? = some (some v) → |v| ≤ B) ∧ (∀ t ∈ tl, Words.tree B t) ∧ (∀ s ∈ cp, slot B c hS Q s) ∧ (∀ r ∈ rw, Words.row B r) ∧ ∀ j ∈ jb, job B D c hS Q j

/-- **All numbers of the state**: the random numbers, and the rest. -/
def stateW : CubeStateW partsT c hS Q → Prop
  | (x, T) => (∀ r ∈ x, r ≤ B) ∧ wst B D c hS Q T

end

end RangeLIS.PaperText.Cube.Whole.Sizes
