import RangeLIS.PaperText.CPlanThm
import RangeLIS.CubeOuter.SizeTails
import RangeLIS.CubeBlock.SizeFace

/-!
# Every number in the state of `cubePre` and `cubeRun`: the list

**`Sizes.state B σ`**: all numbers in the state `σ` of the program for `thm:cube-amortised` are at most `B` (integers: between `-B` and `B`).  The state has the random numbers, the array, the search trees of the tails, and for each block
the stored copy (windows of all scales with their trees, companions and structures for the scores), the search tree of the keys and the age.  `cube_stored_small` (`CSmall.lean`) proves it with `B = (n+U+Q+2)^16`, where `Q` is the number of the random numbers.

This file is only the list.  Each definition takes one type apart by the pattern of its constructor, **with a name for every field**: a new field breaks the pattern, and a name that is not used is an error (`warningAsError`).
**No field is left out**: there is no name with `_`.  For the insides of the structures for the scores (`Nums.whole`, `Nums.face`), the trees of the positions (`Nums.segMap`) and the search trees (`Words.tree`, with the size that each node
stores) it is the list of the library (`CubeBlock/SizeNums.lean`, `CubeOuter/SizeWords.lean`), which has a condition for every field too.

**One condition says less than the others**: the two cuts of a strip are stored functions, and `Nums.eye` only asks that each is equal, as a function, to one of three programs with small captured numbers.  So a captured number that changes no result and no number of steps is not seen.
By reading, other conditions reach these numbers: a captured width or height is at most `X` or `Y` of the strip, the left end is `0` here, and the arrays of points are the fields `lo`, `hi` of a stage and `hi` of a leg.  One is left: the array `lo` of the first strip of a leg (`K8.buildS`), which only
the function has.  By reading `K8.cornersS`, each number in it is `1`, or one more than a coordinate of a stored point (`env.src`), so it is small as well.

* Two conditions are a little more than "a stored number is at most `B`": the last column of a window is below `B`, and a layer has at most `B` pivots.  These are the numbers of columns of the trees, and the switches are found among them.
* `Scores` (the contract) has abstract types for its states, so `body`, `win`, `copy`, `slot` have parameters `f1`, `f2` for them.  In `state` these are `short` and `legs`, the lists for the types of `theScores`.
* Not in the list, as in the library: numbers that exist only during an operation, and the lengths of lists and arrays (but see above), although a machine stores the length of an array. A bound for the lengths is open for this program; by reading, each cell is made by a step that is paid.  Weights are not stored; the program computes them again when it needs them.  The parameters `S`, `M`, `Q` are no part of the state.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option warningAsError true

namespace RangeLIS.PaperText.Cube.Sizes

open DynLIS.CubeBlock (Nums.whole Nums.face Nums.segMap)
open DynLIS.CubeOuter (Words.tree)

variable (B : ℕ)

/-! ### Trees -/

/-- The switches of a tree. -/
def sw : Switch.SwT → Prop
  | .leaf => True
  | .node s s' l r => s ≤ B ∧ s' ≤ B ∧ sw l ∧ sw r

/-- A pair of numbers: a pivot, a window, an interval. -/
def pair : ℕ × ℕ → Prop
  | (x, y) => x ≤ B ∧ y ≤ B

/-- A stored tree: the rows (with the condition `f`), their first feasible columns, the switches. -/
def tr {ι : Type} (f : ι → Prop) : Tr ι → Prop
  | ⟨R, J, t⟩ => (∀ x ∈ R, f x) ∧ (∀ j ∈ J, j ≤ B) ∧ sw B t

/-- A tree with its companion and the rows of the companion. -/
def duo : Duo ℕ → Prop
  | ⟨big, small, extra⟩ => tr B (· ≤ B) big ∧ tr B (· ≤ B) small ∧ ∀ x ∈ extra, x ≤ B

/-- The trees of a layer. The rows of the second tree are the pivots; there are at most `B`. -/
def lay : Lay → Prop
  | ⟨first, second⟩ => duo B first ∧ tr B (pair B) second ∧ second.R.size ≤ B

/-! ### Structures for the scores -/

/-- (F1): the strip, the tree of the positions, the window. -/
def short : Short → Prop
  | (s, m, W) => Nums.whole B B s ∧ Nums.segMap B m ∧ pair B W

/-- (F2): the pivots with both sides, and the tree of the positions. -/
def legs : Legs2 → Prop
  | none => True
  | some (s, m) => Nums.face B B s ∧ Nums.segMap B m

/-! ### Windows and copies -/

variable {σ1 σ2 : Type} (f1 : σ1 → Prop) (f2 : σ2 → Prop)

/-- A band `(s₀, s₁, a)`. -/
def band : ℕ × ℕ × ℕ → Prop
  | (s0, s1, a) => s0 ≤ B ∧ s1 ≤ B ∧ a ≤ B

/-- One layer of a long window: its number, its trees, its structure for the scores, the intervals `H_p`. -/
def layer {Q : ℕ} : Fin Q × Lay × σ2 × Array (ℕ × ℕ) → Prop
  | (q, L, s, H) => (q : ℕ) ≤ B ∧ lay B L ∧ f2 s ∧ ∀ I ∈ H, pair B I

def body {Q : ℕ} : Body Q σ1 σ2 → Prop
  | .short t s bs => duo B t ∧ f1 s ∧ ∀ b ∈ bs, band B b
  | .long l => ∀ e ∈ l, layer B f2 e

/-- The window `(α, β)` has the columns `0, …, β`. -/
def span : ℕ × ℕ → Prop
  | (α, β) => α ≤ B ∧ β + 1 ≤ B

/-- A window with its scale. -/
def win {Q : ℕ} : Win Q σ1 σ2 → Prop
  | ⟨D, W, T⟩ => D ≤ B ∧ span B W ∧ body B f1 f2 T

/-- A stored copy. -/
def copy {Q : ℕ} (G : List (Array (Win Q σ1 σ2))) : Prop := ∀ a ∈ G, ∀ w ∈ a, win B f1 f2 w

/-! ### The state -/

section
variable (c : Par) (hS : 1 ≤ c.S) (Q : ℕ)

/-- A block: the copy, the keys, the age. -/
def slot : Slot Q (cubeScores c hS) (cubeDict c) → Prop
  | ⟨G, ks, age⟩ => copy B (short B) (legs B) G ∧ Words.tree B ks ∧ age ≤ B

/-- The array, the trees of the tails, the blocks. -/
def tst : TSt c Q (cubeScores c hS) (cubeDict c) → Prop
  | ⟨A, tl, cp⟩ => (∀ (h : ℕ) (v : ℤ), A[h]? = some (some v) → |v| ≤ B) ∧ (∀ t ∈ tl, Words.tree B t) ∧ ∀ s ∈ cp, slot B c hS Q s

/-- **All numbers of the state**: the random numbers, and the rest. -/
def state : CubeState c hS Q → Prop
  | (x, T) => (∀ r ∈ x, r ≤ B) ∧ tst B c hS Q T

end

end RangeLIS.PaperText.Cube.Sizes
