import RangeLIS.PaperText.DBackCube
import RangeLIS.PaperText.CSmallWords

/-!
# Every number in the state of `cubePreW` and `cubeRunW`: the list

**`Sizes.stateW B D σ`**: all numbers in the state `σ` of the program for Theorem 1.1 of paper 1 (copies in the background) are at most `B` (integers: between `-B` and `B`), and the numbers `unpaid` of the jobs are at most `D`.  It continues `Sizes.state` (`CSmallWords.lean`).
The state has the random numbers, the array, the search trees of the tails, and for each block the present copy (`slot`: copy, keys, age), the tree of its cells, and its job.  `cubeW_stored_small` (`CSmallBack.lean`) is the theorem.

This file is only the list.  Each definition takes one type apart by the pattern of its constructor, **with a name for every field**; a name that is not used is an error (`warningAsError`).  The only field without a condition is `_up` of a logged event, a Boolean value (the sign of the change).

* **The log** is an array that is used as a ring.  The condition is for **all** cells of the array, also for old entries that are not in the log any more.
* **`unpaid`** is a number of the cost model: how many steps of the present piece of work are not paid yet.  A machine does not have it; it keeps a program that was stopped, and `cubeRunW` only asks whether this is finished.  It has its own bound `D`, and `D = ⊤` means: no condition.  (The library leaves this field out,
  see `CubeOuter/SizeWords.lean`.)
* **`result`** is what the present piece of work will return.  The condition is for this value.  At a moment in between, the machine has only a part of it, and in addition numbers that exist during the work (the stopped program with its variables and lists).  **This is not covered.**
* As in `CSmallWords.lean`: the lengths of lists and arrays are not in the list, nor numbers that exist only during an operation, nor the parameters (`S`, `M`, `Q`, `rowH`, and here also the budget `cubeBudget` of a round).  `Nums.eye` says less than the other conditions (see there).
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option warningAsError true

namespace RangeLIS.PaperText.Cube.Sizes

open DynLIS.CubeOuter (Words.tree Words.row)
open RangeLIS.Corridor (Later)

variable (B : ℕ) (D : ℕ∞)

/-- A logged event: roots of trees of tails, and the interval or the point. -/
def item {c : Par} : Item (cubeDict c) → Prop
  | .ext t t' a b _up => Words.tree B t ∧ Words.tree B t' ∧ a ≤ B ∧ b ≤ B
  | .loc t p _up => Words.tree B t ∧ pair B p

/-- The log: every cell of its array, the place of the first entry, the number of entries. -/
def ring {α : Type} (f : α → Prop) : Ring α → Prop
  | ⟨a, hd, len⟩ => (∀ x ∈ a, f x) ∧ hd ≤ B ∧ len ≤ B

/-- A piece of work: what it will return, and the steps that are not paid. -/
def piece {α : Type} (f : α → Prop) : Later α → Prop
  | ⟨result, unpaid⟩ => f result ∧ (unpaid : ℕ∞) ≤ D

section
variable (c : Par) (hS : 1 ≤ c.S) (Q : ℕ)

/-- A job: the present piece of work, the log, the counter of the local events. -/
def job : JobW Q (cubeScores c hS) (cubeDict c) → Prop
  | ⟨cur, log, cnt⟩ => piece D (slot B c hS Q) cur ∧ ring B (item B) log ∧ cnt ≤ B

/-- The array, the trees of the tails, the present copies, the trees of the cells, the jobs. -/
def wst : WSt c Q (cubeScores c hS) (cubeDict c) → Prop
  | ⟨A, tl, cp, rw, jb⟩ => (∀ (h : ℕ) (v : ℤ), A[h]? = some (some v) → |v| ≤ B) ∧ (∀ t ∈ tl, Words.tree B t) ∧ (∀ s ∈ cp, slot B c hS Q s) ∧ (∀ r ∈ rw, Words.row B r) ∧ ∀ j ∈ jb, job B D c hS Q j

/-- **All numbers of the state**: the random numbers, and the rest. -/
def stateW : CubeStateW c hS Q → Prop
  | (x, T) => (∀ r ∈ x, r ≤ B) ∧ wst B D c hS Q T

end

end RangeLIS.PaperText.Cube.Sizes
