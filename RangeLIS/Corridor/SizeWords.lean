module

public import RangeLIS.Corridor.AlgDefsAsk
public import RangeLIS.Corridor.WorstDefs

/-!
# Every number in the state of the deterministic range-LIS program

(A job that is not finished is in the state by its result, and not by what it has made so far.

**`Words.state B X P G C W`**: all numbers that the state `W` of `Worst.build/assign/query corridor` stores are small. There are five bounds, because five kinds of numbers grow with different things:

* `B`: everything in the serving snapshot and in the next one, and the cells in the lists `old` and `new`;
* `X`: the positions in the list `log` of the last assignments. They are arguments of the assignments, stored as they came, also if they are outside the array;
* `P`: the period and the number of assignments since the last order;
* `G`: the number of the present period and the stamps, which grow with the number of assignments;
* `C`: the steps that every assignment pays for the job, and the steps of the job that are not paid.

`stored_small` (`SizeMain.lean`) proves it. This file is only the list. Each definition takes one type apart by the pattern of its constructor, so every field occurs, with a condition or with `_`. The
fields with `_` are **values of the array**: the current array, the array in a snapshot, the first component of the keys of a snapshot, the values in `log` and the array that belongs to the job. The
program only compares and copies them. The keys in a *kernel* are different: both components are numbers that the program makes (a height and minus a place), and both have a condition.

**The job** (`Later`) is a pair in Lean: the value that it will have, and the number of unpaid steps. Both have a condition. What a real program stores for a job that is not finished (its stack and
the structures made so far) is not in the type; see `SizeMain.lean`.

The lengths of lists and arrays are not in the list. `Block` occurs at every height: `body` is a recursion on the height, as the type `Body` is.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Corridor.Words

open Alg

/-! ### The static structures -/

/-- A wavelet tree. -/
def wav (B : ℕ) : WavTree → Prop
  | .nil => True
  | .leaf x => x ≤ B
  | .node mid low l r => mid ≤ B ∧ (∀ x ∈ low, x ≤ B) ∧ wav B l ∧ wav B r

def oracle (B : ℕ) : WIdx → Prop
  | ⟨n, tree⟩ => n ≤ B ∧ wav B tree

/-- A key in a kernel: a height, and minus a place in the word. -/
def spot (B : ℕ) (k : Key) : Prop := match ofLex k with
  | (h, p) => |h| ≤ B ∧ |p| ≤ B

def ker (B : ℕ) : Ker → Prop
  | ⟨keys, idx⟩ => (∀ k ∈ keys, spot B k) ∧ oracle B idx

/-- A switch tree. -/
def switch (B : ℕ) : SwTree → Prop
  | .leaf => True
  | .node cut l r => cut ≤ B ∧ switch B l ∧ switch B r

def split (B : ℕ) : Split → Prop
  | ⟨cs, left, right, trees⟩ => (∀ c ∈ cs, c ≤ B) ∧ ker B left ∧ ker B right ∧ ∀ t ∈ trees, switch B t

/-! ### Blocks -/

def word (B : ℕ) (w : Word) : Prop := ∀ h ∈ w, h ≤ B

def leafBody (B : ℕ) : LeafBody → Prop
  | ⟨old, new, live, liveR⟩ => word B old ∧ word B new ∧ ker B live ∧ ker B liveR

/-- A block, with the condition `f` for what is below it. -/
def block {C : Type} (B : ℕ) (f : C → Prop) : Block C → Prop
  | ⟨cnt, d, k, kR, s, sR, b⟩ => cnt ≤ B ∧ d ≤ B ∧ ker B k ∧ ker B kR ∧ split B s ∧ split B sR ∧ f b

/-- What is below a block of height `j`. -/
def body (B : ℕ) : (j : ℕ) → Body j → Prop
  | 0, b => leafBody B b
  | j + 1, l => ∀ b ∈ (show List (Blk j) from l), block B (body B j) b

/-- A block of height `j`, with everything below it. -/
def blk (B j : ℕ) (b : Blk j) : Prop := block B (body B j) b

/-! ### The snapshot -/

/-- A key of a snapshot: a value of the array, and minus its position. -/
def key (B : ℕ) (k : Key) : Prop := match ofLex k with
  | (_, p) => |p| ≤ B

/-- `_arr` is the array of the snapshot. -/
def snap (B : ℕ) : Snap → Prop
  | ⟨n, _arr, keys, j, root⟩ => n ≤ B ∧ (∀ k ∈ keys, key B k) ∧ j ≤ B ∧ blk B (j + 1) root

/-! ### The state between two operations -/

def lists (B G : ℕ) : Worst.Lists → Prop
  | ⟨old, new, stamp, gen⟩ => (∀ x ∈ old, x ≤ B) ∧ (∀ x ∈ new, x ≤ B) ∧ (∀ s ∈ stamp, s ≤ G) ∧ gen ≤ G

/-- An assignment in `log`: its position, and the value. -/
def logged (X : ℕ) : ℕ × Option ℤ → Prop
  | (x, _) => x ≤ X

/-- The next snapshot with its array `_a`, and the steps that are not paid. -/
def job (B C : ℕ) : Later (Snap × Arr) → Prop
  | ⟨(s, _a), unpaid⟩ => snap B s ∧ unpaid ≤ C

/-- **All numbers of the state.** `_arr` is the current array. -/
def state (B X P G C : ℕ) : Worst.State corridor → Prop
  | ⟨inst, _arr, L, log, J, period, budget, age⟩ => snap B inst ∧ lists B G L ∧ (∀ o ∈ log, logged X o) ∧ job B C J ∧ period ≤ P ∧ budget ≤ C ∧ age ≤ P

/-! ### Structures that exist only while a snapshot or a query is made -/

/-- A block before its selectors are made. -/
def pre {C : Type} (B : ℕ) (f : C → Prop) : Pre C → Prop
  | ⟨w, cnt, k, kR, b⟩ => word B w ∧ cnt ≤ B ∧ ker B k ∧ ker B kR ∧ f b

/-- Children of one parent. -/
def kids {C : Type} (B : ℕ) (f : C → Prop) : Kids C → Prop
  | ⟨l, w, cnt⟩ => (∀ b ∈ l, block B f b) ∧ word B w ∧ cnt ≤ B

/-- An edit. -/
def chg (B : ℕ) : Chg → Prop
  | ⟨leaf, k, ins⟩ => leaf ≤ B ∧ key B k ∧ ∀ h, ins = some h → h ≤ B

/-- A run, with the bound `V` for its value. -/
def run (B V : ℕ) : Run → Prop
  | ⟨lo, hi, v⟩ => lo ≤ B ∧ hi ≤ B ∧ |v| ≤ V

def box (B : ℕ) : Box → Prop
  | ⟨x0, x1, z0, z1⟩ => x0 ≤ B ∧ x1 ≤ B ∧ z0 ≤ B ∧ z1 ≤ B

/-- A request: a box with weights. -/
def req (B V : ℕ) : Req → Prop
  | ⟨b, y, runs⟩ => box B b ∧ y ≤ B ∧ ∀ r ∈ runs, run B V r

/-- A tree over runs. A cut is a start, or one behind the last. -/
def sel (B V : ℕ) : Sel → Prop
  | .one r => run B V r
  | .two cut lo hi a b => cut ≤ B + 1 ∧ lo ≤ B ∧ hi ≤ B ∧ sel B V a ∧ sel B V b

/-- A request with its tree. -/
def weighted (B V : ℕ) : Job → Prop
  | ⟨q, t⟩ => req B V q ∧ sel B V t

/-- An answer: a score and a place. -/
def pick (B V : ℕ) : ℤ × ℕ → Prop
  | (s, z) => |s| ≤ V ∧ z ≤ B

/-- A path. -/
def path (B V : ℕ) : Path → Prop
  | ⟨s, bd⟩ => |s| ≤ V ∧ ∀ t ∈ bd, t ≤ B

end RangeLIS.Corridor.Words
