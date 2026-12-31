module

public import RangeLIS.CubeOuter.SlowDefs
public import RangeLIS.CubeOuter.Algorithm
public import RangeLIS.CubeBlock.SizeNums

/-!
# Every number in the state of `cubeSlow`: the list (part 1; part 2 is `RangeLIS/CubeSpace/SizeWords.lean`)

**`Words.chain B C A E g`**: all numbers that the chain `g` of `cubeSlow` stores are between `-B` and `B`, except the budget of a round, which is at
most `E`, and the insides of the leg and short indices (`inside`), for which the bounds are `C` and `A`. The theorem is `Words.stored_small`
(`RangeLIS/CubeSpace/SizeClosed.lean`).

This file is only the list. Each definition takes one type apart by the pattern of its constructor, so every field occurs, with a condition or with
`_`. The fields with `_` are:

* `unpaid` of a job (`Later`): the steps of the job that are not yet paid. It is a counter of the cost model; the program does not have the number,
  it only sees whether it is 0.
* Boolean values (`add` in an item).

Lengths of lists and arrays are not in the list; the sizes that the program stores are (`Row.size`, `Tr.node`, `Row.pair`, and the sizes in the
search trees). Values of the array are in the list: they are at most the bound that the program is told.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Words

open WaveLIS CubeBlock
open RangeLIS.Corridor (Later)

/-! ### The types of the program -/

/-- The type of the states of a record of operations. -/
abbrev stateOf {F : Type → Type} {σ : Type} (_ : F σ) : Type := σ

/-- The legs of one layer. -/
abbrev LegT : Type := K9.Face (stateOf sideOps)

/-- A short transfer. -/
abbrev ShortT : Type := K9.Whole (stateOf (stripOps domOps))

/-- A block. -/
abbrev BlockT : Type := O5.Table (Layer LegT RowTree) (ShortPart ShortT RowTree)

/-- The list is `RangeLIS/CubeBlock/SizeNums.lean`. `C` is for all numbers but the sums in the stores of weighted cells, `A` for these sums, which grow
with every change of the index. Both are larger than the bound `B` of the outer fields, because the grid of an index has about `n²` lines. What an
index is made of, how many changes it gets, and the two bounds: `SizeMade.lean`. -/
def inside (C A : ℤ) : LegT ⊕ ShortT → Prop
  | .inl s => CubeBlock.Nums.face C A s
  | .inr s => CubeBlock.Nums.whole C A s

variable (B C A : ℤ)

/-! ### Small pieces -/

def opt : Option ℤ → Prop
  | none => True
  | some v => |v| ≤ B

def pt : Point → Prop
  | (x, y) => |x| ≤ B ∧ |y| ≤ B

def win : Win → Prop
  | ⟨a, b, k⟩ => opt B a ∧ opt B b ∧ (k : ℤ) ≤ B

def jump : Jump → Prop
  | ⟨first, stop⟩ => |first| ≤ B ∧ opt B stop

/-- A search tree. Every node has the size of its subtree. -/
def tree : Ordnode ℤ → Prop
  | .nil => True
  | .node s l y r => (s : ℤ) ≤ B ∧ tree l ∧ |y| ≤ B ∧ tree r

/-- A row tree. -/
def rowTree : RowTree → Prop
  | .nil => True
  | .leaf v => |v| ≤ B
  | .node lo hi strict weak l r => |lo| ≤ B ∧ |hi| ≤ B ∧ opt B strict ∧ opt B weak ∧ rowTree l ∧ rowTree r

/-! ### Layers, short windows, and the table of a block -/

section Parts

variable {α σ : Type} (f : σ → Prop)

def front : Front σ RowTree → Prop
  | ⟨legs, ps, t1, n1⟩ => f legs ∧ (∀ p ∈ ps, pt B p) ∧ rowTree B t1 ∧ rowTree B n1

def layer : Layer σ RowTree → Prop
  | ⟨fr, nums, numA, base, news, newA, t2⟩ => front B f fr ∧ (∀ i ∈ nums, |i| ≤ B) ∧ (∀ i ∈ numA, |i| ≤ B) ∧ (∀ v ∈ base, |v| ≤ B) ∧
      (∀ v ∈ news, |v| ≤ B) ∧ (∀ v ∈ newA, |v| ≤ B) ∧ rowTree B t2

def shortPart : ShortPart σ RowTree → Prop
  | ⟨s, vals, base, news, newA, t, n⟩ => f s ∧ (∀ v ∈ vals, |v| ≤ B) ∧ (∀ v ∈ base, |v| ≤ B) ∧ (∀ v ∈ news, |v| ≤ B) ∧ (∀ v ∈ newA, |v| ≤ B) ∧
      rowTree B t ∧ rowTree B n

/-- A tree that is searched by number, with the condition `g` for its leaves. -/
def tr (g : α → Prop) : O5.Tr α → Prop
  | .nil => True
  | .leaf x => g x
  | .node s l r => (s : ℤ) ≤ B ∧ tr g l ∧ tr g r

end Parts

variable {LT ST : Type} (fl : LT → Prop) (fs : ST → Prop)

def room : Room (Layer LT RowTree) (ShortPart ST RowTree) → Prop
  | ⟨w, short, layers⟩ => win B w ∧ (∀ s ∈ short, shortPart B fs s) ∧ ∀ s ∈ layers, layer B fl s

/-- The rooms of one scale. -/
def scale : O5.Row (Layer LT RowTree) (ShortPart ST RowTree) → Prop
  | ⟨k, size, t⟩ => (k : ℤ) ≤ B ∧ (size : ℤ) ≤ B ∧ tr B (room B fl fs) t

/-- A block. -/
def block (s : BlockT) : Prop := ∀ R ∈ s, scale B (fun i => inside C A (.inl i)) (fun i => inside C A (.inr i)) R

/-! ### The chain of blocks -/

/-- The cells of a block. -/
def row : Slow.Row → Prop
  | .cell o => opt B o
  | .pair h l r => (h : ℤ) ≤ B ∧ row l ∧ row r

/-- A logged event. -/
def item : Slow.Item → Prop
  | .inner t x v _add => tree B t ∧ (x : ℤ) ≤ B ∧ |v| ≤ B
  | .outer t t' I _add => tree B t ∧ tree B t' ∧ jump B I

/-- What a piece of work leaves. -/
def stage : Slow.Stage BlockT → Prop
  | ⟨st, rest⟩ => block B C A st ∧ ∀ e ∈ rest, item B e

/-- A job: the condition is for the value that it will have. -/
def later {α : Type} (g : α → Prop) : Later α → Prop
  | ⟨result, _unpaid⟩ => g result

def job : Slow.Job BlockT → Prop
  | ⟨now, back⟩ => later (stage B C A) now ∧ ∀ e ∈ back, item B e

def slot : Slow.Slot BlockT → Prop
  | ⟨st, cells, seen, j⟩ => block B C A st ∧ row B cells ∧ (seen : ℤ) ≤ B ∧ job B C A j

/-- **The state of `cubeSlow`.** `L` bounds the budget of a round. -/
def chain (L : ℕ) : Slow.Chain BlockT → Prop
  | ⟨bound, E, cells, tails, slots⟩ => (bound : ℤ) ≤ B ∧ E ≤ L ∧ (∀ o ∈ cells, opt B o) ∧ (∀ t ∈ tails, tree B t) ∧
      ∀ o ∈ slots, ∀ s, o = some s → slot B C A s

/-! ### A larger bound -/

variable {B} {B' : ℤ} (hB : B ≤ B')

theorem opt_iff {o : Option ℤ} : opt B o ↔ ∀ v, o = some v → |v| ≤ B := by cases o <;> simp [opt]

include hB

theorem opt.mono {o : Option ℤ} (h : opt B o) : opt B' o := opt_iff.2 fun v hv => (opt_iff.1 h v hv).trans hB

theorem jump.mono : ∀ {I : Jump}, jump B I → jump B' I
  | ⟨_, _⟩, h => ⟨h.1.trans hB, h.2.mono hB⟩

end DynLIS.CubeOuter.Words
