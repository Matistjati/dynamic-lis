module

public import RangeLIS.PrefixAlg
public import RangeLIS.WaveletDefs

/-!
# The √N structure with every operation counted (definitions only)

A part of a larger file of the development: only what the theorems and tests of this project use, `rankS`, `memS`,
`succS`, `insertS`, `splitMinS`, `splitMaxS`, `glueS`, `eraseS`, `rankN`, `winN`, `cellVals`, `replayS` and 3 more.
-/

@[expose] public section

namespace RangeLIS.SqrtAlg

open Steps

/-! ### Search trees -/

/-- The number of elements `≤ u`. -/
def rankS (u : ℤ) : Ordnode ℤ → Steps ℕ
  | .nil => do tick; return 0
  | .node _ l y r => do
    tick
    if y ≤ u then
      let q ← rankS u r
      return Ordnode.size l + 1 + q
    else rankS u l

/-- Is `x` an element? -/
def memS (x : ℤ) : Ordnode ℤ → Steps Bool
  | .nil => do tick; return false
  | .node _ l y r => do
    tick
    if x < y then memS x l
    else if y < x then memS x r
    else return true

/-- The least element `≥ z`, and `best` if there is none. -/
def succS (z : ℤ) : Ordnode ℤ → WithTop ℤ → Steps (WithTop ℤ)
  | .nil, best => do tick; return best
  | .node _ l y r, best => do
    tick
    if z ≤ y then succS z l y else succS z r best

/-- Insert `x`. -/
def insertS (x : ℤ) : Ordnode ℤ → Steps (Ordnode ℤ)
  | .nil => do tick; return .node 1 .nil x .nil
  | .node sz l y r => do
    tick
    if x < y then
      let l' ← insertS x l
      return Ordnode.balanceL l' y r
    else if y < x then
      let r' ← insertS x r
      return Ordnode.balanceR l y r'
    else return .node sz l x r

/-- Take the least element out of the tree with root `x` and subtrees `l`, `r`. -/
def splitMinS : Ordnode ℤ → ℤ → Ordnode ℤ → Steps (ℤ × Ordnode ℤ)
  | .nil, x, r => do tick; return (x, r)
  | .node _ ll lx lr, x, r => do
    tick
    let p ← splitMinS ll lx lr
    return (p.1, Ordnode.balanceR p.2 x r)

/-- Take the greatest element out of the tree with root `x` and subtrees `l`, `r`. -/
def splitMaxS : Ordnode ℤ → ℤ → Ordnode ℤ → Steps (Ordnode ℤ × ℤ)
  | l, x, .nil => do tick; return (l, x)
  | l, x, .node _ rl rx rr => do
    tick
    let p ← splitMaxS rl rx rr
    return (Ordnode.balanceL l x p.1, p.2)

/-- One tree from two trees, all elements of the first being smaller. -/
def glueS (l r : Ordnode ℤ) : Steps (Ordnode ℤ) := do
  tick
  match l, r with
  | .nil, r => return r
  | .node sl ll lx lr, .nil => return .node sl ll lx lr
  | .node sl ll lx lr, .node sr rl rx rr =>
    if sr < sl then
      let p ← splitMaxS ll lx lr
      return Ordnode.balanceR p.1 p.2 (.node sr rl rx rr)
    else
      let p ← splitMinS rl rx rr
      return Ordnode.balanceL (.node sl ll lx lr) p.1 p.2

/-- Delete `x`. -/
def eraseS (x : ℤ) : Ordnode ℤ → Steps (Ordnode ℤ)
  | .nil => do tick; return .nil
  | .node _ l y r => do
    tick
    if x < y then
      let l' ← eraseS x l
      return Ordnode.balanceR l' y r
    else if y < x then
      let r' ← eraseS x r
      return Ordnode.balanceL l y r'
    else glueS l r

/-! ### The window oracle of a block -/

/-- The number of the block's points with value `≤ v`. Keys are pairs (value, −position). -/
def rankN (nd : WinNode) (v : ℤ) : Steps ℕ := do
  tick
  ofPair (bsearch (fun i => decide (v < (ofLex (nd.keys.getD i (toLex (v, 0)))).1)) 0 nd.keys.size)

/-- The longest increasing subsequence of the block with values in `(u, v]`: the points with these values are
consecutive in key order, and one query of the static oracle answers for them. -/
def winN (nd : Option WinNode) (u v : ℤ) : Steps ℤ := do
  tick
  match nd with
  | none => return 0
  | some nd =>
    let i ← rankN nd u
    let j ← rankN nd v
    if i < j then
      let a ← wQuery nd.idx i (j - 1)
      return (a : ℤ)
    else return 0

/-! ### The state -/

/-- The present values of the `len` cells from `lo` on. -/
def cellVals (A : Array (Option ℤ)) : ℕ → ℕ → Steps (List ℤ)
  | _, 0 => do tick; return []
  | lo, len + 1 => do
    tick
    let r ← cellVals A (lo + 1) len
    return match A.getD lo none with
      | some v => v :: r
      | none => r

/-! ### The replay of a block -/

/-- Process the values of `l` one by one: `z` replaces the least tail `≥ z`, or is added if there is none. Every
value that is inserted or deleted is put in front of `ev`. -/
def replayS : List ℤ → Ordnode ℤ → List ℤ → Steps (Ordnode ℤ × List ℤ)
  | [], t, ev => do tick; return (t, ev)
  | z :: l, t, ev => do
    tick
    let q ← succS z t ⊤
    match q with
    | ⊤ =>
      let t' ← insertS z t
      replayS l t' (z :: ev)
    | (s : ℤ) =>
      let t1 ← eraseS s t
      let t' ← insertS z t1
      replayS l t' (s :: z :: ev)

/-! ### Applying the changes -/

/-- One pair, applied to a tails tree. -/
def changeS (del : Bool) (α : ℤ) (β : WithTop ℤ) (t : Ordnode ℤ) : Steps (Ordnode ℤ) := do
  tick
  if del then
    let t' ← eraseS α t
    match β with
    | ⊤ => return t'
    | (u : ℤ) => insertS u t'
  else
    let t' ← match β with
      | ⊤ => pure t
      | (u : ℤ) => eraseS u t
    insertS α t'

/-! ### Preprocessing -/

/-- `⌊√n⌋`, by binary search. -/
def rootS (n : ℕ) : Steps ℕ := do
  tick
  ofPair (bsearch (fun s => decide (n < (s + 1) * (s + 1))) 0 (n + 1))

end RangeLIS.SqrtAlg

namespace RangeLIS

open Steps SqrtAlg

/-! ### Balanced blocks

An assignment passes `n / b` blocks for `log³ n` steps each and builds one again for `b log² n` steps. The two are
balanced for `b ≈ √(n log n)`. -/

/-- `⌊log₂ n⌋`, by halving. -/
def log2S (n : ℕ) : Steps ℕ := do
  tick
  if n ≤ 1 then return 0
  else
    let r ← log2S (n / 2)
    return r + 1
termination_by n
decreasing_by omega

end RangeLIS
