module

public import RangeLIS.TreeAlgDefs
public import RangeLIS.Corridor.Spec

/-!
# Deterministic range-LIS by corridors: the static structures, counted (definitions only)

Every function returns its steps (`RangeLIS/CostModel.lean`). Proofs: `FrozenKer.lean`, `FrozenVal*.lean`,
`FrozenCost*.lean`.

**The kernel of a word.** The word is read as an array of heights. Its transfer `T w x z` is a window of values of this array,
so `Ker` is the node of `WaveletDefs.lean` (the heights in sorted order, and the static oracle of their places in the word)
and one question is `winN`: two binary searches and one query of the oracle.

**The selector of two words `u`, `v`.** `splitBest` finds the best `t` in an interval for `T u x t + T v t y`. The *candidates*
are `0` and all heights of `u` and `v` in sorted order (`cs`, here they stay). Between two candidates the score does not change.
For every candidate `cs[j]` as the end `y` there is one *switch tree* over all candidates (`trees[j]`). A node stands for the
candidates `a, …, b`, its children for the two halves; the bounds are not stored. For a start `cs[i]`, `i ≤ a`, the best
candidate of the node is in the right child if `i ≥ cut`, otherwise in the left one.

When the end moves from `cs[j]` to `cs[j + 1]`, the numbers `T v t y` rise by one for the candidates `s, …, j` and by
nothing for the others. A switch changes only if its node contains two candidates that are treated differently; `swRepair`
makes these nodes anew and shares the others with the old version.
-/

@[expose] public section

namespace RangeLIS.Corridor

open Steps SqrtAlg TreeAlg

/-! ### The kernel -/

/-- The static structure of a word: its heights in sorted order, and the static oracle of their places in the word. -/
abbrev Ker : Type := WinNode

/-- **Build** the kernel of a word. -/
def kerBuild (w : Word) : Steps Ker := do
  tick
  let m ← lenL w
  let l ← mapL (fun h : ℕ => (some (h : ℤ) : Option ℤ)) w
  let a ← toArrayL l
  mkWin a 0 m

/-- **Ask** for `T w x z`. -/
def kerAt (K : Ker) (x z : ℕ) : Steps ℤ := do
  tick
  winN (some K) (x : ℤ) (z : ℤ)

/-! ### Switch trees -/

/-- A switch tree. `node cut l r`: for the starts from number `cut` on the best candidate is in `r`, before that in `l`. -/
inductive SwTree where
  | leaf
  | node (cut : ℕ) (l r : SwTree)

/-- The best candidate for the start number `i` in a tree over the candidates `a, …, b`. -/
def swArg : SwTree → ℕ → ℕ → ℕ → Steps ℕ
  | .leaf, a, _, _ => do tick; return a
  | .node cut l r, a, b, i => do
    tick
    if i < cut then swArg l a ((a + b) / 2) i else swArg r ((a + b) / 2 + 1) b i

/-- The score of candidate `k` for the start number `i` and the end number `j`. -/
def swScore (cs : Array ℕ) (A B : Ker) (i k j : ℕ) : Steps ℤ := do
  tick
  let s ← kerAt A (cs.getD i 0) (cs.getD k 0)
  let t ← kerAt B (cs.getD k 0) (cs.getD j 0)
  return s + t

/-- For the start number `i`: is the best candidate of `r` (over `m + 1, …, b`) strictly better than the best of `l` (over
`a, …, m`)? -/
def swBeats (cs : Array ℕ) (A B : Ker) (l r : SwTree) (a m b j i : ℕ) : Steps Bool := do
  tick
  let kl ← swArg l a m i
  let kr ← swArg r (m + 1) b i
  let s ← swScore cs A B i kl j
  let t ← swScore cs A B i kr j
  return decide (s < t)

/-- The node over the candidates `a, …, b` with the subtrees `l` and `r`, for the end number `j`. -/
def swLink (cs : Array ℕ) (A B : Ker) (l r : SwTree) (a b j : ℕ) : Steps SwTree := do
  tick
  let cut ← TreeAlg.searchS (swBeats cs A B l r a ((a + b) / 2) b j) 0 (a + 1)
  return .node cut l r

/-- The tree over the candidates `a, …, b` for the end number `j`. -/
def swBuild (cs : Array ℕ) (A B : Ker) (j a b : ℕ) : Steps SwTree := do
  tick
  if a < b then
    let l ← swBuild cs A B j a ((a + b) / 2)
    let r ← swBuild cs A B j ((a + b) / 2 + 1) b
    swLink cs A B l r a b j
  else return .leaf
termination_by b - a
decreasing_by all_goals omega

/-- The tree for the end number `j`, from a tree whose numbers `T v t y` differ from those for `j` by a constant on each of
`t < s`, `s ≤ t < e` and `e ≤ t` (candidate numbers). Only nodes that contain a border are made anew. -/
def swRepair (cs : Array ℕ) (A B : Ker) (j s e : ℕ) : SwTree → ℕ → ℕ → Steps SwTree
  | .leaf, _, _ => do tick; return .leaf
  | .node cut l r, a, b => do
    tick
    if (a < s ∧ s ≤ b) ∨ (a < e ∧ e ≤ b) then
      let l' ← swRepair cs A B j s e l a ((a + b) / 2)
      let r' ← swRepair cs A B j s e r ((a + b) / 2 + 1) b
      swLink cs A B l' r' a b j
    else return .node cut l r

/-- Does `T v t y` rise at candidate `k` when the end moves from number `j` to number `j + 1`? -/
def swRise (cs : Array ℕ) (B : Ker) (j k : ℕ) : Steps Bool := do
  tick
  let s ← kerAt B (cs.getD k 0) (cs.getD j 0)
  let t ← kerAt B (cs.getD k 0) (cs.getD (j + 1) 0)
  return decide (s < t)

/-- The trees over the candidates `0, …, M` for the end numbers `j + 1, …, j + cnt`, from the tree for `j`. -/
def swVersions (cs : Array ℕ) (A B : Ker) (M : ℕ) : ℕ → ℕ → SwTree → Steps (List SwTree)
  | 0, _, _ => do tick; return []
  | cnt + 1, j, t => do
    tick
    let s ← TreeAlg.searchS (swRise cs B j) 0 (j + 1)
    let t' ← swRepair cs A B (j + 1) s (j + 1) t 0 M
    let r ← swVersions cs A B M cnt (j + 1) t'
    return t' :: r

/-! ### The selector -/

/-- The selector of two words: the candidates, the two kernels, and a switch tree for every candidate as the end. -/
structure Split where
  cs : Array ℕ
  left : Ker
  right : Ker
  trees : Array SwTree

/-- **Build** the selector of the words `u` and `v`. -/
def splitBuild (u v : Word) : Steps Split := do
  tick
  let A ← kerBuild u
  let B ← kerBuild v
  let l ← appendL u v
  let M ← lenL l
  let srt ← ofPair (msort (fun x y : ℕ => decide (x ≤ y)) M l)
  let cs ← toArrayL (0 :: srt)
  let t ← swBuild cs A B 0 0 M
  let ts ← swVersions cs A B M M 0 t
  let trees ← toArrayL (t :: ts)
  return ⟨cs, A, B, trees⟩

/-- The number of the last candidate `≤ x`. -/
def swRank (cs : Array ℕ) (x : ℕ) : Steps ℕ := do
  tick
  let r ← ofPair (bsearch (fun k => decide (x < cs.getD k 0)) 0 cs.size)
  return r - 1

/-- The better of two answers (score, candidate); the first one if they are equal. -/
def swBetter : Option (ℤ × ℕ) → Option (ℤ × ℕ) → Option (ℤ × ℕ)
  | none, r => r
  | some x, none => some x
  | some x, some y => if x.1 < y.1 then some y else some x

/-- The best score and the least best candidate in `p, …, q` in a tree over `a, …, b`, for the start number `i` and the end
number `j`; `none` if there is no such candidate. -/
def swVisit (cs : Array ℕ) (A B : Ker) (i j p q : ℕ) : SwTree → ℕ → ℕ → Steps (Option (ℤ × ℕ))
  | .leaf, a, _ => do
    tick
    if p ≤ a ∧ a ≤ q then
      let s ← swScore cs A B i a j
      return some (s, a)
    else return none
  | .node cut l r, a, b => do
    tick
    if b < p ∨ q < a then return none
    else if p ≤ a ∧ b ≤ q then
      let k ← swArg (.node cut l r) a b i
      let s ← swScore cs A B i k j
      return some (s, k)
    else
      let x ← swVisit cs A B i j p q l a ((a + b) / 2)
      let y ← swVisit cs A B i j p q r ((a + b) / 2 + 1) b
      return swBetter x y

/-- **Ask** for the maximum of `T u x t + T v t y` over `max lo x ≤ t ≤ min hi y` and its least maximiser. -/
def splitBest (S : Split) (x y lo hi : ℕ) : Steps (ℤ × ℕ) := do
  tick
  if min hi y < max lo x then return (0, max lo x)
  else
    let i ← swRank S.cs x
    let j ← swRank S.cs y
    let p ← swRank S.cs (max lo x)
    let q ← swRank S.cs (min hi y)
    let r ← swVisit S.cs S.left S.right i j p q (S.trees.getD j .leaf) 0 (S.cs.size - 1)
    match r with
    | none => return (0, max lo x)
    | some (s, k) => return (s, max (max lo x) (S.cs.getD k 0))

end RangeLIS.Corridor
