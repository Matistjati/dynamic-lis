module

public import RangeLIS.Corridor.AlgDefsBase

/-!
# The algorithm, counted (7): the snapshot tree (constructor of `Block`, `Block::capture`, `Index::capture`)

The present cells in the order of `(value, −position)`, one leaf each, and an empty leaf before, between and behind them. From the bottom
up, every `K` consecutive blocks become the children of a block one height above (the last block of a height may have fewer), until at most
`K` are left; these are the children of the root.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

variable {C α : Type}

/-- `flip n w ++ acc`. -/
def flipS (n : ℕ) : Word → Word → Steps Word
  | [], acc => do tick; return acc
  | h :: w, acc => do tick; flipS n w ((n + 1 - h) :: acc)

/-- A block with its word, before its selectors are made. -/
structure Pre (C : Type) where
  word : Word
  cnt : ℕ
  ker : Ker
  kerR : Ker
  body : C

/-- A leaf with the word `w` (empty, or one point). -/
def leafPre (n : ℕ) (w : Word) : Steps (Pre LeafBody) := do
  tick
  let k ← kerBuild w
  let r ← flipS n w []
  let k' ← kerBuild r
  return ⟨w, 1, k, k', ⟨w, w, k, k'⟩⟩

/-- All leaves, from the points in key order. -/
def leaves (n : ℕ) : List Pt → Steps (List (Pre LeafBody))
  | [] => do
    tick
    let g ← leafPre n []
    return [g]
  | p :: ps => do
    tick
    let g ← leafPre n []
    let q ← leafPre n [p.1 + 1]
    let r ← leaves n ps
    return g :: q :: r

/-- Children of one parent, with their words and their number of leaves. -/
structure Kids (C : Type) where
  list : List (Block C)
  word : Word
  cnt : ℕ

/-- Make the selectors of consecutive children: forward against the words behind, backward against the word `pre` before. -/
def sealKids (n : ℕ) : List (Pre C) → Word → Steps (Kids C)
  | [], _ => do tick; return ⟨[], [], 0⟩
  | b :: bs, pre => do
    tick
    let pre' ← appendL pre b.word
    let r ← sealKids n bs pre'
    let s ← splitBuild b.word r.word
    let u ← flipS n b.word []
    let v ← flipS n pre []
    let s' ← splitBuild u v
    let w ← appendL b.word r.word
    return ⟨⟨b.cnt, 0, b.ker, b.kerR, s, s', b.body⟩ :: r.list, w, b.cnt + r.cnt⟩

/-- One block above the given ones. -/
def nodePre (n : ℕ) (bs : List (Pre C)) : Steps (Pre (List (Block C))) := do
  tick
  let r ← sealKids n bs []
  let k ← kerBuild r.word
  let u ← flipS n r.word []
  let k' ← kerBuild u
  return ⟨r.word, r.cnt, k, k', r.list⟩

/-- Cut a list into pieces of `K` cells; `fuel` at least their number. -/
def chunks (K : ℕ) : ℕ → List α → Steps (List (List α))
  | 0, _ => do tick; return []
  | fuel + 1, l => do
    tick
    if l.isEmpty then return []
    else
      let u ← takeL K l
      let v ← dropL K l
      let r ← chunks K fuel v
      return u :: r

/-- The blocks of height `j`. -/
def level (n K : ℕ) : (j : ℕ) → List (Pre LeafBody) → Steps (List (Pre (Body j)))
  | 0, l => do tick; return l
  | j + 1, l => do
    tick
    let r ← level n K j l
    let m ← lenL r
    let cs ← chunks K m r
    traverseL (nodePre n) cs

/-- How often `m` blocks are grouped until at most `K` are left; `fuel ≥ m` suffices for `K ≥ 2`. -/
def heightS (K : ℕ) : ℕ → ℕ → Steps ℕ
  | 0, _ => do tick; return 0
  | fuel + 1, m => do
    tick
    if m ≤ K then return 0
    else
      let r ← heightS K fuel ((m + K - 1) / K)
      return r + 1

/-- A snapshot: the array, the keys of its present cells in order, and the root (height `j + 1`). -/
structure Snap where
  n : ℕ
  arr : Array (Option ℤ)
  keys : Array Key
  j : ℕ
  root : Blk (j + 1)

/-- The root: no block follows it. -/
def mkRoot (n : ℕ) (b : Pre C) : Steps (Block C) := do
  tick
  let s ← splitBuild b.word []
  let u ← flipS n b.word []
  let s' ← splitBuild u []
  return ⟨b.cnt, 0, b.ker, b.kerR, s, s', b.body⟩

/-- Preprocessing with the fan-out `K ≥ 2`. -/
def buildK (K : ℕ) (a : Arr) : Steps Snap := do
  tick
  let A ← toArrayL a
  let ps ← cellPts A 0 A.size
  let m ← lenL ps
  let srt ← ofPair (msort keyLe m ps)
  let ks ← mapL key srt
  let keys ← toArrayL ks
  let ls ← leaves A.size srt
  let j ← heightS K (2 * m + 1) (2 * m + 1)
  let bs ← level A.size K j ls
  let r ← nodePre A.size bs
  let root ← mkRoot A.size r
  return ⟨A.size, A, keys, j, root⟩

/-- `2 ^ s`. -/
def twoS : ℕ → Steps ℕ
  | 0 => do tick; return 1
  | s + 1 => do
    tick
    let r ← twoS s
    return 2 * r

/-- The fan-out `2 ^ ⌈√(lg n · lg (lg n))⌉`, `lg n = ⌊log₂ (n + 2)⌋ + 1`; `⌈√m⌉ = ⌊√(m − 1)⌋ + 1`. -/
def fanout (n : ℕ) : Steps ℕ := do
  tick
  let l ← log2S (n + 2)
  let l' ← log2S (l + 1 + 2)
  let s ← SqrtAlg.rootS ((l + 1) * (l' + 1) - 1)
  twoS (s + 1)

end RangeLIS.Corridor.Alg
