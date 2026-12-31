module

public import RangeLIS.Corridor.AlgDefsOps
public import RangeLIS.Corridor.AlgDefsBuild

/-!
# The algorithm, counted (8): a query with its edits, and the final structure (`install`, `Index::prepare`, `Index::range`)

A changed cell is at most two edits: its snapshot point leaves its leaf, and its present point comes into the gap where its key belongs. The
query makes new blocks from the root to these leaves; all other blocks, and the kernels and selectors of the new ones, are those of the
snapshot.
-/

@[expose] public section

namespace RangeLIS.Corridor

namespace Alg

open Steps

variable {C : Type}

/-- An edit: the number of its leaf, the key of its point, and the height that comes (`none`: the point leaves). -/
structure Chg where
  leaf : ℕ
  key : Key
  ins : Option ℕ

/-- The number of keys below `k`. -/
def rankS (keys : Array Key) (k : Key) : Steps ℕ := do
  tick
  ofPair (bsearch (fun i => decide (k ≤ keys.getD i k)) 0 keys.size)

/-- Point `r` of the snapshot has leaf `2 r + 1`; the gap before it has leaf `2 r`. -/
def mkChgs (A : Array (Option ℤ)) (keys : Array Key) : List (ℕ × Option ℤ) → Steps (List Chg)
  | [] => do tick; return []
  | (p, v) :: l => do
    tick
    let r ← mkChgs A keys l
    let r' ← match v with
      | none => pure r
      | some y => do
        let i ← rankS keys (key (p, y))
        pure (⟨2 * i, key (p, y), some (p + 1)⟩ :: r)
    match A.getD p none with
    | none => return r'
    | some u =>
      let i ← rankS keys (key (p, u))
      return ⟨2 * i + 1, key (p, u), none⟩ :: r'

/-- By leaf, then by key. -/
def chgLe (a b : Chg) : Bool := decide (a.leaf < b.leaf ∨ (a.leaf = b.leaf ∧ a.key ≤ b.key))

/-- The heights that come. -/
def comeS : List Chg → Steps Word
  | [] => do tick; return []
  | c :: cs => do
    tick
    let r ← comeS cs
    return match c.ins with
      | some h => h :: r
      | none => r

/-- The leaf with its edits: a gap gets the new points, an old point is gone. (`install` at a leaf) -/
def putLeaf (n : ℕ) (b : Leaf) (cs : List Chg) : Steps Leaf := do
  tick
  let d ← lenL cs
  let w ← comeS cs
  let k ← kerBuild w
  let u ← flipS n w []
  let k' ← kerBuild u
  return { b with d := d, body := ⟨b.body.old, w, k, k'⟩ }

/-- The edits before leaf `e`, and the others. -/
def cutChgs (e : ℕ) : List Chg → Steps (List Chg × List Chg)
  | [] => do tick; return ([], [])
  | c :: cs => do
    tick
    if c.leaf < e then
      let r ← cutChgs e cs
      return (c :: r.1, r.2)
    else return ([], c :: cs)

/-- Give every child its edits; `o` is the number of the first leaf. A child without edits is shared. -/
def putKids (f : Block C → ℕ → List Chg → Steps (Block C)) : List (Block C) → ℕ → List Chg → Steps (List (Block C))
  | [], _, _ => do tick; return []
  | b :: bs, o, cs => do
    tick
    let u ← cutChgs (o + b.cnt) cs
    let b' ← if u.1.isEmpty then pure b else f b o u.1
    let r ← putKids f bs (o + b.cnt) u.2
    return b' :: r

/-- The block of height `j` whose first leaf is number `o`, with the edits `cs` (sorted, all in this block). (`install`) -/
def put (n : ℕ) : (j : ℕ) → Blk j → ℕ → List Chg → Steps (Blk j)
  | 0, b, _, cs => do tick; putLeaf n b cs
  | j + 1, b, o, cs => do
    tick
    let d ← lenL cs
    let ks ← putKids (put n j) (show List (Blk j) from b.body) o cs
    return ⟨b.cnt, d, b.ker, b.kerR, b.sel, b.selR, ks⟩

/-- The root with the edits of the changed cells. (`prepare`) -/
def edited (S : Snap) (ch : List (ℕ × Option ℤ)) : Steps (Blk (S.j + 1)) := do
  tick
  let cs ← mkChgs S.arr S.keys ch
  let m ← lenL cs
  let srt ← ofPair (msort chgLe m cs)
  put S.n (S.j + 1) S.root 0 srt

/-- The score of one pair of heights `x ≤ z` at the root: from the snapshot kernel if nothing has changed, otherwise by one present
path. (`current_pairs`) -/
def rootPair (n j : ℕ) (b : Node (Blk j)) (x z : ℕ) : Steps ℤ := do
  tick
  if b.d = 0 then kerAt b.ker x z
  else
    let ps ← paths (lvlNode (ops n j) n) b false [⟨pairJob x z, x⟩]
    return match ps with
      | [] => 0
      | p :: _ => p.score

/-- `LIS(A[l..r])` (both ends included; `0` for `l > r`) with the changed cells `ch`. (`Index::range`) -/
def ask (S : Snap) (ch : List (ℕ × Option ℤ)) (l r : ℕ) : Steps ℕ := do
  tick
  let x := min l S.n
  let z := min (r + 1) S.n
  if z ≤ x then return 0
  else
    let b ← edited S ch
    let v ← rootPair S.n S.j b x z
    return v.toNat

/-- Preprocessing. -/
def build (a : Arr) : Steps Snap := do
  tick
  let n ← lenL a
  let K ← fanout n
  buildK K a

end Alg

/-- **Deterministic range-LIS on one snapshot.** -/
def corridor : SnapAlg where
  St := Alg.Snap
  build := Alg.build
  ask := Alg.ask

end RangeLIS.Corridor
