module

public import RangeLIS.CubeBlock.Programs
public import RangeLIS.CubeBlock.StoreUnit
public import RangeLIS.StaticCost

/-!
# Static scores from an antichain of sources: the program

`snapOps` answers "longest chain from source `i` to the corner `v`" for fixed points and `k` fixed sources, no two of them comparable.

**The vertices.** Coordinates are doubled, so that the point `z`, the corner `z⁻` just below it and the sources all have different positions and
different keys. A binary tree over all positions gives each position its ancestors (`climb`). For each of these *terminals* `(x, y)` and each
ancestor `d` of `x`, `(d, y)` is a vertex, so `2m + k` terminals give at most `(2m + k)(lg n + 1)` vertices (`gather`). They are sorted by
position, then key.

**The links.** A best chain to a vertex comes from its neighbour below on the same line or from its neighbour to the west in the same row; to a
point `z` it comes from `z⁻`, with one element more. If the west neighbour is at least as good for one source, it is so for all later ones. So
each vertex changes its link once, when the source index grows (`links` lists the two candidates).

**The structure** (`halve`). For a range of sources, take the middle one, `m`. One pass over the vertices in order finds their scores from `m`, and
with them on which side of `m` each vertex changes its link. On the other side the link is constant, so the vertex is replaced there by where its
link leads; it is kept in one half only. So a level of the recursion has each vertex once, and nothing is searched while it is built.

**A reading** (`read`): for each ancestor `d` of the position of `v` that is not to the right of `v`, the highest vertex on the line `d` that is
below `v`; for each of these one descent (`ask`).

Arrays are written only while `halve` makes them, each by one pass; afterwards they are only read.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K4

open WaveLIS CubeOuter RangeLIS RangeLIS.Steps

/-! ### Halving the range of the sources -/

/-- Where a path goes: the number of a vertex in the list at hand (`none`: the path is at its end), and the gain on the way. -/
abbrev Ref := Option ℕ × ℤ

/-- A vertex with its two candidates: the position of the west one, the key of the south one, and where they lead. -/
structure Entry where
  xW : ℤ
  yD : ℤ
  rW : Ref
  rD : Ref

/-- What a node of the recursion stores for a vertex: the score from its middle source, and the way for earlier and for later sources. -/
structure Cell where
  val : ℤ
  lo : Ref
  hi : Ref

instance : Inhabited Cell := ⟨⟨0, (none, 0), (none, 0)⟩⟩

inductive Halves where
  | nil
  | node (m : ℕ) (cells : Array Cell) (lo hi : Halves)

def valAt (arr : Array Cell) (r : Ref) : ℤ :=
  match r.1 with
  | none => r.2
  | some t => (arr.getD t default).val + r.2

def loAt (arr : Array Cell) (r : Ref) : Ref :=
  match r.1 with
  | none => r
  | some t => ((arr.getD t default).lo.1, (arr.getD t default).lo.2 + r.2)

def hiAt (arr : Array Cell) (r : Ref) : Ref :=
  match r.1 with
  | none => r
  | some t => ((arr.getD t default).hi.1, (arr.getD t default).hi.2 + r.2)

/-- Does the source `p` come from the west? -/
def fromWest (p : Point) (arr : Array Cell) (e : Entry) : Bool :=
  decide (p.1 ≤ e.xW ∧ (e.yD < p.2 ∨ valAt arr e.rD ≤ valAt arr e.rW))

/-- One pass for the source `p`: `j` vertices are done, `nl` of them were kept for the earlier sources and `nr` for the later ones. -/
def pass (p : Point) : List Entry → ℕ → ℕ → ℕ → Array Cell → Run (List Entry × List Entry × Array Cell)
  | [], _, _, _, arr => do tick; return ([], [], arr)
  | e :: es, j, nl, nr, arr => do
    tick
    if fromWest p arr e then
      let e' : Entry := ⟨e.xW, e.yD, loAt arr e.rW, loAt arr e.rD⟩
      let arr' ← writeA arr j ⟨valAt arr e.rW, (some nl, 0), hiAt arr e.rW⟩
      let out ← pass p es (j + 1) (nl + 1) nr arr'
      return (e' :: out.1, out.2.1, out.2.2)
    else
      let e' : Entry := ⟨e.xW, e.yD, hiAt arr e.rW, hiAt arr e.rD⟩
      let arr' ← writeA arr j ⟨valAt arr e.rD, loAt arr e.rD, (some nr, 0)⟩
      let out ← pass p es (j + 1) nl (nr + 1) arr'
      return (out.1, e' :: out.2.1, out.2.2)

/-- The structure for the sources `a ≤ i < b`. -/
def halve (src : Array Point) (a b : ℕ) (es : List Entry) : Run Halves := do
  tick
  if h : a < b then
    let len ← lenL es
    let zs ← replicateL len (⟨0, (none, 0), (none, 0)⟩ : Cell)
    let arr ← toArrayL zs
    let out ← pass (src.getD ((a + b) / 2) (0, 0)) es 0 0 0 arr
    let lo ← halve src a ((a + b) / 2) out.1
    let hi ← halve src ((a + b) / 2 + 1) b out.2.1
    return .node ((a + b) / 2) out.2.2 lo hi
  else return .nil
termination_by b - a
decreasing_by all_goals omega

/-- The score from source `i` to vertex `t`. -/
def ask : Halves → ℕ → ℕ → Run ℤ
  | .nil, _, _ => do tick; return 0
  | .node m arr lo hi, i, t => do
    tick
    let c := arr.getD t default
    if i = m then return c.val
    else if i < m then
      match c.lo.1 with
      | none => return c.lo.2
      | some u =>
        let x ← ask lo i u
        return x + c.lo.2
    else
      match c.hi.1 with
      | none => return c.hi.2
      | some u =>
        let x ← ask hi i u
        return x + c.hi.2

/-! ### The vertices -/

/-- The ancestors of `x` in the binary tree over `lo ≤ x < hi`, itself included, from west to east. -/
def climb (lo hi x : ℤ) : Run (List ℤ) := do
  tick
  if h : lo < hi then
    if x = (lo + hi) / 2 then return [x]
    else if x < (lo + hi) / 2 then
      let l ← climb lo ((lo + hi) / 2) x
      appendL l [(lo + hi) / 2]
    else
      let l ← climb ((lo + hi) / 2 + 1) hi x
      return (lo + hi) / 2 :: l
  else return []
termination_by (hi - lo).toNat
decreasing_by all_goals omega

/-- A vertex; `west` is the position of its west neighbour (`-2`: none), `kind` is 1 for a point, 2 for a source, 0 for the others. -/
structure Spot where
  pos : ℤ
  key : ℤ
  west : ℤ
  kind : ℕ

instance : Inhabited Spot := ⟨⟨0, 0, 0, 0⟩⟩

/-- The row of the terminal `(x, y)`: the vertices at the positions of the list, the last position before them was `w`. -/
def row (x y : ℤ) (k : ℕ) : ℤ → List ℤ → Run (List Spot)
  | _, [] => do tick; return []
  | w, d :: ds => do
    tick
    let r ← row x y k d ds
    return ⟨d, y, w, if d = x then k else 0⟩ :: r

/-- The rows of all terminals. -/
def gather (top : ℤ) : List (Point × ℕ) → Run (List Spot)
  | [] => do tick; return []
  | t :: ts => do
    tick
    let ds ← climb (-1) top t.1.1
    let l ← row t.1.1 t.1.2 t.2 (-2) ds
    let r ← gather top ts
    appendL l r

def spotLe (a b : Spot) : Bool := decide (a.pos < b.pos ∨ (a.pos = b.pos ∧ a.key ≤ b.key))

/-- The number of vertices up to `(x, y)`, in the order of the array. -/
def find (A : Array Spot) (x y : ℤ) : Run ℕ := do
  let r ← K3.first 0 (A.size - 1) fun i =>
    return decide (x < (A.getD i.toNat default).pos ∨ (x = (A.getD i.toNat default).pos ∧ y < (A.getD i.toNat default).key))
  return r.toNat

/-- The candidates of the vertex number `j`; the vertex before it is at `q`. -/
def link (A : Array Spot) (j : ℕ) (q : Point) (s : Spot) : Run Entry := do
  if s.kind = 2 then return ⟨-2, -2, (none, 0), (none, 0)⟩
  else if s.kind = 1 then
    let t ← find A (s.pos - 1) (s.key - 1)
    return ⟨-2, -2, (none, 0), (some (t - 1), 1)⟩
  else
    let t ← find A s.west s.key
    return ⟨s.west, if q.1 = s.pos then q.2 else -2, (some (t - 1), 0), (some (j - 1), 0)⟩

def links (A : Array Spot) : ℕ → Point → List Spot → Run (List Entry)
  | _, _, [] => do tick; return []
  | j, q, s :: ss => do
    tick
    let e ← link A j q s
    let r ← links A (j + 1) (s.pos, s.key) ss
    return e :: r

/-! ### The operations -/

structure Snap where
  top : ℤ
  src : Array Point
  spots : Array Spot
  tree : Halves

def terminals (src Z : List Point) : Run (List (Point × ℕ)) := do
  let ss ← mapL (fun p : Point => (((2 * p.1, 2 * p.2), 2) : Point × ℕ)) src
  let hs ← mapL (fun z : Point => (((2 * z.1, 2 * z.2), 1) : Point × ℕ)) Z
  let ts ← mapL (fun z : Point => (((2 * z.1 - 1, 2 * z.2 - 1), 0) : Point × ℕ)) Z
  let r ← appendL hs ts
  appendL ss r

def build (n : ℕ) (src Z : List Point) : Run Snap := do
  let ts ← terminals src Z
  let sp ← gather (2 * n + 1) ts
  let len ← lenL sp
  let V ← ofPair (msort spotLe len sp)
  let A ← toArrayL V
  let es ← links A 0 (-2, -2) V
  let ps ← mapL (fun p : Point => ((2 * p.1, 2 * p.2) : Point)) src
  let P ← toArrayL ps
  let t ← halve P 0 P.size es
  return ⟨2 * n + 1, P, A, t⟩

/-- The score at the highest vertex on the line `d` below `(x, y)`, for the source number `i` at `p`; 0 if there is none that `p` reaches. -/
def probe (S : Snap) (i : ℕ) (p : Point) (x y d : ℤ) : Run ℤ := do
  if d ≤ x then
    let t ← find S.spots d y
    let s := S.spots.getD (t - 1) default
    if 0 < t ∧ s.pos = d ∧ p.1 ≤ s.pos ∧ p.2 ≤ s.key then ask S.tree i (t - 1) else return 0
  else return 0

def best (S : Snap) (i : ℕ) (p : Point) (x y : ℤ) : List ℤ → Run ℤ
  | [] => do tick; return 0
  | d :: ds => do
    tick
    let r ← best S i p x y ds
    let a ← probe S i p x y d
    return max a r

def read (S : Snap) (i : ℕ) (v : Point) : Run ℤ := do
  let ds ← climb (-1) S.top (2 * v.1)
  best S i (S.src.getD i (0, 0)) (2 * v.1) (2 * v.2) ds

end K4

/-- Static scores from an antichain of sources. -/
def snapOps : SnapOps K4.Snap := ⟨K4.build, K4.read⟩

end DynLIS.CubeBlock
