import RangeLIS.Curve.PWalker
import RangeLIS.Curve.QRole

/-!
# Sources inside a group — the trees of starting ranges and the programs (definitions only)

**Paper:** `lem:sources`.

| text | here |
|---|---|
| "every physical group role has a contiguous list of names traversing it" | `Net.Role` (`QRole.lean`, common with P6): the slab `(x, y]` and the names `p … q` |
| "an ordered tree of consecutive slot ranges"; "For a child range prepare its **whole** slab as a group for the names in earlier siblings" | `Nest`: a **row** of P4 with a child for each cut, namely the sources that begin there.  The groups `(cut k, cut (k+1)]` of the row of a node with `m` children are its children `1 … m-1`; the cut `0` is the end of its first child |
| "a singleton uses the slab strictly to the right of that slot up to this range's end … unless it is empty" | the row of one source: `cut 0` is its slot, and it has one group; at `cut 0` its profile is zero (`Nest.zero`) |
| "Count the original top whole groups for names starting to their left in this same convention" | the top row is the root of the same tree |
| "make consecutive chunks of at most `⌈h/F⌉` sources from left to right, ending each range before the last at its last source slot" | `plantT`, `layerT` |
| "For a list needing true output changes at the end of one node … The initial operation there is a recursive call on the starting child" | `Nest.solveT` |
| "For the full endpoint paths … Ask once more on just those group's sources at these ordered singleton terminals … then recurse with the true terminal at the end of the starting child" | `Nest.pathsT`, `Nest.tracesT` |
| P6, "enumerate these group roles from event logs" | `Nest.atT` |

**One difference to the text.**  The text separates the requests of a node by starting child and passes each class through the later siblings.  P4 as proved (`rowGood`) takes names that begin at different cuts in one ordered list.  So a whole sibling gets one list for each depth of the bisection, not up to `F`, and the price is smaller: `F D` and `Σ P'_G` instead of `F² D` and `F Σ P'_G`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role Visit)
open Steps

/-! ### The array between two dates, and the sources -/

/-- Labels `d … e`, sources `p i` (slot, height), the points at the start `u` of the period, and the events up to the requested date. -/
structure Field where
  d : ℤ
  e : ℤ
  p : ℤ → Pt
  P : Finset Pt
  es : List Ev

namespace Field

variable (W : Field)

/-- The points at the date. -/
def now : Finset Pt := runEv W.P W.es

/-- The events in the slots `(x, y]` on the labels `(d, e]`. -/
def count (x y : ℤ) : ℕ := W.es.countP fun e => decide (Ev.InBox x y W.d W.e e)

/-- The sources `lo … hi`: "ordered by increasing height and decreasing slot"; "sources have distinct slots". -/
structure Good (lo hi : ℤ) : Prop where
  one : OneEach W.P
  run : OkRun W.P W.es
  order : ∀ i i', lo ≤ i → i < i' → i' ≤ hi → (W.p i).2 ≤ (W.p i').2 ∧ (W.p i').1 < (W.p i).1
  labels : ∀ i, lo ≤ i → i ≤ hi → W.d ≤ (W.p i).2 ∧ (W.p i).2 ≤ W.e

end Field

/-- **The services of a role are right**, with the allowance `P` (`P'_G` of the text): the contract of P2–P3 for the role as a row with one group.  Its names begin in the slots from `w` on, so the events in `(w, y]` are all that change their inputs or the group. -/
def Served {ν : Type} (W : Field) (Note : Role → ℤ → ℤ → ν → Prop) (κ φ : ℕ) (w : ℤ) (r : Role) (Q : Desk ν) (P : ℕ) : Prop :=
  Q.Good (Low.Src.row ⟨1, fun k => if k = 0 then r.x else r.y, W.d, W.e, r.q, fun _ => r.p, W.p, W.P, W.es⟩) (Note r) 0 κ φ (W.count w r.y) (W.count r.x r.y) P

/-! ### Trees of rows -/

/-- A tree with at most `h` rows on a branch.  `zero`: the only source begins at this cut (or there is none).  `row`: the names `a k … n₁` reach the cut `k`; `kid k` has those that begin in the slots from the cut before (from `w` for `k = 0`) to `cut k`; `id k` identifies the group between the cuts `k` and `k+1`. -/
inductive Nest : ℕ → Type
  | zero {h : ℕ} : Nest h
  | row {h : ℕ} (w : ℤ) (g : ℕ) (cut : ℕ → ℤ) (a : ℕ → ℤ) (n₁ : ℤ) (id : ℕ → ℕ) (kid : ℕ → Nest h) : Nest (h + 1)

/-- The slot from which the sources of the cut `k` begin. -/
def west (w : ℤ) (cut : ℕ → ℤ) : ℕ → ℤ
  | 0 => w
  | k + 1 => cut k

/-- The last source that begins at the cut `k`. -/
def top (n₁ : ℤ) (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => n₁
  | k + 1 => a k - 1

/-- The group `k` of a row, "for the names in earlier siblings". -/
def roleOf (cut a : ℕ → ℤ) (n₁ : ℤ) (id : ℕ → ℕ) (k : ℕ) : Role := ⟨id k, cut k, cut (k + 1), a k, n₁⟩

/-- The cut where the source `i` begins. -/
def startOf (g : ℕ) (a : ℕ → ℤ) (i : ℤ) : ℕ := ((List.range (g + 1)).find? fun k => decide (a k ≤ i)).getD g

namespace Nest

instance {h : ℕ} : Inhabited (Nest h) := ⟨zero⟩

/-- **A right tree** for the sources `lo … hi`, which are those in the slots `w … y`, with their profiles at the cut `y`.  The cuts are strict: every group has at least one slot.  This is a simplification of the interface with P6 (`Net.Good.solid`) and not a repair of the text. -/
def Ok (W : Field) : {h : ℕ} → Nest h → ℤ → ℤ → ℤ → ℤ → Prop
  | _, zero, w, y, lo, hi => w ≤ y ∧ hi ≤ lo ∧ (lo = hi → (W.p lo).1 = y)
  | _, row w' g cut a n₁ _ kid, w, y, lo, hi => (w' = w ∧ cut g = y ∧ a g = lo ∧ n₁ = hi ∧ lo ≤ hi ∧ a 0 ≤ hi + 1) ∧ (∀ k < g, cut k < cut (k + 1) ∧ a (k + 1) ≤ a k) ∧
      ∀ k ≤ g, (kid k).Ok W (west w cut k) (cut k) (a k) (top n₁ a k)

/-- Nothing below. -/
def Leaf : {h : ℕ} → Nest h → Prop
  | _, zero => True
  | _, row _ _ _ _ _ _ _ => False

/-- "At most `F ≥ 2` children"; "retaining only used roles": a source begins at every cut, or the row belongs to one source, with its bottom suffix as the only group. -/
def Tight (F : ℕ) : {h : ℕ} → Nest h → Prop
  | _, zero => True
  | _, row _ g _ a n₁ _ kid => g + 1 ≤ F ∧ ((a g = n₁ ∧ g ≤ 1 ∧ ∀ k ≤ g, (kid k).Leaf) ∨ ∀ k ≤ g, a k ≤ top n₁ a k) ∧ ∀ k ≤ g, (kid k).Tight F

/-- The number of groups of the first row, `g` for the whole layer. -/
def width : {h : ℕ} → Nest h → ℕ
  | _, zero => 0
  | _, row _ g _ _ _ _ _ => g

/-- The starting trees below the first row have at most `F` children. -/
def Below (F : ℕ) : {h : ℕ} → Nest h → Prop
  | _, zero => True
  | _, row _ g _ _ _ _ kid => ∀ k ≤ g, (kid k).Tight F

/-- All group roles, those of the first row in front. -/
def roles : {h : ℕ} → Nest h → List Role
  | _, zero => []
  | _, row _ g cut a n₁ id kid => (List.range g).map (roleOf cut a n₁ id) ++ (List.range (g + 1)).flatMap fun k => (kid k).roles

/-- **The route** of the source `i`, from left to right: "first its bottom suffix and then, at each level, the whole later siblings". -/
def route : {h : ℕ} → Nest h → ℤ → List Role
  | _, zero, _ => []
  | _, row _ g cut a n₁ id kid, i => (kid (startOf g a i)).route i ++ (List.range' (startOf g a i) (g - startOf g a i)).map (roleOf cut a n₁ id)

/-- All services are right. -/
def Served {ν : Type} (W : Field) (Note : Role → ℤ → ℤ → ν → Prop) (κ φ : ℕ) (desk : Role → Desk ν) (PG : Role → ℕ) : {h : ℕ} → Nest h → Prop
  | _, zero => True
  | _, row w g cut a n₁ id kid => (∀ k < g, Pass.Served W Note κ φ w (roleOf cut a n₁ id k) (desk (roleOf cut a n₁ id k)) (PG (roleOf cut a n₁ id k))) ∧ ∀ k ≤ g, (kid k).Served W Note κ φ desk PG

/-- The sum of the allowances. -/
def allow (PG : Role → ℕ) {h : ℕ} (N : Nest h) : ℕ := (N.roles.map PG).sum

/-- The flat view, for P6. -/
def net (W : Field) (y lo hi : ℤ) {h : ℕ} (N : Nest h) : Net := ⟨lo, hi, W.p, y, W.d, W.e, N.roles, N.route⟩

end Nest

/-! ### The programs -/

variable {ν : Type} [Inhabited ν]

/-- What the programs read: labels, the height `l_i` of a source, and the services of a role. -/
structure Tools (ν : Type) where
  d : ℤ
  e : ℤ
  low : ℤ → Steps ℤ
  desk : Role → Desk ν

/-- The services of the row of a node; `f k` is "the recursive call on the starting child". -/
def Tools.crew (T : Tools ν) (cut a : ℕ → ℤ) (n₁ : ℤ) (id : ℕ → ℕ) (f : ℕ → List (ℤ × ℤ × ℤ) → Steps (List (List Piece))) : Crew ν :=
  ⟨T.d, T.e, a, f, fun k => T.desk (roleOf cut a n₁ id k)⟩

/-- **The true changes at the end of a node**, for requests (source, `j₀`, `j₁`) in order.  `2 ^ b` is more than the number of labels, `2 ^ h` more than that of the requests. -/
def Nest.solveT (T : Tools ν) (b h : ℕ) : {m : ℕ} → Nest m → List (ℤ × ℤ × ℤ) → Steps (List (List Piece))
  | _, .zero, L => mapL (fun q => [(q.2.1, q.2.2, 0)]) L
  | _, .row _ _ _ _ _ _ _, [] => do tick; return []
  | _, .row _ g cut a n₁ id kid, q :: L => do
    tick
    let A ← traverseL (fun q : ℤ × ℤ × ℤ => do
      let l ← T.low q.1
      return (⟨q.1, l, q.2.1, q.2.2⟩ : Req)) (q :: L)
    let W ← rowT (T.crew cut a n₁ id fun k => (kid k).solveT T b h) g b h A
    mapL Way.runs W

/-- The edges of a path from the cut `k` on. -/
def edgesT (f : ℕ → Role) : ℕ → List ℤ → List ν → Steps (List (Visit ν))
  | k, x :: j :: p, n :: N => do
    tick
    let r ← edgesT f (k + 1) (j :: p) N
    return ⟨f k, x, j, n⟩ :: r
  | _, _, _ => do tick; return []

/-- The cut where the source `i` begins, the height of its path there, and the edges from there on. -/
def tailT (f : ℕ → Role) (a : ℕ → ℤ) (i : ℤ) : ℕ → List ℤ → List ν → Steps (ℕ × ℤ × List (Visit ν))
  | k, x :: p, N => do
    tick
    if a k ≤ i then
      let r ← edgesT f k (x :: p) N
      return (k, x, r)
    else tailT f a i (k + 1) p N.tail
  | k, [], _ => do tick; return (k, 0, [])

/-- The paths of the child in front of the edges of the row. -/
def frontT : List (ℤ × ℕ × ℤ × List (Visit ν)) → List (List (Visit ν) × ℤ) → Steps (List (List (Visit ν)))
  | b :: B, e :: E => do
    tick
    let x ← appendL e.1 b.2.2.2
    let r ← frontT B E
    return x :: r
  | _, _ => do tick; return []

/-- The first members with the property, and the others. -/
def spanT {α : Type} (q : α → Bool) : List α → Steps (List α × List α)
  | [] => do tick; return ([], [])
  | x :: L => do
    tick
    if q x then
      let r ← spanT q L
      return (x :: r.1, r.2)
    else return ([], x :: L)

/-- "Ask once more on just those group's sources": the requests that begin at the cut `k` (they are in front), then those of `k-1`, …, `0`. -/
def splitT (f : ℕ → List (ℤ × ℤ) → Steps (List (List (Visit ν) × ℤ))) : ℕ → List (ℤ × ℕ × ℤ × List (Visit ν)) → Steps (List (List (Visit ν)))
  | 0, B => do
    tick
    let K ← mapL (fun b => (b.1, b.2.2.1)) B
    let E ← f 0 K
    frontT B E
  | k + 1, B => do
    tick
    let A ← spanT (fun b => decide (b.2.1 = k + 1)) B
    let K ← mapL (fun b => (b.1, b.2.2.1)) A.1
    let E ← f (k + 1) K
    let H ← frontT A.1 E
    let r ← splitT f k A.2
    appendL H r

/-- **The full endpoint paths** at the date, for ordered pairs (source, exit): the edges on the whole route, from left to right, and the change of the value. -/
def Nest.pathsT (T : Tools ν) (b h : ℕ) : {m : ℕ} → Nest m → List (ℤ × ℤ) → Steps (List (List (Visit ν) × ℤ))
  | _, .zero, L => mapL (fun _ => ([], 0)) L
  | _, .row _ _ _ _ _ _ _, [] => do tick; return []
  | _, .row _ g cut a n₁ id kid, q :: L => do
    tick
    let A ← traverseL (fun q : ℤ × ℤ => do
      let l ← T.low q.1
      return (⟨q.1, l, q.2, q.2⟩ : Req)) (q :: L)
    let W ← rowT (T.crew cut a n₁ id fun k => (kid k).solveT T b h) g b h A
    let X ← zipT (fun (q : ℤ × ℤ) (w : Way ν) => (q.1, w)) (q :: L) W
    let B ← traverseL (fun x : ℤ × Way ν => do
      let t ← tailT (roleOf cut a n₁ id) a x.1 0 x.2.low x.2.lowN
      return (x.1, t)) X
    let E ← splitT (fun k => (kid k).pathsT T b h) g B
    zipT (fun e (w : Way ν) => (e, headV w.runs)) E W

/-- The path operation for P6: a list of any length, with values; `old` reads the scores at `u` at the last cut. -/
def Nest.tracesT (T : Tools ν) (old : ℤ → ℤ → Steps ℤ) (b h : ℕ) {m : ℕ} (N : Nest m) (L : List (ℤ × ℤ)) : Steps (List (List (Visit ν) × ℤ)) := do
  let G ← packT L
  let K ← mapL Prod.fst G
  let A ← N.pathsT T b h K
  let V ← traverseL (fun x : ℤ × ℤ => old x.1 x.2) K
  let R ← zipT (fun (e : List (Visit ν) × ℤ) v => (e.1, v + e.2)) A V
  spreadT G R

/-- The least `k` in `l … r` with `c ≤ cut k`, or `r`. -/
def leastT (cut : ℕ → ℤ) (c : ℤ) : ℕ → ℕ → ℕ → Steps ℕ
  | 0, l, _ => do tick; return l
  | f + 1, l, r => do
    tick
    if r ≤ l then return l
    else if c ≤ cut ((l + r) / 2) then leastT cut c f l ((l + r) / 2) else leastT cut c f ((l + r) / 2 + 1) r

/-- The group in front of the cut `k`, if there is one, and other roles. -/
def withGroup (cut a : ℕ → ℤ) (n₁ : ℤ) (id : ℕ → ℕ) : ℕ → List Role → List Role
  | 0, r => r
  | k + 1, r => roleOf cut a n₁ id k :: r

/-- **All roles whose slab contains the slot `c`**, one for each row at most.  `2 ^ f` is more than the number of cuts of a row. -/
def Nest.atT (f : ℕ) : {m : ℕ} → Nest m → ℤ → Steps (List Role)
  | _, .zero, _ => do tick; return []
  | _, .row _ g cut a n₁ id kid, c => do
    tick
    let k ← leastT cut c f 0 g
    if cut k < c then return []
    else
      let r ← (kid k).atT f c
      return withGroup cut a n₁ id k r

/-! ### Making the trees -/

/-- A list as a function, through an array. -/
def tableT {α : Type} (x : α) (L : List α) : Steps (ℕ → α) := do
  let A ← toArrayL L
  return fun k => A.getD k x

/-- **The starting tree** of the sources `lo … hi` (from right to left) in the slots `w … y`: chunks of `⌈r/F⌉` sources, from the left.  `slot i` reads the slot of `p i`.  Identifiers: `2 (i - o)` for the bottom suffix of `i`, `2 (a - o) - 1` for a sibling whose names begin with `a`. -/
def plantT (slot : ℤ → Steps ℤ) (F : ℕ) (o : ℤ) : (m : ℕ) → (w y lo hi : ℤ) → Steps (Nest m)
  | 0, _, _, _, _ => do tick; return .zero
  | m + 1, w, y, lo, hi => do
    tick
    if hi < lo then return .zero
    else if lo = hi then
      let s ← slot lo
      if s = y then return .zero else return .row w 1 (fun k => if k = 0 then s else y) (fun _ => lo) lo (fun _ => (2 * (lo - o)).toNat) fun _ => .zero
    else
      let r := (hi - lo + 1).toNat
      let c := (r + F - 1) / F
      let j := (r + c - 1) / c
      let a : ℕ → ℤ := fun k => max lo (hi - c * (k + 1) + 1)
      let S ← traverseL (fun k => if k + 1 = j then return y else slot (a k)) (List.range j)
      let cut ← tableT y S
      let K ← traverseL (fun k => plantT slot F o m (west w cut k) (cut k) (a k) (top hi a k)) (List.range j)
      let kid ← tableT .zero K
      return .row w (j - 1) cut a hi (fun k => (2 * (a k - o) - 1).toNat) kid

/-- **The whole layer**: the top row `cut 0 … cut g`, the sources `a k … top k` of the cut `k`, and a starting tree for each cut. -/
def layerT (slot : ℤ → Steps ℤ) (F m : ℕ) (w : ℤ) (g : ℕ) (cut a : ℕ → ℤ) (n₁ : ℤ) : Steps (Nest (m + 1)) := do
  let K ← traverseL (fun k => plantT slot F (a g) m (west w cut k) (cut k) (a k) (top n₁ a k)) (List.range (g + 1))
  let kid ← tableT .zero K
  return .row w g cut a n₁ (fun k => (2 * (n₁ - a g + 1)).toNat + k) kid

end RangeLIS.Curve.Pass
