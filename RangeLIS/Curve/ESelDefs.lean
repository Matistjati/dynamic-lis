import RangeLIS.Curve.EOuterDefs
import RangeLIS.BelowHalf.SelContracts
import RangeLIS.Charges.Static

/-!
# E2: a faster query on one layer of a small exterior high cell — programs and hypotheses (definitions only)

**Paper:** `lem:pick`.

One fixed layer: the cell `X × Z`, `X = x0 … x1`, `Z = z0 … z1`, `x1 < μ ≤ z0`, and its pivots `1 … r` by increasing height `h k`.  `A x k` is the first leg, for `x ≤ h k`; `C k j` the second, for `h k ≤ j`.

| text | here |
|---|---|
| "Assume direct current leg scores" | `Legs`: three counted readers, always of the **current** scores |
| "and the two sets of changing intervals per pivot at a geometry event, as in B4" | two lists with one interval for each pivot (first > last: empty), `Change` |
| "At a build split into the following two lists": `p₂ ≥ μ`, `p₂ < μ` | `low` = the pivots `1 … m`, `up` = `m+1 … r` |
| "Put a balanced binary tree on each list … Store the first such `v`" | the tree `BelowHalf.Sel.Tree` of paper 2 (`lem:shared`), one for each list |
| the table: "Common variable `u`", "Remaining variable `v`" | the *arguments* of a tree are the `u`, its *names* the `v`.  In the list `up` all three orders are reversed (`-j`, `-k`, `-x`): then the pivots of a name are again a final part |
| "For each subsequent physical event … prepare the map from a specified start `x` to the interval of pivots whose `A(x,p)` changes, and from `j`" | `endsT`: two arrays over the pivots, the running minimum of the first ends and the running maximum, from behind, of the last ends |
| "Rebuild on every `D`-th incident event … and clear the pending maps" | `eventT` |
| "In each list split this interval at the boundaries returned by every pending map at the two arguments" | `cutsT`, `partsT` |
| "Use the old selector separately at the canonical subtrees of each part … Read **its current value** and compare these values" | the tree of the last build is read with the current readers |
| "For `r ≤ D` use direct enumeration" | `enumT` |

**Difference to the text.**  The text sorts the boundaries of all pivots on each axis and sweeps over them with an ordered set.  Here a map is two monotone arrays over the pivots, and the interval is found by two binary searches.  The price is the same.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Rates

open RangeLIS.BelowHalf.Meet (Mat Boxed)
open RangeLIS.BelowHalf.Ord (PMat)
open RangeLIS.BelowHalf.Sel (Tree Src Frame upto)
open DynLIS.CubeBlock.K3 (first last)

/-- The numbers of a layer. -/
structure Geo where
  x0 : ℤ
  x1 : ℤ
  z0 : ℤ
  z1 : ℤ
  mu : ℤ
  r : ℤ

/-- Readers of the current scores, and of the heights. -/
structure Legs where
  h : ℤ → Steps ℤ
  A : ℤ → ℤ → Steps ℤ
  C : ℤ → ℤ → Steps ℤ

/-! ### The two trees -/

/-- The list `p₂ < μ`: names `x`, pivots `1 … m`, arguments `j`. -/
def lowFrame (g : Geo) (m : ℤ) : Frame := ⟨g.x0, g.x1, 1, m, g.z1⟩

def lowSrc (R : Legs) (g : Geo) (m : ℤ) : Src where
  F x k := R.A x k
  low x := first 1 m fun k => do
    let t ← R.h k
    return decide (x ≤ t)
  M k j := R.C k j
  adm _ := return g.z0

/-- The list `p₂ ≥ μ`: names `-j`, pivots `-r … -(m+1)`, arguments `-x`. -/
def upFrame (g : Geo) (m : ℤ) : Frame := ⟨-g.z1, -g.z0, -g.r, -(m + 1), -g.x0⟩

def upSrc (R : Legs) (g : Geo) (m : ℤ) : Src where
  F i k := R.C (-k) (-i)
  low i := first (-g.r) (-(m + 1)) fun k => do
    let t ← R.h (-k)
    return decide (t ≤ -i)
  M k i := R.A (-i) (-k)
  adm _ := return -g.x1

/-! ### The pending maps -/

/-- For each pivot: the least first end so far, the greatest last end from here on. -/
structure Ends where
  lo : Array ℤ
  hi : Array ℤ

/-- Running minimum of the first ends of the intervals that are not empty. -/
def minT : ℤ → List (ℤ × ℤ) → Steps (List ℤ)
  | _, [] => do Steps.tick; return []
  | c, p :: L => do
    Steps.tick
    let c' := if p.1 ≤ p.2 then min c p.1 else c
    let r ← minT c' L
    return c' :: r

/-- Running maximum of the last ends, from behind; with its value at the head. -/
def maxT (b : ℤ) : List (ℤ × ℤ) → Steps (List ℤ × ℤ)
  | [] => do Steps.tick; return ([], b)
  | p :: L => do
    Steps.tick
    let r ← maxT b L
    let c := if p.1 ≤ p.2 then max r.2 p.2 else r.2
    return (c :: r.1, c)

/-- The map of one leg; `u … v` is its axis. -/
def endsT (u v : ℤ) (L : List (ℤ × ℤ)) : Steps Ends := do
  let a ← minT (v + 1) L
  let b ← maxT (u - 1) L
  let A ← Steps.toArrayL a
  let B ← Steps.toArrayL b.1
  return ⟨A, B⟩

/-- The pivots that change at the argument `y`: the first one, and the one behind the last. -/
def Ends.at (e : Ends) (r y : ℤ) : Steps (ℤ × ℤ) := do
  let a ← first 1 r fun k => return decide (e.lo.getD (k - 1).toNat 0 ≤ y)
  let b ← last 1 r fun k => return decide (y ≤ e.hi.getD (k - 1).toNat 0)
  return (a, b + 1)

/-! ### The selector -/

structure Selector where
  /-- the number of pivots below `μ` -/
  m : ℤ
  low : Option Tree
  up : Option Tree
  /-- the maps of the events since the last build, for the first and for the second legs -/
  log : List (Ends × Ends)
  k : ℕ

/-- The tree of the pivots `1 … m`, if there are any. -/
def lowT (R : Legs) (g : Geo) (m : ℤ) : Steps (Option Tree) := do
  Steps.tick
  if 1 ≤ m then
    let es ← upto m 2
    let T ← Tree.build (lowSrc R g m) (lowFrame g m) es
    return some T
  else return none

/-- The tree of the pivots `m+1 … r`, if there are any. -/
def upT (R : Legs) (g : Geo) (m : ℤ) : Steps (Option Tree) := do
  Steps.tick
  if m + 1 ≤ g.r then
    let es ← upto (-(m + 1)) (-g.r + 1)
    let T ← Tree.build (upSrc R g m) (upFrame g m) es
    return some T
  else return none

def buildT (D : ℕ) (R : Legs) (g : Geo) : Steps Selector := do
  Steps.tick
  if g.r ≤ D then return ⟨0, none, none, [], 0⟩
  else do
    let m ← last 1 g.r fun k => do
      let t ← R.h k
      return decide (t < g.mu)
    let p ← lowT R g m
    let q ← upT R g m
    return ⟨m, p, q, [], 0⟩

/-- One event; `R` reads the scores after it, `a`, `c` are the changed intervals of the first and the second legs. -/
def eventT (D : ℕ) (R : Legs) (g : Geo) (s : Selector) (a c : List (ℤ × ℤ)) : Steps Selector := do
  Steps.tick
  if g.r ≤ D then return s
  else if D ≤ s.k + 1 then buildT D R g
  else do
    let e ← endsT g.x0 g.x1 a
    let f ← endsT g.z0 g.z1 c
    return { s with log := (e, f) :: s.log, k := s.k + 1 }

/-! ### The question -/

/-- The best eligible pivot among `k … k + i - 1`, one by one. -/
def enumT (R : Legs) (x j : ℤ) : ℕ → ℤ → Steps (Option ℤ)
  | 0, _ => do Steps.tick; return none
  | i + 1, k => do
    Steps.tick
    let t ← R.h k
    let o ← if x ≤ t ∧ t ≤ j then do
        let u ← R.A x k
        let v ← R.C k j
        pure (some (u + v))
      else pure none
    let q ← enumT R x j i (k + 1)
    return maxO o q

/-- All boundaries of the pending maps. -/
def cutsT (r x j : ℤ) : List (Ends × Ends) → Steps (List ℤ)
  | [] => do Steps.tick; return []
  | e :: L => do
    Steps.tick
    let u ← e.1.at r x
    let v ← e.2.at r j
    let q ← cutsT r x j L
    return u.1 :: u.2 :: v.1 :: v.2 :: q

/-- The question to a tree, if there is one. -/
def bestO (S : Src) (B : Frame) (T : Option Tree) (i x a b : ℤ) : Steps (Option ℤ) :=
  match T with
  | none => do Steps.tick; return none
  | some T => do Steps.tick; T.best S B i x a b

/-- The best of the pivots `a … b` in both trees, with the current scores. -/
def partT (R : Legs) (g : Geo) (s : Selector) (x j a b : ℤ) : Steps (Option ℤ) := do
  let u ← bestO (lowSrc R g s.m) (lowFrame g s.m) s.low x j a b
  let v ← bestO (upSrc R g s.m) (upFrame g s.m) s.up (-j) (-x) (-b) (-a)
  return maxO u v

/-- The parts between the sorted boundaries, from the pivot `a` on. -/
def partsT (R : Legs) (g : Geo) (s : Selector) (x j : ℤ) : ℤ → List ℤ → Steps (Option ℤ)
  | a, [] => do Steps.tick; partT R g s x j a g.r
  | a, b :: L => do
    Steps.tick
    if a < b ∧ b ≤ g.r then
      let u ← partT R g s x j a (b - 1)
      let v ← partsT R g s x j b L
      return maxO u v
    else partsT R g s x j a L

/-- **The question**: the largest sum over the pivots of the layer that are eligible for `(x, j)`. -/
def Selector.askT (D : ℕ) (R : Legs) (g : Geo) (s : Selector) (x j : ℤ) : Steps (Option ℤ) := do
  Steps.tick
  if g.r ≤ D then enumT R x j g.r.toNat 1
  else do
    let L ← cutsT g.r x j s.log
    let n ← Steps.lenL L
    let L' ← Charges.msortS (fun a b => decide (a ≤ b)) n L
    partsT R g s x j 1 L'

/-! ### Hypotheses -/

/-- `max X < μ ≤ min Z`; the heights of the pivots increase. -/
structure Geo.Ok (g : Geo) (h : ℤ → ℤ) : Prop where
  X : g.x0 ≤ g.x1 ∧ g.x1 < g.mu
  Z : g.mu ≤ g.z0 ∧ g.z0 ≤ g.z1
  up : ∀ k k', 1 ≤ k → k < k' → k' ≤ g.r → h k < h k'

/-- The first legs, `x ≤ h k`. -/
def legA (g : Geo) (h : ℤ → ℤ) (A : Mat) : PMat := ⟨fun x k => (g.x0 ≤ x ∧ x ≤ g.x1) ∧ (1 ≤ k ∧ k ≤ g.r) ∧ x ≤ h k, A⟩
/-- The second legs, `h k ≤ j`. -/
def legC (g : Geo) (h : ℤ → ℤ) (C : Mat) : PMat := ⟨fun k j => (1 ≤ k ∧ k ≤ g.r) ∧ (g.z0 ≤ j ∧ j ≤ g.z1) ∧ h k ≤ j, C⟩

/-- The scores at one date: "Both `U, V` have increasing differences on these domains by paper 2, cut Monge"; "the individual leg lengths are bounded by the whole span length" `ℓ`. -/
structure Scores (g : Geo) (h : ℤ → ℤ) (A C : Mat) (ℓ : ℕ) : Prop where
  incA : (legA g h A).Inc
  incC : (legC g h C).Inc
  lenA : ∀ x k, (legA g h A).ok x k → 0 ≤ A x k ∧ A x k ≤ ℓ
  lenC : ∀ k j, (legC g h C).ok k j → 0 ≤ C k j ∧ C k j ≤ ℓ

/-- The readers are right, `κ` steps each. -/
structure Legs.Reads (R : Legs) (g : Geo) (h : ℤ → ℤ) (A C : Mat) (κ : ℕ) : Prop where
  ht : ∀ k, 1 ≤ k → k ≤ g.r → (R.h k).val = h k ∧ (R.h k).cost ≤ κ
  A : ∀ x k, (legA g h A).ok x k → (R.A x k).val = A x k ∧ (R.A x k).cost ≤ κ
  C : ∀ k j, (legC g h C).ok k j → (R.C k j).val = C k j ∧ (R.C k j).cost ≤ κ

/-- The entry `k` of a list of intervals contains `y`. -/
def Marked (L : List (ℤ × ℤ)) (k y : ℤ) : Prop := (L.getD (k - 1).toNat (1, 0)).1 ≤ y ∧ y ≤ (L.getD (k - 1).toNat (1, 0)).2

/-- **One event.**  "These are intervals by paper 2, event-mask, and every changed score in that event has the same sign": the changed entries of each leg are a mask of entries, given by one interval for each pivot, and change by the same number. -/
structure Change (g : Geo) (h : ℤ → ℤ) (A C A' C' : Mat) (a c : List (ℤ × ℤ)) : Prop where
  size : (a.length : ℤ) = g.r ∧ (c.length : ℤ) = g.r
  subA : ∀ x k, 1 ≤ k → k ≤ g.r → Marked a k x → (legA g h A).ok x k
  subC : ∀ k j, 1 ≤ k → k ≤ g.r → Marked c k j → (legC g h C).ok k j
  boxA : Boxed fun x k => (1 ≤ k ∧ k ≤ g.r) ∧ Marked a k x
  boxC : Boxed fun k j => (1 ≤ k ∧ k ≤ g.r) ∧ Marked c k j
  sign : ∃ e f : ℤ, (∀ x k, (legA g h A).ok x k → (Marked a k x → A' x k = A x k + e) ∧ (¬ Marked a k x → A' x k = A x k)) ∧
    ∀ k j, (legC g h C).ok k j → (Marked c k j → C' k j = C k j + f) ∧ (¬ Marked c k j → C' k j = C k j)

/-- The selector after the events `1 … t`; `R t` reads the scores at the date `t`, and `a t`, `c t` belong to the event `t + 1`. -/
def runT (D : ℕ) (R : ℕ → Legs) (g : Geo) (a c : ℕ → List (ℤ × ℤ)) : ℕ → Steps Selector
  | 0 => buildT D (R 0) g
  | t + 1 => eventT D (R (t + 1)) g (runT D R g a c t).val (a t) (c t)

end RangeLIS.Curve.Rates
