module

public import RangeLIS.BelowHalf.StoreFindDefs

/-!
# Part 4, the shared cold selector: programs (definitions only)

Contracts: `SelContracts.lean`. Intervals `lo … hi` include both ends, as in `StoreDefs.lean`.

**The question.** Names `i`, sites `z`, arguments `x`. Name `i` gives the weight `F(i, z)` to the sites from `low i` on; site `z` has the entries `M(z, x)` for
`adm z ≤ x ≤ x1`. Wanted: the greatest `F(i, z) + M(z, x)` over the sites `a … b`, and the first and last site that attains it. One tree
serves all names.

**The tree** (`Tree`) has *runs* of sites as leaves: in a run the rows of `M` agree and `F` does not decrease, so the last site is a best one. A node with
the sites `l … r` is meant for names that have the site `l` and arguments that the site `r` has, so for them all its sites are there. For one argument
the right half is at least as good as the left one from some name on (`sw`: a list of arguments, each with this name, by increasing argument). The name
is found anew only where `M(l, x) - M(r, x)` drops (`Store.runs` finds these arguments).

**Readers are not stored.** `Src` has the four counted readers; every operation gets them as an argument, as `Cold` in `StoreDefs.lean`. A `Tree` contains numbers
only. So a chain of calls is as long as the nesting of the readers in the program text, and that is two:

**Two stages** (`Two`): sites to marks, then marks to terminals. The weights of the second stage are the maxima of the first (`Layer.src2`). The readers
of a layer (`Layer`) are those of the installation; none of them asks a selector.

**One name**: `SelSeedDefs.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Steps
open RangeLIS.BelowHalf.Store (runs)
open DynLIS.CubeBlock.K3 (first last)

/-! ### The tree -/

/-- Readers of the two matrices and of their domains. -/
structure Src where
  F : ℤ → ℤ → Steps ℤ
  low : ℤ → Steps ℤ
  M : ℤ → ℤ → Steps ℤ
  adm : ℤ → Steps ℤ

/-- Names `n0 … n1`, sites `s0 … s1`, arguments up to `x1`. -/
structure Frame where
  n0 : ℤ
  n1 : ℤ
  s0 : ℤ
  s1 : ℤ
  x1 : ℤ

inductive Tree where
  | one (l r : ℤ)
  | two (l r : ℤ) (sw : Array (ℤ × ℤ)) (p q : Tree)

namespace Tree

def lo : Tree → ℤ
  | one l _ => l
  | two l _ _ _ _ => l

def hi : Tree → ℤ
  | one _ r => r
  | two _ r _ _ _ => r

/-- The offer of the site `z`. -/
def bid (S : Src) (i x z : ℤ) : Steps ℤ := do
  let u ← S.F i z
  let v ← S.M z x
  return u + v

/-- The first name for which the right half is at least as good, at the argument `x`. -/
def turn (sw : Array (ℤ × ℤ)) (x : ℤ) : Steps ℤ := do
  let k ← last 0 ((sw.size : ℤ) - 1) fun k => return decide ((sw.getD k.toNat (0, 0)).1 ≤ x)
  return (sw.getD k.toNat (0, 0)).2

/-- The maximum over all sites of the tree, all of which are there: one path. -/
def full (S : Src) (i x : ℤ) : Tree → Steps ℤ
  | one _ r => do tick; bid S i x r
  | two _ _ sw p q => do
    tick
    let c ← turn sw x
    if c ≤ i then full S i x q else full S i x p

/-- The maximum over the sites `a … b` of the tree, if there are any and all of them are there. -/
def part (S : Src) (i x a b : ℤ) : Tree → Steps ℤ
  | one _ r => do tick; bid S i x (min b r)
  | two l r sw p q => do
    tick
    if a ≤ l ∧ r ≤ b then full S i x (two l r sw p q)
    else if b ≤ p.hi then part S i x a b p
    else if p.hi < a then part S i x a b q
    else
      let u ← part S i x a b p
      let v ← part S i x a b q
      return max u v

/-- The sites among `a … b` that the name `i` and the argument `x` both have. -/
def clip (S : Src) (B : Frame) (i x a b : ℤ) : Steps (ℤ × ℤ) := do
  let l ← S.low i
  let e ← last B.s0 B.s1 fun z => do
    let t ← S.adm z
    return decide (t ≤ x)
  return (max (max a B.s0) l, min b e)

/-- **The maximum** over the sites `a … b`; `none` if none of them is there. -/
def best (S : Src) (B : Frame) (T : Tree) (i x a b : ℤ) : Steps (Option ℤ) := do
  let c ← clip S B i x a b
  if c.1 ≤ c.2 then
    let v ← T.part S i x c.1 c.2
    return some v
  else return none

/-- **The maximum and the first and the last site that attain it.** -/
def read (S : Src) (B : Frame) (T : Tree) (i x a b : ℤ) : Steps (Option (ℤ × ℤ × ℤ)) := do
  let c ← clip S B i x a b
  if c.1 ≤ c.2 then
    let v ← T.part S i x c.1 c.2
    let l ← first c.1 c.2 fun z => do
      let u ← T.part S i x c.1 z
      return decide (v ≤ u)
    let g ← last c.1 c.2 fun z => do
      let u ← T.part S i x z c.2
      return decide (v ≤ u)
    return some (v, l, g)
  else return none

/-! ### Construction -/

/-- `M(l, x) - M(r, x)`. -/
def drop (S : Src) (l r x : ℤ) : Steps ℤ := do
  let u ← S.M l x
  let v ← S.M r x
  return u - v

/-- Join two neighbouring trees. `c`: the last name that has the first site; `x`: the first argument of the last site. -/
def join (S : Src) (B : Frame) (p q : Tree) : Steps Tree := do
  let c ← last B.n0 B.n1 fun i => do
    let t ← S.low i
    return decide (t ≤ p.lo)
  let x ← S.adm q.hi
  let rs ← runs (drop S p.lo q.hi) B.x1 x
  let sw ← traverseL (fun r : ℤ × ℤ × ℤ => do
    let i ← first B.n0 c fun i => do
      let u ← p.full S i r.1
      let v ← q.full S i r.1
      return decide (u ≤ v)
    return (r.1, i)) rs
  let A ← toArrayL sw
  return two p.lo q.hi A p q

/-- The tree over the runs `a … b`; run `k` has the sites `R[k] … R[k+1] - 1`. -/
def make (S : Src) (B : Frame) (R : Array ℤ) (a b : ℕ) : Steps Tree := do
  tick
  if a < b then
    let p ← make S B R a ((a + b) / 2)
    let q ← make S B R ((a + b) / 2 + 1) b
    join S B p q
  else return one (R.getD a 0) (R.getD (b + 1) 0 - 1)
termination_by b - a

/-- **Installation.** `es`: the sites at which a new run begins, without the first one. -/
def build (S : Src) (B : Frame) (es : List ℤ) : Steps Tree := do
  let l ← appendL es [B.s1 + 1]
  let R ← toArrayL (B.s0 :: l)
  make S B R 0 (R.size - 2)

end Tree

/-! ### Two stages -/

/-- Readers of a layer with marks: weights of the sites and their domain; sites to marks (`up z`: the first mark that the site `z` reaches);
marks to terminals (`adm p`: the first terminal of the mark `p`). -/
structure Layer where
  b : ℤ → ℤ → Steps ℤ
  low : ℤ → Steps ℤ
  A : ℤ → ℤ → Steps ℤ
  up : ℤ → Steps ℤ
  M : ℤ → ℤ → Steps ℤ
  adm : ℤ → Steps ℤ

/-- Names `n0 … n1`, sites `s0 … s1`, marks `p0 … p1`, terminals up to `x1`. -/
structure Frame2 where
  n0 : ℤ
  n1 : ℤ
  s0 : ℤ
  s1 : ℤ
  p0 : ℤ
  p1 : ℤ
  x1 : ℤ

def Frame2.one (B : Frame2) : Frame := ⟨B.n0, B.n1, B.s0, B.s1, B.p1⟩
def Frame2.two (B : Frame2) : Frame := ⟨B.n0, B.n1, B.p0, B.p1, B.x1⟩

structure Two where
  one : Tree
  two : Tree

namespace Layer

def src1 (L : Layer) : Src := ⟨L.b, L.low, L.A, L.up⟩

/-- The first mark for which the name has a value; none if the name has no site here. -/
def low2 (L : Layer) (B : Frame2) (i : ℤ) : Steps ℤ := do
  let l ← L.low i
  if max l B.s0 ≤ B.s1 then L.up (max l B.s0) else return B.p1 + 1

/-- The second stage: the weights are the maxima of the first. -/
def src2 (L : Layer) (B : Frame2) (T : Tree) : Src where
  F i p := do
    let o ← T.best L.src1 B.one i p B.s0 B.s1
    return o.getD 0
  low := L.low2 B
  M := L.M
  adm := L.adm

end Layer

/-- The numbers `a … b`. -/
def upto (b a : ℤ) : Steps (List ℤ) := do
  tick
  if a ≤ b then
    let r ← upto b (a + 1)
    return a :: r
  else return []
termination_by (b + 1 - a).toNat
decreasing_by omega

namespace Two

/-- Both stages. `es` as in `Tree.build`, for the sites; every mark is a run of its own. -/
def build (L : Layer) (B : Frame2) (es : List ℤ) : Steps Two := do
  let t ← Tree.build L.src1 B.one es
  let ps ← upto B.p1 (B.p0 + 1)
  let u ← Tree.build (L.src2 B t) B.two ps
  return ⟨t, u⟩

/-- The best value at the terminal `x`, and the first and last mark among `a … b` that attain it. -/
def read (L : Layer) (B : Frame2) (T : Two) (i x a b : ℤ) : Steps (Option (ℤ × ℤ × ℤ)) := T.two.read (L.src2 B T.one) B.two i x a b

/-- The same with the first and last **site**, over all marks. -/
def sites (L : Layer) (B : Frame2) (T : Two) (i x : ℤ) : Steps (Option (ℤ × ℤ × ℤ)) := do
  let r ← T.read L B i x B.p0 B.p1
  match r with
  | none => return none
  | some (v, p, q) => do
    let y ← T.one.read L.src1 B.one i p B.s0 B.s1
    let z ← T.one.read L.src1 B.one i q B.s0 B.s1
    return some (v, (y.getD (0, 0, 0)).2.1, (z.getD (0, 0, 0)).2.2)

end Two

end RangeLIS.BelowHalf.Sel
