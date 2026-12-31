import RangeLIS.Curve.STreeDefs

/-!
# A run of the screen on small products, against brute force

**Paper:** `thm:two-dates`.

Three factors on five indices at each cut, with domains `l_i ≤ j`; the second date adds or removes one on up to eight masks.  All boxes of the rectangle are screened one by one, and random long ordered lists are screened by `thinScreen`.  Every answer is compared with the difference of the products by brute force, extended by zero.
The factor tests are the ordinary ones (high cells with layers: `STestRaw.lean`).  The counters show that the cases of the proof occur.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.SRun

open RangeLIS.BelowHalf.Meet (Shape Mat)

abbrev Rnd := StateM StdGen

def rnd (lo hi : ℕ) : Rnd ℕ := fun g => let (a, g) := randNat g lo hi; pure (a, g)

/-- One factor as tables. -/
structure Tab where
  adm : Array ℤ
  m : Array (Array ℤ)
  m' : Array (Array ℤ)
  deriving Inhabited

def sz : ℕ := 5

def at2 (a : Array (Array ℤ)) (x j : ℤ) : ℤ := (a.getD x.toNat #[]).getD j.toNat 0

def feas (adm : Array ℤ) (x j : ℤ) : Bool := decide (0 ≤ x ∧ x < sz ∧ j < sz ∧ adm.getD x.toNat 0 ≤ j)

def idx : List ℤ := (List.range sz).map fun (i : ℕ) => (i : ℤ)

def monge (adm : Array ℤ) (m : Array (Array ℤ)) : Bool :=
  idx.all fun s => idx.all fun t => idx.all fun j => idx.all fun k => !(decide (s ≤ t ∧ j ≤ k) && feas adm t j && feas adm s j) || decide (at2 m s k + at2 m t j ≤ at2 m s j + at2 m t k)

def sorted (n hi : ℕ) : Rnd (Array ℤ) := do
  let l ← (List.range n).mapM fun _ => rnd 0 hi
  return ((l.map fun (x : ℕ) => (x : ℤ)).mergeSort (· ≤ ·)).toArray

def table (g : ℤ → ℤ → ℤ) : Array (Array ℤ) := ((List.range sz).map fun (x : ℕ) => ((List.range sz).map fun (j : ℕ) => g x j).toArray).toArray

/-- One more or one less on a random mask with ends that do not increase, if the result has increasing differences. -/
def change (adm : Array ℤ) (m : Array (Array ℤ)) : Rnd (Array (Array ℤ)) := do
  let a ← sorted sz sz
  let b ← sorted sz sz
  let s ← rnd 0 1
  let e : ℤ := if s = 0 then 1 else -1
  let m' := table fun x j => let r := sz - 1 - x.toNat; at2 m x j + if min (a.getD r 0) (b.getD r 0) ≤ j ∧ j < max (a.getD r 0) (b.getD r 0) then e else 0
  return if monge adm m' then m' else m

/-- A random factor with the domain `a x ≤ j`. -/
def factorOn (a : Array ℤ) : Rnd Tab := do
  let w ← (List.range (sz * sz)).mapM fun _ => rnd 0 3
  let r ← (List.range (2 * sz)).mapM fun _ => rnd 0 3
  let w := w.toArray; let r := r.toArray
  let m := table fun x j => ((List.range (x.toNat + 1)).map fun s => ((List.range (j.toNat + 1)).map fun t => if w.getD (s * sz + t) 0 = 3 then (1 : ℤ) else 0).sum).sum + r.getD x.toNat 0 - 2 * r.getD (sz + j.toNat) 0
  let k ← rnd 1 8
  let mut m' := m
  for _ in List.range k do m' ← change a m'
  return ⟨a, m, m'⟩

def factor : Rnd Tab := do
  let full ← rnd 0 2
  factorOn (← sorted sz (if full = 0 then 0 else 2))

/-- All paths `[i, a, b, j]` with their sums. -/
def paths (T : List Tab) (d : Bool) (i j : ℤ) : List (List ℤ × ℤ) :=
  let f := T.toArray
  idx.flatMap fun a => idx.filterMap fun b =>
    let s := fun k x y => at2 (if d then (f[k]!).m' else (f[k]!).m) x y
    if feas (f[0]!).adm i a && feas (f[1]!).adm a b && feas (f[2]!).adm b j then some ([i, a, b, j], s 0 i a + s 1 a b + s 2 b j) else none

def best (T : List Tab) (d : Bool) (x : ℤ × ℤ) : List ℤ × ℤ :=
  match paths T d x.1 x.2 with
  | [] => ([], 0)
  | p :: L =>
    let v := (p :: L).foldl (fun v q => max v q.2) p.2
    let o := (p :: L).filter fun q => q.2 = v
    ((o.map Prod.fst).foldl (fun a b => List.zipWith min a b) (o.headD p).1, v)

/-- `l_i` of the product. -/
def low (T : List Tab) (i : ℤ) : ℤ := T.foldl (fun x t => t.adm.getD x.toNat 0) i

def flat (t : Tab) (b : Box) : Bool :=
  let l := idx.flatMap fun x => idx.filterMap fun j => if feas t.adm x j && decide (b.r₁ ≤ x ∧ x ≤ b.r₂ ∧ b.c₁ ≤ j ∧ j ≤ b.c₂) then some (at2 t.m' x j - at2 t.m x j) else none
  l.all fun v => v = l.headD 0

/-- `bug = 0`: right.  Planted errors: `1`, the new date is not tested; `2`, the old date is not tested; `3`, no factor is tested; `4`, the last factor is not tested; `5`, the values of the old date are taken for one factor from the new date (a wrong value). -/
def walker (T : List Tab) (bug : ℕ) : Walker Unit where
  path d L := Steps.mapL (fun x => let r := best T d x; (r.1, List.replicate 3 (), if bug = 5 ∧ x.1 = 2 ∧ d = false then (best T true x).2 else r.2)) L
  test k L := Steps.mapL (fun b => (bug = 2 || bug = 3 || (bug = 4 && k = 2) || flat (T.getD k default) (b.box false)) && (bug = 1 || bug = 3 || (bug = 4 && k = 2) || flat (T.getD k default) (b.box true))) L
  low i := ⟨low T i, 1⟩

def gain (T : List Tab) (x j : ℤ) : ℤ := if low T x ≤ j then (best T true (x, j)).2 - (best T false (x, j)).2 else 0

structure Count where
  boxes : ℕ := 0
  passed : ℕ := 0
  nonzero : ℕ := 0
  /-- passed although some cut has disjoint intervals at the two dates -/
  apart : ℕ := 0
  /-- passed with zero, some pairs infeasible -/
  partly : ℕ := 0
  /-- flagged: constant and not zero on the feasible pairs, but some pairs are infeasible -/
  mixed : ℕ := 0
  flagged : ℕ := 0
  /-- flagged although constant -/
  spare : ℕ := 0
  wrong : ℕ := 0
  deriving Repr

def cells (b : Box) : List (ℤ × ℤ) := idx.flatMap fun x => idx.filterMap fun j => if b.r₁ ≤ x ∧ x ≤ b.r₂ ∧ b.c₁ ≤ j ∧ j ≤ b.c₂ then some (x, j) else none

def judge (T : List Tab) (g : ℤ → ℤ → ℤ) (c : Count) (b : Box) (o : Option ℤ) : Count :=
  let l := cells b
  let v := l.map fun x => g x.1 x.2
  let ok := l.filter fun x => low T x.1 ≤ x.2
  let w := ok.map fun x => g x.1 x.2
  let const := v.all fun a => a = v.headD 0
  let c := { c with boxes := c.boxes + 1 }
  match o with
  | some a =>
    let p := best T false (b.r₁, b.c₁); let p' := best T true (b.r₁, b.c₁); let q := best T false (b.r₂, b.c₂); let q' := best T true (b.r₂, b.c₂)
    let apart := ok.length = l.length && (List.range 4).any fun k => decide (q.1.getD k 0 < p'.1.getD k 0 ∨ q'.1.getD k 0 < p.1.getD k 0)
    { c with passed := c.passed + 1, nonzero := c.nonzero + (if a = 0 then 0 else 1), apart := c.apart + (if apart then 1 else 0), partly := c.partly + (if 0 < ok.length ∧ ok.length < l.length then 1 else 0),
             wrong := c.wrong + (if v.all fun x => x = a then 0 else 1) }
  | none => { c with flagged := c.flagged + 1, spare := c.spare + (if const then 1 else 0), mixed := c.mixed + (if ok.length < l.length ∧ w.headD 0 ≠ 0 ∧ (w.all fun x => x = w.headD 0) then 1 else 0) }

/-- All boxes of the rectangle. -/
def allBoxes : List Box := idx.flatMap fun a => idx.flatMap fun b => idx.flatMap fun c => idx.filterMap fun d => if a ≤ b ∧ c ≤ d then some ⟨a, b, c, d⟩ else none

/-- A random ordered list. -/
def someBoxes (m : ℕ) : Rnd (List Box) := do
  let r ← sorted (2 * m) (sz - 1)
  let c ← sorted (2 * m) (sz - 1)
  return (List.range m).map fun i => ⟨r.getD (2 * i) 0, r.getD (2 * i + 1) 0, c.getD (2 * i) 0, c.getD (2 * i + 1) 0⟩

def sameAnswers (g : ℤ → ℤ → ℤ) (L : List (ℤ × ℤ)) (A : List ℤ) : Bool := A = L.map fun x => g x.1 x.2

/-- One random product: all boxes one by one, then ten lists of 40 boxes by the tree; the last number counts wrong point answers. -/
def one (bug : ℕ) (c : Count × Count × ℕ) : Rnd (Count × Count × ℕ) := do
  let T ← (List.range 3).mapM fun _ => factor
  let tab := table (gain T)
  let g := at2 tab
  let W := walker T bug
  let Q := prodScreen W 3 3
  let c₁ := allBoxes.foldl (fun c b => judge T g c b ((Q.test [b]).val.headD none)) c.1
  let mut c₂ := c.2.1
  let mut bad := c.2.2
  for _ in List.range 10 do
    let L ← someBoxes 40
    c₂ := (L.zip ((thinScreen Q 5).test L).val).foldl (fun c x => judge T g c x.1 x.2) c₂
    let P := L.map fun b => (b.r₁, b.c₂)
    unless sameAnswers g P ((thinScreen Q 5).points P).val do bad := bad + 1
  return (c₁, c₂, bad)

/-! ### Both dates must be tested

The old paths of the box `0 … 2 × 0 … 2` use the indices `1, 2` of the first cut, where nothing changes.  The new paths use the indices `0` and `3` on both sides of them.  The four corner differences are one, and the difference in the middle row is zero.-/

/-- The tables on five indices: the last ones are copied, and a fifth index of the cut costs 50. -/
def wideA (a : Array (Array ℤ)) : Array (Array ℤ) := table fun x k => at2 a (min x 2) (min k 3) - if k = 4 then 50 else 0

def wideB (b : Array (Array ℤ)) : Array (Array ℤ) := table fun k j => at2 b (min k 3) (min j 2)

/-- The third factor forces equal indices. -/
def same : Array (Array ℤ) := table fun x j => -100 * (x - j) * (x - j)

/-- `back`: the dates exchanged. -/
def straddle (back : Bool) : List Tab :=
  let z : Array ℤ := #[0, 0, 0, 0, 0]
  let a := wideA #[#[3, 5, 1, 3], #[4, 7, 4, 6], #[0, 3, 1, 3]]; let a' := wideA #[#[6, 5, 1, 4], #[7, 7, 4, 7], #[3, 3, 1, 4]]
  let b := wideB #[#[2, 2, 4], #[3, 3, 5], #[3, 3, 5], #[2, 2, 4]]; let b' := wideB #[#[3, 3, 5], #[3, 3, 5], #[3, 3, 5], #[3, 3, 5]]
  if back then [⟨z, a', a⟩, ⟨z, b', b⟩, ⟨z, same, same⟩] else [⟨z, a, a'⟩, ⟨z, b, b'⟩, ⟨z, same, same⟩]

/-- Are the tables allowed, and how many wrong answers are there on all boxes, for both orders of the dates? -/
def fixed (bug : ℕ) : List (Bool × ℕ) := [false, true].map fun back =>
  let T := straddle back
  let Q := prodScreen (walker T bug) 3 3
  (T.all fun t => monge t.adm t.m && monge t.adm t.m', (allBoxes.foldl (fun c b => judge T (gain T) c b ((Q.test [b]).val.headD none)) ({} : Count)).wrong)

def run (bug : ℕ) (times seed : ℕ) : Count × Count × ℕ :=
  ((List.range times).foldlM (fun c _ => one bug c) (({}, {}, 0) : Count × Count × ℕ) (mkStdGen seed)).run.1

end RangeLIS.Curve.SRun
