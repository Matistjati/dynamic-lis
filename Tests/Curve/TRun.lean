import RangeLIS.Curve.TProg

/-!
# A run of `lostT` and `changedT` on random histories, against brute force

**Paper:** `lem:dates`.

The group is a slab of `N` slots over the labels `0 … M`.  An event puts a point into an empty slot or takes one out; `T s x j` is the LIS of the values in `(x, j]` after `s` events.  At an event a generation that sees it may close: a crossing renews itself, a triangle renews or splits.
Every generation has a random partition into terms.  The services are exact brute force.  Every constant is compared with `History.lost`, computed from the tables.  The counters show that the three kinds of lives, splits, cancelling lives and nonzero constants occur; the mutants must fail.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.TRun

open Steps

deriving instance DecidableEq for Box

abbrev Rnd := StateM StdGen

def rnd (lo hi : ℕ) : Rnd ℕ := fun g => let (a, g) := randNat g lo hi; pure (a, g)

def M : ℕ := 7
def N : ℕ := 7

def lab : List ℤ := (List.range (M + 1)).map fun (i : ℕ) => (i : ℤ)

/-- The longest strictly increasing subsequence of the values in `(x, j]`. -/
def lis (a : List (Option ℤ)) (x j : ℤ) : ℤ :=
  let best := a.foldl (fun (B : List (ℤ × ℕ)) o => match o with
    | none => B
    | some v => if x < v ∧ v ≤ j then (v, (B.foldl (fun m p => if p.1 < v then max m p.2 else m) 0) + 1) :: B else B) []
  ((best.foldl (fun m p => max m p.2) 0 : ℕ) : ℤ)

abbrev Tab := Array (Array ℤ)

def table (g : ℤ → ℤ → ℤ) : Tab := (lab.map fun x => (lab.map fun j => g x j).toArray).toArray
def at2 (a : Tab) (x j : ℤ) : ℤ := (a.getD x.toNat #[]).getD j.toNat 0

/-- A random dyadic partition of the triangle on `l … h`. -/
def parts : ℕ → ℤ → ℤ → Rnd (List Box)
  | 0, l, h => return [tri l h]
  | f + 1, l, h => do
    let c ← rnd 0 2
    if c = 0 ∨ h ≤ l then return [tri l h]
    else do
      let A ← parts f l (half l h)
      let B ← parts f (half l h + 1) h
      return cross l h :: (A ++ B)

structure World where
  next : ℕ := 0
  V : List Gen := []

/-- The random partition of a region into terms: a grid on a crossing, a dyadic partition of a triangle. -/
def cutUp (b : Box) : Rnd (List Box) := do
  if b.r₁ = b.c₁ then parts 1 b.r₁ b.r₂
  else do
    let m ← rnd b.r₁.toNat b.r₂.toNat
    let q ← rnd b.c₁.toNat b.c₂.toNat
    let R := if (m : ℤ) < b.r₂ then [(b.r₁, (m : ℤ)), ((m : ℤ) + 1, b.r₂)] else [(b.r₁, b.r₂)]
    let C := if (q : ℤ) < b.c₂ then [(b.c₁, (q : ℤ)), ((q : ℤ) + 1, b.c₂)] else [(b.c₁, b.c₂)]
    return R.flatMap fun r => C.map fun c => ⟨r.1, r.2, c.1, c.2⟩

/-- New generations with new names. -/
def fresh (s : ℕ) : ℕ → List Box → Rnd (List Gen × ℕ)
  | k, [] => return ([], k)
  | k, b :: B => do
    let D ← cutUp b
    let t := (List.range D.length).zipWith (fun (i : ℕ) d => (⟨k + 1 + i, d⟩ : Term)) D
    let r ← fresh s (k + 1 + D.length) B
    return (⟨k, b, s, t⟩ :: r.1, r.2)

/-- One event: every generation that sees it closes with probability `1/3`. -/
def turnV (y : ℤ) (s : ℕ) : ℕ → List Gen → Rnd (List Gen × ℕ)
  | k, [] => return ([], k)
  | k, g :: A => do
    let c ← rnd 0 2
    if g.dom.Sees y ∧ c = 0 then do
      let D ← if g.dom.r₁ = g.dom.c₁ then parts 2 g.dom.r₁ g.dom.r₂ else pure [g.dom]
      let R ← fresh s k D
      let B ← turnV y s R.2 A
      return (R.1 ++ B.1, B.2)
    else do
      let B ← turnV y s k A
      return (g :: B.1, B.2)

/-- A history of `S` events: heights, active generations and tables after each number of events. -/
structure Run where
  y : Array ℤ
  V : Array (List Gen)
  T : Array Tab
  deriving Inhabited

def story (S : ℕ) : Rnd Run := do
  let a₀ ← (List.range N).mapM fun _ => do let c ← rnd 0 (2 * M); return if 1 ≤ c ∧ c ≤ M then some (c : ℤ) else none
  let P ← parts 3 0 M
  let G ← fresh 0 0 P
  let mut a := a₀
  let mut k := G.2
  let mut V := #[G.1]
  let mut T := #[table (lis a₀)]
  let mut y := #[(0 : ℤ)]
  for s in List.range S do
    let i ← rnd 0 (N - 1)
    let h ← rnd 1 M
    let v : ℤ := match a.getD i none with | some v => v | none => h
    a := a.set i (match a.getD i none with | some _ => none | none => some v)
    let B ← turnV v (s + 1) k (V.getD s [])
    k := B.2
    V := V.push B.1
    T := T.push (table (lis a))
    y := y.push v
  return ⟨y, V, T⟩

/-! ### Brute-force services -/

def Run.t (r : Run) (s : ℕ) (x j : ℤ) : ℤ := at2 (r.T.getD s #[]) x j
def Run.v (r : Run) (s : ℕ) : List Gen := r.V.getD s []
def Run.has (r : Run) (s : ℕ) (g : Gen) : Bool := (r.v s).any fun h => h.name = g.name

/-- The value of `D` on the pairs of the box (`all`: also the pairs `x > j`), if there is one. -/
def flat (all : Bool) (D : ℤ → ℤ → ℤ) (b : Box) : Option ℤ :=
  let P := lab.flatMap fun x => lab.filterMap fun j => if b.Has x j ∧ (all ∨ x ≤ j) then some (D x j) else none
  match P with
  | [] => some 0
  | c :: P => if P.all (· = c) then some c else none

def Run.close (r : Run) (g : Gen) (t : ℕ) : Option ℕ := (List.range' (g.birth + 1) (t - g.birth)).find? fun v => r.has (v - 1) g && !r.has v g

/-- The services, and the mutants `bad`: 1 a retired generation is not compared (full lives), 2 the same for the first partial lives, 3 no last partial lives, 4 the wrong sign backwards, 5 the partition of the wrong date (after the event instead of before it),
6 the retirement is not noticed, 7 the birth is one event too late, 8 the closing date is one event too early. -/
def Run.services (r : Run) (S bad : ℕ) : Services where
  path := fun s => ⟨((r.v (if bad = 5 then s else s - 1)).filter fun g => decide (g.dom.Sees (r.y.getD s 0))).map fun g => if bad = 7 ∧ 0 < g.birth then { g with birth := g.birth + 1 } else g, 1⟩
  stop := fun g t => ⟨if bad = 6 then none else if bad = 8 then (r.close g (t + 1)).map (· - 1) else r.close g t, 1⟩
  hit := fun g y => ⟨g.terms.filter fun C => decide (C.dom.Sees y), 1⟩
  index := fun g b => ⟨if bad = 1 then some 0 else flat true (fun x j => r.t ((r.close g S).getD 0) x j - r.t g.birth x j) b, 1⟩
  back := fun g _ s L => ⟨L.map fun b => if bad = 2 then some 0 else (flat false (fun x j => r.t s x j - r.t ((r.close g S).getD 0) x j) b).map fun c => if bad = 4 then -c else c, 1⟩
  fwd := fun g _ s L => ⟨L.map fun b => if bad = 3 then some 0 else flat false (fun x j => r.t s x j - r.t g.birth x j) b, 1⟩

/-- An ordered list of proper boxes. -/
def boxes (k : ℕ) : Rnd (List Box) := do
  let srt := fun (hi : ℕ) => do
    let l ← (List.range (2 * k)).mapM fun _ => rnd 0 hi
    return ((l.map fun (x : ℕ) => (x : ℤ)).mergeSort (· ≤ ·)).toArray
  let a ← srt M
  let b ← srt M
  return ((List.range k).map fun i => (⟨a.getD (2 * i) 0, a.getD (2 * i + 1) 0, b.getD (2 * i) 0, b.getD (2 * i + 1) 0⟩ : Box)).filter fun b => decide (b.r₁ ≤ b.c₁ ∧ b.r₂ ≤ b.c₂)

/-- The change in the regions that retire. -/
def Run.lost (r : Run) (u t : ℕ) (x j : ℤ) : ℤ := if (r.v u).any fun g => decide (g.dom.Owns x j) && !r.has t g then r.t t x j - r.t u x j else 0

structure Count where
  runs : ℕ := 0
  wrong : ℕ := 0
  boxes : ℕ := 0
  flags : ℕ := 0
  needless : ℕ := 0
  nonzero : ℕ := 0
  full : ℕ := 0
  first : ℕ := 0
  last : ℕ := 0
  crossings : ℕ := 0
  triangles : ℕ := 0
  splits : ℕ := 0
  cancel : ℕ := 0
  badList : ℕ := 0
  deriving Repr

def tally (p : Bool) : ℕ := if p then 1 else 0

/-- One history of `S` events and one pair of dates. -/
def one (S bad : ℕ) (c : Count) : Rnd Count := do
  let r ← story S
  let u ← rnd 0 S
  let t ← rnd u S
  let k ← rnd 1 6
  let L ← boxes k
  let Q := r.services S bad
  let y := fun s => r.y.getD s 0
  let A := (lostT Q y u t L).val
  let ans := L.zip A
  let E := (logT Q u t).val
  let F := (uniqT (fun a : Record => a.1.name) (E.filter (isFull u))).val
  let J := (touchesT Q y u E).val
  let good := fun (x : Box × Option ℤ) => match x.2 with
    | none => true
    | some v => lab.all fun p => lab.all fun j => !decide (x.1.Has p j ∧ p ≤ j) || decide (r.lost u t p j = v)
  let shift := F.map fun a => (lab.map fun x => (lab.map fun j => (if a.1.dom.Owns x j then r.t ((r.close a.1 S).getD 0) x j - r.t a.1.birth x j else 0).natAbs).sum).sum
  let U := (changedT Q y u t).val
  let closed := (List.range' (u + 1) (t - u)).flatMap fun s => ((r.v (s - 1)).filter fun g => !r.has s g).map fun g => (g, s)
  -- an unlisted pair has not changed
  let still := lab.all fun x => lab.all fun j => !decide (x ≤ j) || (U.1.any fun q => decide (q.C.dom.Owns x j)) || (U.2.any fun g => decide (g.dom.Owns x j)) || decide (r.t t x j = r.t u x j)
  return { runs := c.runs + 1
           wrong := c.wrong + tally (!(ans.all good && decide (A.length = L.length)))
           boxes := c.boxes + L.length
           flags := c.flags + A.countP Option.isNone
           needless := c.needless + ans.countP fun x => x.2.isNone && (flat false (r.lost u t) x.1).isSome
           nonzero := c.nonzero + ans.countP fun x => match x.2 with | some v => decide (v ≠ 0) | none => false
           full := c.full + F.length
           first := c.first + J.countP fun q => q.back
           last := c.last + J.countP fun q => !q.back
           crossings := c.crossings + closed.countP fun g => decide (g.1.dom.r₁ ≠ g.1.dom.c₁)
           triangles := c.triangles + closed.countP fun g => decide (g.1.dom.r₁ = g.1.dom.c₁)
           splits := c.splits + closed.countP fun g => decide (g.1.dom.r₁ = g.1.dom.c₁) && !(r.v g.2).any fun h => decide (h.dom = g.1.dom)
           cancel := c.cancel + ans.countP fun x => decide (x.2 = some 0) && decide (0 < shift.sum)
           badList := c.badList + tally (!still) }

def many (n S bad seed : ℕ) : Count := Id.run do
  let go : Rnd Count := do
    let mut c : Count := {}
    for _ in List.range n do c ← one S bad c
    return c
  return (go (mkStdGen seed)).1

end RangeLIS.Curve.TRun
