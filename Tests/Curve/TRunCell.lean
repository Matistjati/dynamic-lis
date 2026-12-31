import Tests.Curve.TRun
import RangeLIS.Curve.TCellDefs

/-!
# A run of `cellT` and `twoT` on random slabs, against brute force

**Paper:** `lem:dates`.

A slab of `N` slots at two dates, a high cell `X × Z`, and layers whose pivots are the vertices of a random staircase of the grid (slots go down, heights go up, one unit at a time).  Every increasing path crosses such a staircase in a vertex, so every pair has a contact in every whole staircase.
For `twoT` the layers may have holes; one whole staircase is enough.  The restricted oracles and the leg screens are exact brute force.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.TRun

open Steps

/-- The vertices from `(slot, height)` up to `(0, top)`. -/
def stairs : ℕ → ℕ → ℤ → ℤ → Rnd (List (ℕ × ℤ))
  | 0, s, h, _ => return [(s, h)]
  | f + 1, s, h, top => do
    let c ← rnd 0 1
    if s = 0 ∧ h = top then return [(s, h)]
    else if (c = 0 ∧ 0 < s) ∨ h = top then return (s, h) :: (← stairs f (s - 1) h top)
    else return (s, h) :: (← stairs f s (h + 1) top)

abbrev Slab := List (Option ℤ)

def legA (P : Array (ℕ × ℤ)) (a : Slab) (x p : ℤ) : ℤ := let q := P.getD p.toNat (0, 0); lis (a.take q.1) x q.2
def legC (P : Array (ℕ × ℤ)) (a : Slab) (p j : ℤ) : ℤ := let q := P.getD p.toNat (0, 0); lis (a.drop q.1) q.2 j
def high (P : Array (ℕ × ℤ)) (p : ℤ) : ℤ := (P.getD p.toNat (0, 0)).2

def run (l h : ℤ) : List ℤ := (List.range (h + 1 - l).toNat).map fun (i : ℕ) => l + i

/-- The maximum of `f` on `l … r` with its first place (`late`: the mutant that takes the last place). -/
def peak (late : Bool) (f : ℤ → ℤ) (l r : ℤ) : ℤ × ℤ := (run l r).foldl (fun b p => if b.1 < f p ∨ (late ∧ b.1 = f p) then (f p, p) else b) (f l, l)

def fixed (late : Bool) (P : Array (ℕ × ℤ)) (a : Slab) : Fixed where
  p₀ := 0
  p₁ := P.size - 1
  d := 5
  lo := fun x => ⟨((run 0 (P.size - 1)).find? fun p => decide (x ≤ high P p)).getD P.size, 1⟩
  hi := fun j => ⟨((run 0 (P.size - 1)).filter fun p => decide (high P p ≤ j)).getLast?.getD (-1), 1⟩
  ask := fun x j l r => ⟨peak late (fun p => legA P a x p + legC P a p j) l r, 1⟩

/-- The exact screen of a matrix; `dead`: the mutant that never sees a change. -/
def exact (dead : Bool) (D : ℤ → ℤ → ℤ) : Screen where
  points := fun L => ⟨L.map fun x => if dead then 0 else D x.1 x.2, 1⟩
  test := fun L => ⟨L.map fun b =>
    let c := D b.r₁ b.c₁
    if dead then some 0 else if (run b.r₁ b.r₂).all fun p => (run b.c₁ b.c₂).all fun j => decide (D p j = c) then some c else none, 1⟩

/-- The layer of a staircase between the slab `a` (the endpoint) and `a'` (the date `s`).  `bad`: 11 the first leg is not screened, 12 the second leg is not screened, 13 the last contact instead of the first. -/
def layer (bad : ℕ) (P : Array (ℕ × ℤ)) (a a' : Slab) : EndLayer where
  base := fixed (bad = 13) P a
  QA := exact (bad = 11) fun x p => if x ≤ high P p then legA P a' x p - legA P a x p else 0
  QC := exact (bad = 12) fun p j => if high P p ≤ j then legC P a' p j - legC P a p j else 0

structure Seen where
  runs : ℕ := 0
  boxes : ℕ := 0
  wrong : ℕ := 0
  nonzero : ℕ := 0
  flags : ℕ := 0
  needless : ℕ := 0
  /-- boxes with `P_0 ∩ P_1 = ∅` in some layer -/
  apart : ℕ := 0
  pairs : ℕ := 0
  wrongPairs : ℕ := 0
  /-- layers without a contact at a pair -/
  missing : ℕ := 0
  contacts : ℕ := 0
  deriving Repr

def event (a : Slab) : Rnd Slab := do
  let i ← rnd 0 (a.length - 1)
  let h ← rnd 1 M
  return a.set i (match a.getD i none with | some _ => none | none => some (h : ℤ))

def sortedIn (l h : ℤ) (k : ℕ) : Rnd (Array ℤ) := do
  let L ← (List.range k).mapM fun _ => rnd l.toNat h.toNat
  return ((L.map fun (x : ℕ) => (x : ℤ)).mergeSort (· ≤ ·)).toArray

/-- What brute force says about one layer at one pair: the first contact. -/
def contact (P : Array (ℕ × ℤ)) (a : Slab) (x j : ℤ) : Option ℤ :=
  (run 0 (P.size - 1)).find? fun p => decide (x ≤ high P p ∧ high P p ≤ j) && decide (legA P a x p + legC P a p j = lis a x j)

def oneCell (bad : ℕ) (c : Seen) : Rnd Seen := do
  let a ← (List.range N).mapM fun _ => do let c ← rnd 0 9; return if 1 ≤ c ∧ c ≤ M then some (c : ℤ) else none
  let k ← rnd 0 4
  let mut a' := a
  for _ in List.range k do a' ← event a'
  let x₁ ← rnd 0 (M - 1)
  let x₀ ← rnd 0 x₁
  let z₀ ← rnd x₁ M
  let z₁ ← rnd z₀ M
  let mut Ps : List (Array (ℕ × ℤ)) := []
  for _ in List.range 3 do Ps := (← stairs 40 N x₀ z₁).toArray :: Ps
  let T := fun (b : Slab) x j => lis b x j
  -- the raw screen
  let m ← rnd 1 5
  let r ← sortedIn x₀ x₁ (2 * m)
  let q ← sortedIn z₀ z₁ (2 * m)
  let L := (List.range m).map fun i => (⟨r.getD (2 * i) 0, r.getD (2 * i + 1) 0, q.getD (2 * i) 0, q.getD (2 * i + 1) 0⟩ : Box)
  let ans := L.zip (cellT (Ps.map fun P => layer bad P a a') L).val
  let D := fun x j => T a' x j - T a x j
  let same := fun (b : Box) (v : ℤ) => (run b.r₁ b.r₂).all fun x => (run b.c₁ b.c₂).all fun j => decide (D x j = v)
  let gap := fun (b : Box) => Ps.any fun P =>
    match contact P a b.r₁ b.c₁, contact P a b.r₂ b.c₂, contact P a' b.r₁ b.c₁, contact P a' b.r₂ b.c₂ with
    | some s, some t, some s', some t' => decide (t < s' ∨ t' < s)
    | _, _, _, _ => false
  -- values and contacts, the other layers with holes (14: also the only whole one, which counts as zero)
  let mut Hs : List (Array (ℕ × ℤ)) := []
  for P in Ps do
    let keep ← P.toList.mapM fun v => do let c ← rnd 0 2; return if c = 0 then none else some v
    Hs := (keep.filterMap id).toArray :: Hs
  let Es := (if bad = 14 then [] else Ps.take 1) ++ Hs
  let xs ← sortedIn x₀ x₁ m
  let js ← sortedIn z₀ z₁ m
  let X := (List.range m).map fun i => (xs.getD i 0, js.getD i 0)
  let two := X.zip (twoT (Es.map fun P => layer bad P a a') X).val
  let right := fun (y : (ℤ × ℤ) × Two) => decide (y.2.1.1 = T a y.1.1 y.1.2 ∧ y.2.2.1 = T a' y.1.1 y.1.2 ∧ y.2.1.2 = Es.map (fun P => contact P a y.1.1 y.1.2) ∧ y.2.2.2 = Es.map (fun P => contact P a' y.1.1 y.1.2))
  let some' := two.flatMap fun y => y.2.1.2 ++ y.2.2.2
  return { runs := c.runs + 1
           boxes := c.boxes + L.length
           wrong := c.wrong + (ans.countP fun x => match x.2 with | some v => !same x.1 v | none => false) + (L.length - ans.length)
           nonzero := c.nonzero + ans.countP fun x => match x.2 with | some v => decide (v ≠ 0) | none => false
           flags := c.flags + ans.countP fun x => x.2.isNone
           needless := c.needless + ans.countP fun x => x.2.isNone && same x.1 (D x.1.r₁ x.1.c₁)
           apart := c.apart + L.countP gap
           pairs := c.pairs + X.length
           wrongPairs := c.wrongPairs + (two.countP fun y => !right y) + (X.length - two.length)
           missing := c.missing + some'.countP Option.isNone
           contacts := c.contacts + some'.countP Option.isSome }

def manyCells (n bad seed : ℕ) : Seen := Id.run do
  let go : Rnd Seen := do
    let mut c : Seen := {}
    for _ in List.range n do c ← oneCell bad c
    return c
  return (go (mkStdGen seed)).1

end RangeLIS.Curve.TRun
