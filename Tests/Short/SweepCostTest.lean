import Tests.Short.SweepTest

/-!
# A cost check of the real sweep that can fail

`LowCostTest.lean` gives the kit of the low units the price of its contract; here the real *Sweep* runs (`lowSweepT`, `sec:sweep`), with its live maxima, versions and stores.  Reading a view costs one step.

**The bound** walks over the lines of the procedure and adds the prices of single library calls (one raise in one item, one search, one store), each measured in the state in which it is made:
* line 1, once for each term of each group;
* line 2, once for all groups: "find all drops of `dv` by binary searches";
* *Raise*, "for each term that has the sites `x''-1` and `x''`": the driver finds these items itself, from the boxes of the terms;
* lines 3 to 7, group by group: one search for each drop of the incoming family.

| mutant | extra work |
|---|---|
| `units` | a sweep of its own for each of the `t` units of the level |
| `raises` | each drop is raised in all terms of the group |
| `ends` | each search asks all terms of the group, not only those with this end |
-/

set_option autoImplicit false

namespace RangeLIS.Short.SweepTest.CostTest

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Low
open RangeLIS.Curve.Ind (Place)
open RangeLIS.BelowHalf.Store (Vec Table)
open RangeLIS.Curve.Text (L)
open DynLIS.CubeBlock (K3.last)
open DynLIS.CubeOuter (lg)

/-! ### The scene -/

structure Scn where
  n : ℕ
  t : ℕ
  I : Place
  μ : ℤ
  dv : ℤ → Steps ℤ
  vs : List (List TermView)

/-- `t` groups with 6 slots each and a point in each slot; random terms (`SweepTest.terms`) for the heights `0 … n`. -/
def scn (n t seed : ℕ) : Scn :=
  let s := 6 * t
  let Z : List Pt := (List.range s).map fun j : ℕ => (((j + 1 : ℕ) : ℤ), (((j * 7 % s + 1) * n / s : ℕ) : ℤ))
  let cut := fun f : ℕ => ((6 * f : ℕ) : ℤ)
  let vs := ((List.range t).mapM fun f => terms n (Z.filter fun c => cut f < c.1 ∧ c.1 ≤ cut (f + 1)) (cut f) (cut (f + 1)) (n + 2) 0 n).run seed |>.1
  let dT := tab 0 n n n (tra n Z 0 s)
  ⟨n, t, ⟨false, 0, s, 0, n, 0⟩, n, fun x => look dT 0 n (min x n) n, vs⟩

variable (S : Scn)

def Scn.G (f : ℕ) : GView := viewOf (S.vs.getD (f - 1) [])

/-! ### The bound -/

/-- The bound so far, and what a run has exercised: drops, raises in items, items passed by drops in all. -/
structure Bill where
  cost : ℕ := 0
  drops : ℕ := 0
  raises : ℕ := 0
  items : ℕ := 0
deriving Repr

/-- The items of the terms with the sites `x - 1` and `x`, and the price of finding them: a view, the terms with the site `x`, and a dictionary access and a list for each one that has `x - 1`, too. -/
def acrossB (T : List TermView) (x : ℤ) : List ℕ × ℕ :=
  let d := lg S.n
  let starts := (T.foldl (fun (a : List (TermView × ℕ) × ℕ) τ => ((τ, a.2) :: a.1, a.2 + (τ.items d).length)) ([], 0)).1.reverse
  let here := starts.filter fun p => decide (p.1.box.X₀ ≤ x ∧ x ≤ p.1.box.X₁)
  let both := here.filter fun p => decide (p.1.box.X₀ < x)
  (both.flatMap fun p => List.range' p.2 (p.1.items d).length,
    1 + (here.length * 2 + 1) + (both.map fun p => (2 * L S.n + 1) + ((p.1.items d).length + 1)).sum)

/-- One raise from the site `x` on: the items, and for each one a tick, the table twice, and the live maximum. -/
def raiseB (B : Low.Block Ver) (T : List TermView) (x : ℤ) (A : Table Ver) : (ℕ × Table Ver) × ℕ :=
  let (ks, c) := acrossB S T x
  (ks.foldl (fun (a : ℕ × Table Ver) (k : ℕ) =>
    let s := a.2.get k
    match s.val with
    | none => (a.1 + 1 + s.cost, a.2)
    | some v =>
      let v' := (B.term k).bump v x
      let A' := a.2.put k v'.val
      (a.1 + 1 + s.cost + v'.cost + A'.cost, A'.val)) (c + 1, A), ks.length)

/-- One group (lines 3 to 7): the starts, the rises of the first name, its profile, and then one raise and one search for each drop. -/
def groupB (B : Low.Block Ver) (T : List TermView) (f : Entry) (F : Stair) (b : Bill) : Bill × Stair := Id.run do
  let (a, n₁, d, e) := (S.I.d, S.μ, S.I.d, S.I.e)
  let T₀ := Table.start 0 B.N
  let T₁ := installT B B.N 0 T₀.val
  let mut c := T₀.cost + T₁.cost + 1
  let mut A := T₁.val
  let mut r := 0
  for x in F.rises do
    let w := raiseB S B T x A
    c := c + 1 + w.1.1; A := w.1.2; r := r + w.2
  let o := outputT B f A a d
  let R := climbT e (outputT B f A a) (e - d).toNat d o.val
  let N := Vec.start a n₁
  let V := Table.start 0 F.drops.length
  let V' := V.val.put 0 A
  c := c + o.cost + R.cost + (F.drops.length + 1) + N.cost + V.cost + V'.cost + 1
  let mut num := N.val
  let mut tab := V'.val
  let mut out : List (ℤ × ℤ) := []
  let mut m : ℤ := 0
  for p in F.drops do
    let w := if p.2 < e then raiseB S B T (p.2 + 1) A else ((0, A), 0)
    let A₀ := A
    A := w.1.2; r := r + w.2
    let A₁ := A
    let q := K3.last d e fun j => do
      let u ← outputT B f A₀ (p.1 - 1) j
      let u' ← outputT B f A₁ p.1 j
      return decide (u' < u)
    let N := num.set zeroCold p.1 n₁ (m + 1)
    let V := tab.put (m + 1) A
    c := c + 1 + w.1.1 + q.cost + N.cost + V.cost
    num := N.val; tab := V.val; m := m + 1; out := (p.1, q.val) :: out
  return ({ cost := b.cost + c, drops := b.drops + F.drops.length, raises := b.raises + r, items := b.items + F.drops.length * B.N }, ⟨o.val, R.val, out.reverse⟩)

/-- The whole procedure. -/
def bill : Bill := Id.run do
  let (a, n₁, d, e) := (S.I.d, S.μ, S.I.d, S.I.e)
  let P := (List.range S.t).map fun f => preOneT S.n (S.G (f + 1))
  let D := dropsOfT S.I.d S.μ S.dv
  let mut b : Bill := { cost := (P.map fun p => p.cost + 1).sum + 1 + D.cost + (S.t + 1) }
  let mut F := D.val
  for (p, f) in P.zipIdx do
    let A := famT a n₁ d e F
    let r := groupB S p.val.block (S.vs.getD f []) (famReadT A.val) F { b with cost := b.cost + 1 + A.cost }
    b := r.1; F := r.2
  let A := famT a n₁ d e F
  let X := crossT a n₁ e F
  return { b with cost := b.cost + 1 + A.cost + X.cost + (S.t + 1) + (S.t + 1) }

/-! ### Mutants and verdicts -/

abbrev Prog := Scn → ℕ
def right : Prog := fun S => (lowSweepT S.n S.t S.I S.μ S.dv S.G).cost + (S.t + 1)     -- the last list is made an array: not counted by the program
def units : Prog := fun S => ((List.range S.t).map fun _ => right S).sum
def withViews (g : GView → GView) : Prog := fun S => (lowSweepT S.n S.t S.I S.μ S.dv fun f => g (S.G f)).cost + (S.t + 1)
def raises : Prog := withViews fun V => { V with sites := fun _ => V.all }
def ends : Prog := withViews fun V => { V with ends := fun _ => V.all }

def accept (n t seed : ℕ) : IO Unit := do
  let S := scn n t seed
  let b := bill S
  let c := right S
  IO.println s!"right: heights {n}, groups {t}: cost {c}, bound {b.cost}; drops {b.drops}, raises {b.raises}, drops times items {b.items}"
  if b.cost < c then throw (IO.userError "THE RIGHT PROGRAM IS REFUSED")
  if b.drops = 0 ∨ b.raises = 0 ∨ b.items ≤ b.raises then throw (IO.userError "THE RUN IS VACUOUS")

def refuse (name : String) (w : Prog) (n t n' t' seed : ℕ) : IO Unit := do
  let S := scn n t seed
  let S' := scn n' t' seed
  let (b, b', c, c') := ((bill S).cost, (bill S').cost, w S, w S')
  IO.println s!"{name}: cost {c}, bound {b}; cost {c'}, bound {b'}"
  if c ≤ b ∨ c' ≤ b' then throw (IO.userError s!"MUTANT {name} IS ACCEPTED")
  if 2 * (c' - b') < 3 * (c - b) then throw (IO.userError s!"MUTANT {name}: the excess does not grow")

end RangeLIS.Short.SweepTest.CostTest
