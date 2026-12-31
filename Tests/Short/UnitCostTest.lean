import Tests.Short.UnitTest

/-!
# A cost check of the group program that can fail

The units are toys with prices (`price`): what their contracts charge, `1 + m + g|src|` for a birth, `S` for an event, `g² S x` for a sweep, one birth for the finishing of a structure of lem:fixed.  All other steps are those of the real program `groupWith`.
Each command is compared with a bound of its own.  The bound is computed from the independent `clock` (which units hear the event, which are suspended, which are built) and from the constants of the program text: one step for a visit, one for a unit, one more than the number of names, and so on.  Nothing is fitted.
A sweep is not charged to the unit but to the period: "`(2ℓ+3) S` for each event since the last save" (`sweeps_all`).

**A model, not a measurement**: that a unit is dearer when it is older than `u x` cannot come from a toy by itself.  Here an event costs `S` more for each lifetime `u x` that has gone by; this is what a screen that is never built anew has to pay for its longer log.

The mutants are in `UnitCostMutants.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock.CostTest

open Steps Test
open RangeLIS.PaperText.Below (Ev)

/-! ### Toys with prices -/

def pay (n : ℕ) : Steps Unit := match n with
  | 0 => return ()
  | n + 1 => ⟨(), n + 1⟩

def baseOf (G : Given) : ℕ := 1 + G.Z.length + G.N.g * G.src.length

/-- Does the kind have sweeps; is it a structure of lem:fixed. -/
inductive Cls | small | swept | fixed
  deriving DecidableEq

/-- The price of an event for a unit with `a` events before it. -/
def eventPrice (u : ℕ) (c : Cls) (G : Given) (a : ℕ) : ℕ := G.N.S * if c = .fixed then 1 else 1 + a / (u * G.x)
def sweepPrice (G : Given) : ℕ := G.N.g ^ 2 * G.N.S * G.x
def finishPrice (c : Cls) (G : Given) : ℕ := match c with
  | .small => 1
  | .swept => sweepPrice G
  | .fixed => baseOf G

def price (u : ℕ) (c : Cls) (G : Given) (a : ℕ) : Cmd → ℕ
  | .event _ => eventPrice u c G a
  | .finish => finishPrice c G
  | .renew => 1

def dearG (u : ℕ) (cross : Bool) : GMaker where
  State := Toy × ℕ
  birth G := do
    pay (baseOf G)
    return (Toy.birth G, 0)
  act s D c := do
    pay (price u (if cross then .swept else .small) s.1.G s.2 c)
    let r ← (toyG cross).act s.1 D c
    return ((r.1, s.2 + if c.event?.isSome then 1 else 0), r.2)
  view s :=
    let V := (toyG cross).view s.1
    { V with all := do
        let l ← V.all
        pay (l.length + 1)
        return l }

def dearS (u : ℕ) (c : Cls) : SMaker where
  State := Toy × ℕ
  birth G := do
    pay (baseOf G)
    return (Toy.birth G, 0)
  act s D k := do
    pay (price u c s.1.G s.2 k)
    return (s.1.act D k, s.2 + if k.event?.isSome then 1 else 0)
  side s := s.1.legs

def dear (u : ℕ) : Makers := ⟨dearG u false, dearG u true, dearS u .swept, dearS u .small, dearS u .fixed, dearS u .fixed⟩

/-! ### The bound of one command, from the clock -/

/-- `nowT` and one more sort of `N` entries (`now_spec`). -/
def sortB (N : ℕ) : ℕ := (12 * DynLIS.CubeOuter.lg N + 18) * (N + 1)

/-- The number of terms of a toy. -/
def termsOf (κ : Kind) (G : Given) : ℕ := if κ = .leaf then (boxes 9 G.I.d G.I.e).length else if κ = .cross then 1 else 0

/-- *Suspend*: the old log, the points at `τ₀`, the birth with the rows of the one term, the events since `τ₀` in order, each told; the one name. -/
def suspendB (τ₀ D : ℕ) (U : Part) : ℕ := match (U.suspend τ₀ D).sus with
  | none => 0
  | some f =>
    let o := U.age - f.cs.length
    let w := f.cs.length
    (o + 1) + sortB (o + U.G.Z.length) + (baseOf f.G + 5 * (f.G.Z.length + 1) + sortB f.G.Z.length) + (w + 1) + (w * (1 + U.G.N.S) + 1) + 1 + 1

/-- *Event* for one unit: the unit, the price `S`. -/
def eventB (u τ₀ D : ℕ) (v : Ev) (U : Part) : ℕ :=
  1 + U.G.N.S + if U.sus.isNone ∧ (paper u).expire (U.age + 1) U.G.x then suspendB τ₀ D { U with cs := U.cs ++ [(D, .event v)] } else 0

/-- *Finish* for one unit, without the sweep. -/
def finishB (u τ₀ D : ℕ) (U : Part) : ℕ :=
  1 + 1 + 1 + match U.sus with
    | some f => baseOf f.G
    | none => if (paper u).tired U.age U.G.x then suspendB τ₀ D U + match (U.suspend τ₀ D).sus with | some f => baseOf f.G | none => 0 else 0

/-- A new unit: its birth and its names, read and written. -/
def newB (U : Part) : ℕ := baseOf U.G + 2 * (termsOf U.kind U.G + 1)

/-- *Build*, for the tree that the clock has built: the points are counted, and at a crossing filtered twice. -/
def buildB : Tree → ℕ
  | .leaf U => (U.G.Z.length + 1) + newB U
  | .cross U lo hi => 3 * (U.G.Z.length + 1) + newB U + buildB lo + buildB hi

/-- Its points now. -/
def pointsB (f : Fix) : ℕ := (f.cs.length + 1) + sortB (f.cs.length + f.G.Z.length)

/-- *Renew* for a unit that survives: its log since the save, its names. -/
def keepB (U : Part) : ℕ := 1 + 1 + (U.k + 1) + (termsOf U.kind U.G + 1)

/-- One path: a step for each visit, and for each unit the end of its list of names. -/
def treeEventB (u τ₀ D : ℕ) (v : Ev) : Tree → ℕ
  | .leaf U => 1 + if U.Hears v then eventB u τ₀ D v U + 1 else 0
  | .cross U lo hi => 1 + if U.Hears v then eventB u τ₀ D v U + 1 + treeEventB u τ₀ D v lo + treeEventB u τ₀ D v hi else 0

def treeFinishB (u τ₀ D : ℕ) : Tree → ℕ
  | .leaf U => 1 + if U.k = 0 then 0 else finishB u τ₀ D U
  | .cross U lo hi => 1 + if U.k = 0 then 0 else finishB u τ₀ D U + treeFinishB u τ₀ D lo + treeFinishB u τ₀ D hi

def treeRenewB (G : Given) (D : ℕ) : Tree → ℕ
  | .leaf U => 1 + if U.k = 0 then 0 else match U.sus with
    | some f => pointsB f + buildB (build G D (U.G.I.e - U.G.I.d).toNat U.G.I.d U.G.I.e f.points)
    | none => keepB U
  | .cross U lo hi => 1 + if U.k = 0 then 0 else treeRenewB G D lo + treeRenewB G D hi + match U.sus with
    | some f => pointsB f + (f.points.length + 1) + newB (Tree.recross D G U)
    | none => keepB U

/-- "`(2ℓ + 3) S` for each event of the period". -/
def sweepB (G : Given) (p : ℕ) : ℕ := (2 * (Nat.log 2 G.sd.n + 1) + 3) * G.N.S * p

/-- **The bound of a command** for the state `t` of the clock before it; `p`: the events since the last save. -/
def bound (u : ℕ) (G : Given) (t : State) (p : ℕ) (c : ℕ × Cmd) : ℕ := match c.2 with
  | .event v => treeEventB u t.save c.1 v t.tree + (t.start.map (eventB u t.save c.1 v)).getD 0
  | .finish => treeFinishB u t.save c.1 t.tree + (t.start.map fun U => 1 + finishB u t.save c.1 U).getD 0 + sweepB G p
  | .renew => treeRenewB G c.1 t.tree + (t.start.map fun U => 1 + match U.sus with
      | some f => pointsB f + (f.points.length + 1) + baseOf (startOf G c.1 f.points).G
      | none => keepB U).getD 0

def birthB (G : Given) : ℕ := let t := State.birth G; buildB t.tree + (t.start.map fun U => U.G.Z.length + 1 + baseOf U.G).getD 0

/-! ### The run -/

structure Bill where
  cmds : ℕ := 0
  refused : ℕ := 0
  /-- largest excess over the bound of one event, of one save -/
  eventOver : ℕ := 0
  saveOver : ℕ := 0
  /-- events whose cost is exactly the bound -/
  tight : ℕ := 0
  susEvent : ℕ := 0
  susSave : ℕ := 0
  built : ℕ := 0
  /-- units without an event in the period, at a save -/
  calm : ℕ := 0
  /-- most crossings; sweeps -/
  cross : ℕ := 0
  sweeps : ℕ := 0
  deriving Repr

def susOf (t : State) : ℕ := (t.parts.filter fun U => U.sus.isSome).length

/-- Play a life with the program `A` and compare each command with its bound. -/
def bill (A : GMaker) (u : ℕ) (r : Life) : Bill := Id.run do
  let b := A.birth r.G
  let mut s := b.val
  let mut t := State.birth r.G
  let mut p := 0
  let mut q : Bill := { refused := if b.cost ≤ birthB r.G then 0 else 1 }
  for c in r.cs do
    if c.2.event?.isSome then p := p + 1
    let B := bound u r.G t p c
    let x := A.act s c.1 c.2
    let t' := State.step (paper u) r.G t c
    let exc := x.cost - B
    let isE := c.2.event?.isSome
    q := { q with
      cmds := q.cmds + 1
      refused := q.refused + if exc = 0 then 0 else 1
      eventOver := if isE then max q.eventOver exc else q.eventOver
      saveOver := if isE then q.saveOver else max q.saveOver exc
      tight := q.tight + if isE ∧ x.cost = B then 1 else 0
      susEvent := q.susEvent + if isE then susOf t' - susOf t else 0
      susSave := q.susSave + if c.2.isFinish then susOf t' - susOf t else 0
      built := q.built + if isE ∨ c.2.isFinish then 0 else (t'.parts.filter fun U => U.G.I.D₀ = c.1).length
      calm := q.calm + if c.2.isFinish then (t.parts.filter fun U => U.k = 0).length else 0
      cross := max q.cross (t'.parts.filter fun U => U.kind = .cross).length
      sweeps := q.sweeps + if c.2.isFinish then (t'.parts.filter fun U => U.kind = .cross ∧ U.k ≠ 0 ∧ U.sus.isNone).length else 0 }
    s := x.val.1
    t := t'
    if ¬ isE ∧ ¬ c.2.isFinish then p := 0
  return q

/-- The numbers: `S = 4`, `u = 16`; `|Z| = 3n/4`, so the mass is about `3n/64`; a period `p ≥ g² · mass` is allowed. -/
def lifeN (n g mode seed p : ℕ) (src : Bool) : Life := lifeOf n 4 g 0 p mode seed (2 * n) 0 n 0 n (if src then [(n, 3), (n / 2, n / 2), (3, n - 1)] else [])
def u : ℕ := 16
def right : GMaker := groupWith (fun _ => paper u) (dear u)

def Bill.show (q : Bill) : String := s!"{q.cmds} commands, {q.refused} refused, {q.tight} events exactly at the bound; suspended {q.susEvent} at events, {q.susSave} at saves; {q.built} units built at saves; {q.calm} calm units; {q.cross} crossings; {q.sweeps} sweeps"

/-- Print, and fail if the program is refused or if something never happened. -/
def accept (l : List Life) : IO Unit := do
  let qs := l.map (bill right u)
  for q in qs do IO.println s!"right: {q.show}"
  if qs.any fun q => q.refused ≠ 0 then throw (IO.userError "THE RIGHT PROGRAM IS REFUSED")
  let all := fun f : Bill → ℕ => (qs.map f).sum = 0
  if all (·.susEvent) ∨ all (·.susSave) ∨ all (·.built) ∨ all (·.calm) ∨ all (·.cross) ∨ all (·.sweeps) ∨ all (·.tight) then throw (IO.userError "THE RUNS ARE VACUOUS")

#eval accept [lifeN 64 2 0 1 16 false, lifeN 64 2 2 5 16 true, lifeN 128 2 0 2 32 true, lifeN 128 1 1 3 8 false, lifeN 128 2 2 4 32 true]

end RangeLIS.Short.Clock.CostTest
