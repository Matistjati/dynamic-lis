import RangeLIS.Short.ClaimsUnits

/-!
# Short proof, the clock of a group: units, ages, suspension, and the order of work

**Paper:** `sec:sizes`, `sec:periods` (procedures *Event* and *Save*), `lem:suspend`.  Without scores: only points, events, dates and sizes.

A group is told its commands by its parent (`Cmd`): `event`, then at a save `finish` (lines 1, 3, 4 of *Save*) and `renew` (lines 5 to 8).  This file says what commands each unit of the group gets from that.  So the machine is made of `Life`s, and the contracts of the units (`ClaimsUnits.lean`) can be used for each of them.

| words of the text | here |
|---|---|
| "We halve the range again and again until a node has at most `S²` points or only one height" | `build` |
| leaf unit, crossing unit, starting unit (one leg calculation, or a bottom unit) | `Kind`, `Tree`, `startOf` |
| "its age": the events that concern the unit since its birth | `Part.age` |
| *Event*, line 1, 2: "if the unit is not suspended and its age is `u x` now: Suspend it, with the date `τ₀` of the last save" | `Part.event` |
| *Save*, line 1: "each unit that is not suspended and has an age of at least `u x / 2`: Suspend it, with the date `τ₀` of the old save" | `Part.finish`, first line |
| line 3, 4: Finish, Advance | the command `finish` for the unit, or for its structure of lem:fixed |
| line 5, 8: "replace the suspended units"; "If a leaf unit has more than `S²` points when it is replaced, its node is divided further" | `Tree.renew`, `Part.reborn` |
| line 6, 7 | the command `renew` for a unit with an event in the period that is not suspended |
| "Suspend builds the structure of lem:fixed for the date `τ₀` … Then it gives it all events since `τ₀` … Later events go only to this structure" | `Fix`, `Part.suspend` |
| everything that was ever built, each with its commands | `State.jobs` |

`Rule`: when a unit is suspended.  `paper u` is the rule of the text; other rules are the mutants of `ClockMutant.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Seed)

/-! ### Lists of points -/

/-- Insert by the slot. -/
def putPt (c : PaperText.Below.Pt) : List PaperText.Below.Pt → List PaperText.Below.Pt
  | [] => [c]
  | c' :: l => if c.1 ≤ c'.1 then c :: c' :: l else c' :: putPt c l

def onePt (Z : List PaperText.Below.Pt) (v : Ev) : List PaperText.Below.Pt := if v.ins then putPt v.c Z else Z.erase v.c

/-- The points after some events. -/
def after (Z : List PaperText.Below.Pt) (vs : List (ℕ × Ev)) : List PaperText.Below.Pt := vs.foldl (fun Z v => onePt Z v.2) Z

/-- The events among commands. -/
def evs (cs : List (ℕ × Cmd)) : List (ℕ × Ev) := cs.filterMap fun c => c.2.event?.map fun v => (c.1, v)
/-- Events as commands. -/
def told (vs : List (ℕ × Ev)) : List (ℕ × Cmd) := vs.map fun v => (v.1, .event v.2)

/-! ### Units -/

inductive Kind
  | leaf | cross | leg | bottom | fixTrans | fixLeg
  deriving DecidableEq, Repr

/-- **Something that was built**, with all its commands. -/
structure Job where
  kind : Kind
  life : Life

/-- The structure of lem:fixed that stands for a unit suspended at the date `stop`; `G.I.D₀` is `τ₀`. -/
structure Fix where
  stop : ℕ
  G : Given
  cs : List (ℕ × Cmd)

/-- **A unit** of a group: what was given at its birth, its commands, the number `k` of events since the last save, and if it is suspended the structure in its place. -/
structure Part where
  kind : Kind
  G : Given
  cs : List (ℕ × Cmd)
  k : ℕ
  sus : Option Fix

/-- When a unit is suspended, from its age and its size: at an event, and at a save. -/
structure Rule where
  expire : ℕ → ℕ → Bool
  tired : ℕ → ℕ → Bool

/-- "its age is `u x` now"; "an age of at least `u x / 2`". -/
def paper (u : ℕ) : Rule := ⟨fun a x => decide (a = u * x), fun a x => decide (u * x ≤ 2 * a)⟩

namespace Part
variable (R : Rule) (τ₀ D : ℕ) (U : Part)

def age : ℕ := (evs U.cs).length

/-- "the event concerns the unit" -/
def Hears (v : Ev) : Prop := U.G.I.d < v.c.2 ∧ v.c.2 ≤ U.G.I.e
instance (v : Ev) : Decidable (U.Hears v) := by unfold Hears; infer_instance

/-- The kind of the structure in its place: for the legs, or for the transfer. -/
def fixKind : Kind := match U.kind with
  | .leg | .bottom => .fixLeg
  | _ => .fixTrans

/-- *Suspend* at the date `D`, with the date `τ₀` of the last save. -/
def suspend : Part := { U with sus := some ⟨D, { U.G with I := { U.G.I with D₀ := τ₀ }, Z := after U.G.Z ((evs U.cs).filter fun v => decide (v.1 ≤ τ₀)) },
  told ((evs U.cs).filter fun v => decide (τ₀ < v.1))⟩ }

/-- *Event* for one unit that the event concerns. -/
def event (v : Ev) : Part := match U.sus with
  | some f => { U with k := U.k + 1, sus := some { f with cs := f.cs ++ [(D, .event v)] } }
  | none =>
    let U' : Part := { U with cs := U.cs ++ [(D, .event v)], k := U.k + 1 }
    if R.expire U'.age U'.G.x then U'.suspend τ₀ D else U'

/-- *Save*, lines 1 to 4, for one unit; `τ₀` is the date of the old save. -/
def finish : Part :=
  let U' : Part := if U.sus.isNone ∧ R.tired U.age U.G.x then U.suspend τ₀ D else U
  match U'.sus with
  | some f => { U' with sus := some { f with cs := f.cs ++ [(D, .finish)] } }
  | none => if U'.k = 0 then U' else { U' with cs := U'.cs ++ [(D, .finish)] }

/-- *Save*, lines 6 and 7, for a unit that survives. -/
def renew : Part := if U.k = 0 then U else { U with cs := U.cs ++ [(D, .renew)], k := 0 }

/-- What was built for this unit. -/
def jobs : List Job := match U.sus with
  | some f => [⟨U.kind, ⟨U.G, U.cs, f.stop⟩⟩, ⟨U.fixKind, ⟨f.G, f.cs, D⟩⟩]
  | none => [⟨U.kind, ⟨U.G, U.cs, D⟩⟩]

/-- The points at present of a suspended unit. -/
def _root_.RangeLIS.Short.Clock.Fix.points (f : Fix) : List PaperText.Below.Pt := after f.G.Z (evs f.cs)

end Part

/-! ### The height tree -/

/-- **A height tree** with its units. -/
inductive Tree
  | leaf (U : Part)
  | cross (U : Part) (lo hi : Tree)

/-- A new unit of a height tree in the place of the group `G`, on the heights `[d, e]`, at the date `D`. -/
def treePart (G : Given) (D : ℕ) (κ : Kind) (d e : ℤ) (x : ℕ) (mid : ℤ) (Z : List PaperText.Below.Pt) : Part :=
  ⟨κ, ⟨G.N, G.sd, ⟨G.I.g, G.I.a, G.I.b, d, e, D⟩, Z, [], 0, x, mid⟩, [], 0, none⟩

/-- The height tree of the points `Z` with heights in `(d, e]`; `f ≥ e - d`. -/
def build (G : Given) (D : ℕ) : ℕ → ℤ → ℤ → List PaperText.Below.Pt → Tree
  | 0, d, e, Z => .leaf (treePart G D .leaf d e 1 0 Z)
  | f + 1, d, e, Z =>
    if Z.length ≤ G.N.S ^ 2 ∨ e ≤ d + 1 then .leaf (treePart G D .leaf d e 1 0 Z)
    else
      let μ := (d + e + 1) / 2
      .cross (treePart G D .cross d e (sizeOf G.N.S Z.length) μ Z)
        (build G D f d (μ - 1) (Z.filter fun c => decide (d < c.2 ∧ c.2 ≤ μ - 1))) (build G D f μ e (Z.filter fun c => decide (μ < c.2 ∧ c.2 ≤ e)))

namespace Tree
variable (R : Rule) (τ₀ D : ℕ)

/-- *Event*: the units on one path. -/
def event (v : Ev) : Tree → Tree
  | .leaf U => if U.Hears v then .leaf (U.event R τ₀ D v) else .leaf U
  | .cross U lo hi => if U.Hears v then .cross (U.event R τ₀ D v) (event v lo) (event v hi) else .cross U lo hi

def finish : Tree → Tree
  | .leaf U => .leaf (U.finish R τ₀ D)
  | .cross U lo hi => .cross (U.finish R τ₀ D) (finish lo) (finish hi)

/-- A crossing after the save: the same `μ`, new points, new size. -/
def recross (G : Given) (U : Part) : Part := match U.sus with
  | some f => treePart G D .cross U.G.I.d U.G.I.e (sizeOf G.N.S f.points.length) U.G.mid f.points
  | none => U.renew D

/-- *Save*, lines 5 to 8, for the units of the height tree. -/
def renew (G : Given) : Tree → Tree
  | .leaf U => match U.sus with
    | some f => build G D (U.G.I.e - U.G.I.d).toNat U.G.I.d U.G.I.e f.points
    | none => .leaf (U.renew D)
  | .cross U lo hi => .cross (recross D G U) (renew G lo) (renew G hi)

/-- The units. -/
def parts : Tree → List Part
  | .leaf U => [U]
  | .cross U lo hi => U :: (parts lo ++ parts hi)

end Tree

/-! ### The group -/

/-- The starting unit: "If it has at most `2 S` points at birth, it is a bottom unit … Otherwise it consists of one leg calculation". -/
def startOf (G : Given) (D : ℕ) (Z : List PaperText.Below.Pt) : Part :=
  if Z.length ≤ 2 * G.N.S then ⟨.bottom, { G with I := { G.I with D₀ := D }, Z := Z, x := 1 }, [], 0, none⟩
  else ⟨.leg, { G with I := { G.I with D₀ := D }, Z := Z, x := sizeOf G.N.S Z.length }, [], 0, none⟩

/-- **The group**: height tree, starting unit, the date of the last save, and the units that are gone. -/
structure State where
  tree : Tree
  start : Option Part
  save : ℕ
  old : List Job

/-- The suspended ones: they are replaced. -/
def deads (D : ℕ) (Us : List Part) : List Job := (Us.filter fun U => U.sus.isSome).flatMap fun U => U.jobs D

namespace State
variable (R : Rule) (G : Given)

/-- At the birth of the group. -/
def birth : State := ⟨build G G.I.D₀ (G.I.e - G.I.d).toNat G.I.d G.I.e G.Z, if G.src = [] then none else some (startOf G G.I.D₀ G.Z), G.I.D₀, []⟩

variable (s : State)

/-- The present units. -/
def parts : List Part := s.tree.parts ++ s.start.toList

/-- The starting unit after the save. -/
def restart (D : ℕ) (U : Part) : Part := match U.sus with
  | some f => startOf G D f.points
  | none => U.renew D

/-- **One command of the parent.** -/
def step (c : ℕ × Cmd) : State := match c.2 with
  | .event v => { s with tree := s.tree.event R s.save c.1 v, start := s.start.map fun U => U.event R s.save c.1 v }
  | .finish => { s with tree := s.tree.finish R s.save c.1, start := s.start.map fun U => U.finish R s.save c.1 }
  | .renew => ⟨s.tree.renew c.1 G, s.start.map (restart G c.1), c.1, s.old ++ deads c.1 s.parts⟩

/-- Everything that was ever built, at the date `D`. -/
def jobs (D : ℕ) : List Job := s.old ++ s.parts.flatMap fun U => U.jobs D

end State

/-- **The clock** of the group with the life `r`, after `k` commands. -/
def clock (R : Rule) (r : Life) (k : ℕ) : State := (r.cs.take k).foldl (State.step R r.G) (State.birth r.G)

/-! ### The bill -/

/-- `1 + m + g |src|`, and `S²` for a crossing: after a replacement it may have few points, but its size is at least 1 ("Nodes are never joined"). -/
def Job.base (J : Job) : ℕ := 1 + J.life.G.Z.length + J.life.G.N.g * J.life.G.src.length + if J.kind = .cross then J.life.G.N.S ^ 2 else 0

/-- The number of commands. -/
def Job.len (J : Job) : ℕ := J.life.cs.length

/-- "`y`": the size in the sweeps of a job. -/
def Job.y (J : Job) : ℕ := match J.kind with
  | .cross => J.life.G.x
  | .leg => mass J.life J.len
  | _ => 0

/-- What the text pays by events: births, `S` for each event of a unit, and the finishing of a structure of lem:fixed. -/
def Job.money (J : Job) : ℕ := (1 + J.life.finishes J.len * if J.kind = .fixTrans ∨ J.kind = .fixLeg then 1 else 0) * J.base + J.life.events J.len * J.life.G.N.S

/-- What the text pays by the period: `x` for each save in which the job was swept.  The sweep falls due at `finish`. -/
def Job.sweep (J : Job) : ℕ := J.life.finishes J.len * J.y

end RangeLIS.Short.Clock
