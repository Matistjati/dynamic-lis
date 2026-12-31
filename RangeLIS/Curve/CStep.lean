import RangeLIS.Curve.CMake
import RangeLIS.Curve.TKitTest

/-!
# The composition: one explicit `Step`

**Paper:** `thm:levels`.

`GroupSt.kit`: the terms of a group as `TermKit`, without searches; `GroupSt.terms`: with them.  `eventT`, `exposeT`, `openT`: the commands.  **`compose T B`**: the program of the step from the programs `T`; `B` is the exponent of `Truth.Ok`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.BelowHalf.Store (Table)
open WaveLIS (Point)

variable {T : Tools} {A A' : Maker}

/-! ### The terms -/

abbrev highKit (T : Tools) (A : Maker) : HighKit (T.small.High ⊕ (T.high A).St) := T.small.high.sum (T.high A).kit
abbrev flatKit (T : Tools) (A' : Maker) : FlatKit (T.small.Flat ⊕ (T.low A').St) := T.small.flat.sum (T.low A').kit

namespace GroupSt

variable (s : GroupSt T A A')

/-- The high cell with the name of `C`. -/
def hi (C : Term) : Option (T.small.High ⊕ (T.high A).St) := (s.cells[C.name]?).bind (Sum.elim some fun _ => none)
def fl (C : Term) : Option (T.small.Flat ⊕ (T.low A').St) := (s.cells[C.name]?).bind (Sum.elim (fun _ => none) some)

/-- A solver that is never asked. -/
def noFixed : Fixed := ⟨0, 0, 0, fun _ => return 0, fun _ => return 0, fun _ _ _ _ => return (0, 0)⟩

/-- **The terms after the last event**, without searches.  Every program looks up its cell **first** and is then a function of this one cell: some of them stay in searches and captures while later events write `cells`, so they must not name the array (`COST_MODEL.md`). -/
def kit : TermKit where
  b := s.fx.b
  ext := 4 * s.fx.sd.n + 4
  steep := 8 * s.fx.sd.n + 8
  Grab := Option ((highKit T A).Grab ⊕ (flatKit T A').Grab)
  σ := Unit
  τ := Unit
  high C := (s.hi C).isSome
  tag C γ := Nat.pair C.name γ
  stand C := ((s.hi C).map (highKit T A).stand).getD []
  stay C := let c := s.hi C; fun l d => (c.map fun x => (highKit T A).stay x l d).getD noFixed
  mark C := let c := s.hi C; fun l q => (c.map fun x => (highKit T A).mark x l q).getD (return (0, 0))
  pts C := let c := s.hi C; let c' := s.fl C; fun t => match c, c' with
    | some x, _ => (highKit T A).pts x t
    | _, some x => (flatKit T A').pts x t
    | _, _ => return []
  across C := let c := s.fl C; fun u t => (c.map fun x => (flatKit T A').across x u t).getD calmScreen
  values C := let c := s.fl C; fun t L => (c.map fun x => (flatKit T A').values x t L).getD (return [])
  grab C := let c := s.hi C; let c' := s.fl C; fun t => match c, c' with
    | some x, _ => do let g ← (highKit T A).grab x t; return some (.inl g)
    | _, some x => do let g ← (flatKit T A').grab x t; return some (.inr g)
    | _, _ => return none
  leg G l := match G with
    | some (.inl g) => (highKit T A).leg g l
    | _ => (fun _ _ => return 0, fun _ _ => return 0)
  turned C := ((s.hi C).map (highKit T A).turned).getD none
  mat G := match G with
    | some (.inr g) => (flatKit T A').mat g
    | _ => fun _ _ => return 0
  last C := let c := s.fl C; fun t => (c.map fun x => (flatKit T A').last x t).getD (return t)
  kept C := let c := s.fl C; fun t => (c.map fun x => (flatKit T A').kept x t).getD fun _ _ => return 0
  view _ _ _ := ⟨s.fx.I.d, s.fx.I.e, fun _ => return [], fun _ => return []⟩

/-- What the searches may read. -/
def ask (q : Lent) : Desk₀ := ⟨s.fx, T.log.kit s.logs, s.kit, q⟩

def searches (g : ℕ) : Option T.name.St := (s.gens[g]?).bind GenRec.names

/-- What came with the opening at the date `π`. -/
def opened (π : ℕ) : Steps (Option (Took × Low.Versions Low.Ver)) := seekT s.opens π s.opens.size 0 s.opens.size

/-- **The terms with their searches.** -/
def terms : TermKit := { s.kit with σ := T.name.σ, inhσ := T.name.inhσ, τ := T.name.τ, view := fun q π t => T.name.view (s.ask q) s.searches s.opened π t }

/-- A high cell of a small triangle. -/
def small (C : Term) : Bool := match s.hi C with
  | some (.inl _) => true
  | _ => false

def near (C : Term) (t γ : ℕ) (x j : ℤ) : Steps (Option ℤ) := match s.hi C with
  | some (.inl h) => T.small.near s.fx h t γ x j
  | _ => return none

end GroupSt

/-! ### The searches -/

/-- The searches of a generation for the family that is lent now. -/
def startT (q : Lent) (f : Bool × ℕ) (D : ℕ) (g : Gen) (s : GroupSt T A A') : Steps (GroupSt T A A') := do
  let n ← T.name.start (s.ask q) f.1 f.2 g D
  match s.gens[g.name]? with
  | none => return s
  | some r => do
    let G ← writeA s.gens g.name { r with names := some n }
    return { s with gens := G }

/-- A change of the searches of one generation. -/
def changeT (f : T.name.St → Steps T.name.St) (g : Gen) (s : GroupSt T A A') : Steps (GroupSt T A A') := do
  match s.gens[g.name]? with
  | some ⟨b, t, some n⟩ => do
    let n' ← f n
    let G ← writeA s.gens g.name ⟨b, t, some n'⟩
    return { s with gens := G }
  | _ => return s

/-- The generations of a list that do not close now. -/
def staysT (X : List (Gen × List Plan)) : List Gen → Steps (List Gen)
  | [] => do tick; return []
  | g :: L => do
    tick
    let l ← filterL (fun x : Gen × List Plan => decide (x.1.name = g.name)) X
    let r ← staysT X L
    return if l = [] then g :: r else r

/-- **One event** `v` of the group, at the date `D`: logs and terms, closings and births, then the searches; so these see the state after the whole event. -/
def eventT (q : Lent) (D : ℕ) (v : Ev) (s : GroupSt T A A') : Steps (GroupSt T A A') := do
  let r ← T.log.event s.fx D v s.logs
  let s₁ ← eachT (genEventT D v) r.2.1 { s with logs := r.1, clock := s.clock + 1 }
  let u ← closesT D r.2.2 s₁
  let logs ← T.log.put u.1 u.2.logs
  let R ← staysT r.2.2 r.2.1
  let s₃ ← eachT (fun g s' => changeT (T.name.move (s'.ask q) g D v) g s') R { u.2 with logs := logs }
  match s₃.fam with
  | none => return s₃
  | some f => eachT (startT q f D) u.1 s₃

/-! ### A new family -/

/-- The height `y` is a boundary inside the rows of `g`. -/
def cuts (y : ℤ) (g : Gen) : Bool := decide (g.dom.r₁ < y ∧ y ≤ g.dom.r₂)

/-- The change `u` to the generations of a list; `r`: what each has got, and the generations that have got something. -/
def giveT (u : Shift) : List Gen → Table (List Shift) × List Gen → Steps (Table (List Shift) × List Gen)
  | [], r => do tick; return r
  | g :: L, r => do
    tick
    let o ← r.1.get g.name
    match o with
    | none => do
      let B ← r.1.put g.name [u]
      giveT u L (B, g :: r.2)
    | some l => do
      let B ← r.1.put g.name (u :: l)
      giveT u L (B, r.2)

/-- Every change to the generations on which it is not uniform (`touch`). -/
def dealT (s : GroupSt T A A') : List Shift → Steps (Table (List Shift) × List Gen)
  | [] => do
    tick
    let B ← Table.start 0 (s.gens.size : ℤ)
    return (B, [])
  | u :: L => do
    tick
    let r ← dealT s L
    let a ← T.log.sees s.logs u.2.1
    let a' ← filterL (cuts u.2.1) a
    let b ← T.log.sees s.logs (u.2.2.1 + 1)
    let b' ← filterL (fun g => cuts (u.2.2.1 + 1) g && !cuts u.2.1 g) b
    let r' ← giveT u a' r
    giveT u b' r'

/-- **The next family of real names**; the first one goes to all generations. -/
def exposeT (q : Lent) (D : ℕ) (L : List Shift) (s : GroupSt T A A') : Steps (GroupSt T A A') := do
  match s.fam with
  | some _ => do
    let r ← dealT s L
    eachT (fun g s' => do
      let l ← r.1.get g.name
      changeT (T.name.set (s'.ask q) g D (l.getD [])) g s') r.2 { s with fam := some (true, D) }
  | none => do
    let G ← (T.log.kit s.logs).all D
    eachT (startT q (true, D) D) G { s with fam := some (true, D) }

/-- **The next artificial family**: only noted.  "No loop over names", and none over the terms. -/
def openT (D : ℕ) (C : Took) (V : Low.Versions Low.Ver) (s : GroupSt T A A') : Steps (GroupSt T A A') := do
  let O ← pushT s.opens (D, C, V)
  return { s with opens := O, fam := some (false, D) }

def actT (q : Lent) (s : GroupSt T A A') (D : ℕ) : Cmd Took → Steps (GroupSt T A A')
  | .event v => eventT q D v s
  | .expose L => exposeT q D L s
  | .open_ C V => openT D C V s

/-! ### The step -/

/-- **The program of a group** from the programs `A` of the groups in its high layers and `A'` of those in its low crossings. -/
def composeMake (T : Tools) (B : ℕ) (N : Num) (A A' : Maker) : Maker where
  State := GroupSt T A A'
  Cap := Took
  birth := birthT N
  act := actT
  test s := testProg (T.log.kit s.logs) s.terms
  desk q s π t := One.Kit.desk ⟨s.fx.b, s.terms.view q π π, s.terms.view q π t, q.low, q.out π, testProg (T.log.kit s.logs) s.terms π t⟩ B
  capture s := captureT s.fx.sd.n (T.log.kit s.logs) s.terms
  block := blockT
  door s := T.door.door s.fx (T.log.kit s.logs) s.kit s.small s.near

/-- **The step.** -/
def compose (T : Tools) (B : ℕ) : Step where
  make := composeMake T B
  log s := T.log.kit (GroupSt.logs s)
  terms s := GroupSt.terms s
  slot := slotT
  seat := seatT

end RangeLIS.Curve.Ind.Comp
