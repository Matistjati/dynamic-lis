import Tests.Short.LegCostMutants
import RangeLIS.Short.CellsDefs

/-!
# A cost check of a crossing unit that can fail

Counted runs of the real program `crossOf (cellsWith M V)` whose leg and low calculations have the prices of their contracts (`part`): `1 + m + g |src|` for the birth, `S` for an event and for a `finish`.
**birth** (`bornB`): one division into cells (its price is measured); for each cell its points are cut out; for each layer two calculations, one of them in the turned grid.  **command** (`stepB`): one step for each cell and each calculation, and the price only for those whose rectangle has an event; the driver finds them from the heights of the events.

| mutant | extra work |
|---|---|
| `children` | an event is told to every calculation of every cell |
| `divide` | the cells and all calculations are made anew at each save |

**What `children` means.**  In the paper a crossing has `≲ 1` cells and layers, so asking all of them costs a factor `L^a` and is not polynomially more in the limit.  Here the threshold `V` is held fixed, and the number of children grows with `n`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.CrossCost

open Steps FanCost
open RangeLIS.PaperText.Below (Ev)

/-- A calculation: only prices. -/
def part : SMaker where
  State := Given
  birth G := paid (baseP G) (return G)
  act G _ c := paid (actP G c) (return G)
  side _ := idleSide

abbrev St := CrossState part part

/-- The layers of the cell, `none` for a low one. -/
def layersOf (y : CellSt part part) : Option ℕ := match y.body with
  | .inl _ => none
  | .inr l => some l.length

def hit (y : CellSt part part) (es : List Ev) : Bool := es.any fun v => decide (y.c.box.X₀ < v.c.2 ∧ v.c.2 ≤ y.c.box.C₁)

/-- **The bound of a command**; `es`: its event, or the events of the period. -/
def stepB (s : St) (es : List Ev) (c : Cmd) : ℕ :=
  let P := match c with | .renew => 1 | _ => s.G.N.S
  (s.cells.toList.map fun y => 1 + match layersOf y with
    | none => 1 + if hit y es then P else 0
    | some l => l * (2 + if hit y es then 2 * P else 0) + 1).sum + 1 + (s.cells.size + 1)

def bornB (M V : ℕ) (G : Given) : ℕ :=
  let cs := cellsWith M V G
  cs.cost + (cs.val.map fun c =>
    let m := (G.Z.filter fun q => decide (c.box.X₀ < q.2 ∧ q.2 ≤ c.box.C₁)).length
    (G.Z.length + 1) + match c.layers with
      | none => 1 + m
      | some ls => (ls.map fun ps => 2 * (1 + m + G.N.g * ps.length) + (m + 1) + 3 * (ps.length + 1)).sum + 1 + 2 * ls.length + 1).sum + 1 + (cs.val.length + 1)

def pointsC (n : ℕ) : List PaperText.Below.Pt := (List.range n).filterMap fun i => if i % 7 = 3 then none else
  some (((i + 1 : ℕ) : ℤ), (((if i % 5 = 1 then i + 1 else if i % 5 = 2 then i - 1 else i) % n + 1 : ℕ) : ℤ))
def givenC (n S : ℕ) : Given := ⟨⟨S, 2, 1⟩, ⟨n, n, #[11, 222, 97, 501]⟩, ⟨false, 0, n, 0, n, 0⟩, pointsC n, [], 0, 1, n / 2⟩

abbrev More := (M V : ℕ) → St → Cmd → Steps Unit
def nothing : More := fun _ _ _ _ => return ()

/-- `m` events, a save after each `D`-th one. -/
def bill (w : More) (M V : ℕ) (G : Given) (D m : ℕ) : Bill := Id.run do
  let A := crossOf (cellsWith M V) part part
  let b := A.birth G
  let mut s : St := b.val
  let B₀ := bornB M V G
  let mut q : Bill := { refused := if b.cost ≤ B₀ then 0 else 1, worst := b.cost - B₀, groups := ((s.cells.toList.map fun y => (layersOf y).getD 1).sum) }
  let mut es : List Ev := []
  let mut i := 0
  for v in eventsN G.sd.n m 7 G.Z do
    i := i + 1
    for c in Cmd.event v :: if i % D = 0 then [.finish, .renew] else [] do
      if c.event?.isSome then es := v :: es
      let now := if c.event?.isSome then [v] else es
      let r := A.act s i c
      let s' : St := r.val.1
      let B := stepB s now c
      let x := r.cost + (w M V s' c).cost
      q := { q with cmds := q.cmds + 1, refused := q.refused + (if x ≤ B then 0 else 1), worst := max q.worst (x - B), tight := q.tight + (if x = B then 1 else 0),
                    quiet := q.quiet + (s.cells.toList.filter fun y => ¬ hit y now).length, fresh := q.fresh + (s.cells.toList.filter fun y => (layersOf y).isNone && hit y now).length, share := max q.share (100 * x / B) }
      s := s'
      if c.isRenew then es := []
  return q

def tells (q : Bill) : String := s!"{q.cmds} commands, {q.refused} refused, worst excess {q.worst}, at most {q.share} % of the bound, {q.tight} exactly at it; {q.groups} layers and low cells; {q.quiet} times a cell had no event, {q.fresh} times the low one had"

def acceptC (l : List Bill) : IO Unit := do
  for q in l do IO.println s!"right: {tells q}"
  if l.any fun q => q.refused ≠ 0 then throw (IO.userError "THE RIGHT PROGRAM IS REFUSED")
  if l.any fun q => q.quiet = 0 ∨ q.fresh = 0 ∨ q.groups < 3 then throw (IO.userError "A RUN IS VACUOUS")

/-! ### Mutants -/

def children : More := fun _ _ s c => match c with
  | .event v => do
    let _ ← stepsT (fun y : CellSt part part => match y.body with
      | .inl x => do { let _ ← part.act x.s 0 (.event v); return () }
      | .inr l => do
        let _ ← stepsT (fun z : LayerSt part => do { let _ ← part.act z.fst.s 0 (.event v); let _ ← part.act z.snd.s 0 (.event v); return () }) l
        return ()) (s.cells.toList.filter fun y => ¬ hit y [v])
    return ()
  | _ => return ()
def divide : More := fun M V s c => match c with
  | .renew => do { let _ ← (crossOf (cellsWith M V) part part).birth s.G; return () }
  | _ => return ()

def twoC (name : String) (w : More) : IO Unit := do
  let q := bill w 2 4 (givenC 32 8) 3 9
  let q' := bill w 2 4 (givenC 128 16) 3 9
  IO.println s!"{name}: {tells q}\n  {tells q'}"
  if q.refused = 0 ∨ q'.refused = 0 then throw (IO.userError s!"MUTANT {name} IS ACCEPTED")
  if 2 * q'.worst < 3 * q.worst then throw (IO.userError s!"MUTANT {name}: the excess does not grow")

#eval acceptC [bill nothing 2 4 (givenC 32 8) 3 18, bill nothing 2 4 (givenC 128 16) 4 24, bill nothing 4 8 (givenC 128 16) 4 24]
#eval twoC "children" children
#eval twoC "divide" divide

end RangeLIS.Short.CrossCost
