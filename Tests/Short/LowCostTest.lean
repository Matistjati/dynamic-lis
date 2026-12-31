import Tests.Short.LegCostMutants

/-!
# A cost check of a low calculation that can fail

Counted runs of the real program `lowWith` with the groups of `LegCostTest.lean`, a divider and a kit with the prices of their contracts: `sweep` takes `ψ + (1 + t)(1 + V)` (eq:sweep: `ψ` all terms, `V = S g x`) and leaves `2 V` rectangles.
**event**: the group of the slab, the divider if the height is below `μ`, the new terms.  **finish**: the groups and the divider get `finish` and `renew`; **one sweep for all groups**; the comparison of the `2 V` old and the `2 V` new rectangles by one index, whose price is measured.  **renew**: nothing.
The mutants give right answers and do more work: `each` sweeps once for each group; `always` sweeps at every event; `everyone` tells each event to all groups; `divider` builds the divider anew at each save.
-/

set_option autoImplicit false

namespace RangeLIS.Short.FanCost

open Steps Toy
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve (Rect rectsT)

/-- The threshold. -/
def volume (n g : ℕ) (I : Curve.Ind.Place) : ℕ := g * (n + (I.e - I.d).toNat) / 8

/-- The kit; the state holds the rectangles. -/
def sweepP (C : CalcData) (V : ℕ) (G : ℕ → GView) : ℕ := termsIn C G + (1 + C.t) * (1 + V)
def rectsN (V : ℕ) (I : Curve.Ind.Place) (μ : ℤ) : List Rect := (List.range (2 * V)).map fun i : ℕ => ((⟨I.d + i % (μ - I.d), I.d + i % (μ - I.d), μ + i % (I.e - μ + 1), μ + i % (I.e - μ + 1)⟩ : Curve.Box), if i % 2 = 0 then 1 else -1)
def lkit : LowKit where
  St := List Rect
  τ := Unit
  desk _ := toyDesk noDesk
  sweep n C I μ _ G := paid (sweepP C (volume n C.t I) G) (return rectsN (volume n C.t I) I μ)
  cold _ s _ _ _ _ _ := paid coldP (return s)
  read _ := fun _ _ => return 0
  rects s := s

/-- The divider calculation: only prices. -/
def divd : SMaker where
  State := Given
  birth G := paid (baseP G) (return G)
  act G _ c := paid (actP G c) (return G)
  side _ := idleSide

/-- `overT`: the old rectangles are written and put in front of the new ones, and there is **one** index of all of them; its price is measured. -/
def overB (d μ e : ℤ) (old new : List Rect) : ℕ := (old.length + 1) + (old.length + 1) + (rectsT d (μ - 1) μ e ((old.map fun x => (x.1, -x.2)) ++ new)).cost

/-- Is the event below the divider. -/
def below (G : Given) (v : Ev) : Bool := decide (G.I.d < v.c.2 ∧ v.c.2 ≤ G.mid)

def lowB (s : LowState lkit grp divd) (es : List Ev) (new : ℕ) (X : ℕ → GView) (c : Cmd) : ℕ :=
  let N := s.G.N
  let V := volume s.G.sd.n s.C.t s.G.I
  let old := rectsN V s.G.I s.G.mid
  match c with
  | .event v => seatsB N s.C es c + (1 + if below s.G v then N.S else 0) + coldsB s.C.t new + (s.C.t + 1)
  | .finish => seatsB N s.C es .finish + seatsB N s.C es .renew + (2 + if es.any (below s.G) then N.S + 1 else 0) + (s.C.t + 1) + sweepP s.C V X + overB s.G.I.d s.G.mid s.G.I.e old old
  | .renew => 0

abbrev LowMore := LowState lkit grp divd → Cmd → Steps Unit

def lowBill (w : LowMore) (G : Given) (D m : ℕ) : Bill := Id.run do
  let A := lowWith toySolvers lkit grp divd
  let b := A.birth G
  let mut s : LowState lkit grp divd := b.val
  let t := s.C.t
  let B₀ := (birthB false G).1 + (t + 1) + (2 * G.Z.length + 3 + baseP G) + sweepP s.C (volume G.sd.n t G.I) (viewAt s.seats)
  let mut q : Bill := { refused := if b.cost ≤ B₀ then 0 else 1, worst := b.cost - B₀, groups := t }
  let mut es : List Ev := []
  let mut i := 0
  for v in eventsN G.sd.n m 7 G.Z do
    i := i + 1
    for c in Cmd.event v :: if i % D = 0 then [.finish, .renew] else [] do
      if c.event?.isSome then es := v :: es
      let r : Steps (LowState lkit grp divd) := A.act s i c
      let s' := r.val
      let new := if c.event?.isSome then fresh s.seats.toList s'.seats.toList else 0
      let B := lowB s es new (viewAt s'.seats) c
      let x := r.cost + (w s' c).cost
      q := { q with cmds := q.cmds + 1, refused := q.refused + (if x ≤ B then 0 else 1), worst := max q.worst (x - B), tight := q.tight + (if x = B then 1 else 0), fresh := q.fresh + new,
                    quiet := q.quiet + (if c.isFinish then t - (groupsOf s.C es c).length else 0), share := max q.share (100 * x / max B 1) }
      s := s'
      if c.isRenew then es := []
  return q

/-! ### Mutants -/

def lowNothing : LowMore := fun _ _ => return ()
def each : LowMore := fun s c => match c with
  | .finish => do
    let _ ← stepsT (fun _ => do { let _ ← lkit.sweep s.G.sd.n s.C s.G.I s.G.mid (fun _ => return 0) (viewAt s.seats); return () }) (List.range (s.C.t - 1))
    return ()
  | _ => return ()
def always : LowMore := fun s c => match c with
  | .event _ => do { let _ ← lkit.sweep s.G.sd.n s.C s.G.I s.G.mid (fun _ => return 0) (viewAt s.seats); return () }
  | _ => return ()
def lowEveryone : LowMore := fun s c => match c with
  | .event v => do
    let _ ← stepsT (fun f => match s.seats[f]? with
      | some x => do { let _ ← grp.act x.s 0 (.event v); return () }
      | none => return ()) ((List.range s.C.t).filter fun f => ¬ (concerned s.C v).contains f)
    return ()
  | _ => return ()
def divider : LowMore := fun s c => match c with
  | .renew => do { let g ← dividerGivenT s.G; let _ ← chairT divd g; return () }
  | _ => return ()

def lowTwo (name : String) (w : LowMore) : IO Unit := refuse name (lowBill w (givenN 32 8 4 4 16) 3 12) (lowBill w (givenN 128 16 8 8 64) 3 12)

#eval accept [lowBill lowNothing (givenN 32 8 4 4 16) 3 24, lowBill lowNothing (givenN 128 16 8 8 40) 4 24]
#eval lowTwo "each" each
#eval lowTwo "always" always
#eval lowTwo "everyone" lowEveryone
#eval lowTwo "divider" divider

end RangeLIS.Short.FanCost
