import Tests.Short.LegRunToys

/-!
# A cost check of a leg calculation that can fail

Counted runs of the real program `legWith` with groups and a kit that have the prices of their contracts (`grp`, `kit`): a group takes `1 + m + g |src|` for its birth, `S` for an event, `S` for a `finish`; the kit `1 + m + |src|` for the birth, `coldP` for each new term, and for `advance` `p (t + k)` and the marked terms, `p` the number of names (lem:advance).
Each command is compared with a bound of its own (`bound`), made from the lines of the program (`legBirth`, `LegState.act`).  The driver finds by itself, from the cuts and the slots of the events, which group an event concerns and which groups have an event in the period; new terms are the names that were not there before.
The shared part of the check of the low calculation is here, too.  Mutants: `LegCostMutants.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.FanCost

open Steps Toy
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place)

def pay (n : ℕ) : Steps Unit := match n with
  | 0 => return ()
  | n + 1 => ⟨(), n + 1⟩
def paid {α : Type} (n : ℕ) (x : Steps α) : Steps α := do
  let _ ← pay n
  x

/-! ### Parts with prices -/

def baseP (G : Given) : ℕ := 1 + G.Z.length + G.N.g * G.src.length
def actP (G : Given) : Cmd → ℕ
  | .renew => 1
  | _ => G.N.S
def coldP : ℕ := 4

/-- The groups: those of `LegRunToys`. -/
def grp : GMaker where
  State := GSt
  birth G := paid (baseP G) (toyGroup.birth G)
  act s D c := paid (actP s.G c) (toyGroup.act s D c)
  view s :=
    let V := gView s
    let list := fun l : Steps (List ℕ) => (do
      let l ← l
      let _ ← pay (l.length + 1)
      return l)
    { V with all := list V.all, term := fun j => paid 1 (V.term j), marked := list V.marked }

def noDesk : KSt := ⟨⟨0, #[], #[], 0⟩, 0, 0, [], [], []⟩
/-- The number of names of all terms of the groups `1 … t`. -/
def termsIn (C : CalcData) (G : ℕ → GView) : ℕ := ((List.range C.t).map fun f => (G (f + 1)).all.val.length).sum
def advanceP (C : CalcData) (G : ℕ → GView) (k : ℕ) : ℕ := 1 + (C.i₁ + 1 - C.fst C.t).toNat * (C.t + k) + ((List.range C.t).map fun f => (G (f + 1)).marked.val.length).sum

/-- The kit: only prices, no answers. -/
def kit : LegKit where
  St := KSt
  τ := Unit
  desk := toyDesk
  birth _ _ _ _ Z src _ := paid (1 + Z.length + src.length) (return noDesk)
  cold _ s _ _ _ _ _ := paid coldP (return s)
  advance _ s C _ X k := paid (advanceP C X.group k) (return s)
  last _ := idleSide

/-! ### The common part of the bounds -/

/-- The groups that an event concerns: `cut (f-1) < slot ≤ cut f`. -/
def concerned (C : CalcData) (v : Ev) : List ℕ := (List.range C.t).filter fun f => decide (C.cut f < v.c.1 ∧ v.c.1 ≤ C.cut (f + 1))
/-- The groups of a command; `es`: the events of the period. -/
def groupsOf (C : CalcData) (es : List Ev) : Cmd → List ℕ
  | .event v => concerned C v
  | _ => (List.range C.t).filter fun f => es.any fun v => (concerned C v).contains f

/-- One command for the groups: one step for each of the `t` groups, the price for those that it concerns. -/
def seatsB (N : Nums) (C : CalcData) (es : List Ev) (c : Cmd) : ℕ :=
  C.t + 1 + (groupsOf C es c).length * (match c with | .renew => 1 | _ => N.S)

/-- `coldsT` for `new` terms in `t` groups: each is looked at and prepared. -/
def coldsB (t new : ℕ) : ℕ := t + 1 + new * (1 + 1 + coldP)

/-- The names of the groups that were not there before. -/
def fresh {A : GMaker} (xs ys : List (Seat A)) : ℕ := ((xs.zip ys).map fun p =>
  let l := (A.view p.1.s).all.val
  ((A.view p.2.s).all.val.filter fun j => ¬ l.contains j).length).sum

/-- The birth of the calculation: `cutT` is called once; for each group its sources are cut out of the list, it is born, its names are read. -/
def birthB (leg : Bool) (G : Given) : ℕ × ℕ :=
  let i₁ : ℤ := if leg then G.i₀ + G.src.length - 1 else G.mid
  let r := cutT G.N.g G.I G.Z leg G.src (if leg then G.i₀ else G.I.d) i₁
  let t := r.val.1.t
  let js := (seatsT grp G r.val.1 leg 0 r.val.2).val.map fun x => ((grp.view x.s).all.val.length)
  (r.cost + (G.Z.length + t * (2 * (G.src.length + 1) + 1) + G.N.g * G.src.length) + js.sum + t + (t + 1) + (t + 1), js.sum)

/-! ### The leg calculation -/

/-- **The bound of a command**: one step for the start; the groups; the cold start of the terms that are new; one array; at a `finish` one `advance`. -/
def bound (s : LegState kit grp) (es : List Ev) (new : ℕ) (X : ℕ → GView) (c : Cmd) : ℕ :=
  1 + seatsB s.G.N s.C es c + coldsB s.C.t new + (s.C.t + 1) + if c.isFinish then advanceP s.C X es.length else 0

structure Bill where
  cmds : ℕ := 0
  refused : ℕ := 0
  worst : ℕ := 0
  tight : ℕ := 0
  groups : ℕ := 0
  fresh : ℕ := 0
  quiet : ℕ := 0
  share : ℕ := 0

def Bill.show (q : Bill) : String := s!"{q.cmds} commands, {q.refused} refused, worst excess {q.worst}, at most {q.share} % of the bound, {q.tight} exactly at it; {q.groups} groups, {q.fresh} new terms, {q.quiet} groups without an event at a save"

/-- The points, the sources and the events of a life: a grid of `n` slots and heights. -/
def pointsN (n : ℕ) : List PaperText.Below.Pt := (List.range n).filterMap fun i => if i % 5 = 3 then none else some (((i + 1 : ℕ) : ℤ), ((i * 5 % n + 1 : ℕ) : ℤ))
def givenN (n S g p : ℕ) (mid : ℤ) : Given :=
  ⟨⟨S, g, 1⟩, ⟨n, n, #[]⟩, ⟨false, 0, n, 0, n, 0⟩, pointsN n, (List.range p).map fun i : ℕ => ((n - i * (n / p) : ℕ), ((i * (n / p) : ℕ) : ℤ)), 1, 1, mid⟩
def next (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648
def draw (s m : ℕ) : ℕ := s / 65536 % m
/-- `m` toggles. -/
def eventsN (n : ℕ) : ℕ → ℕ → List PaperText.Below.Pt → List Ev
  | 0, _, _ => []
  | m + 1, s, now =>
    let s₁ := next s; let s₂ := next s₁
    let slot : ℤ := 1 + (draw s₁ n : ℕ)
    let h : ℤ := 1 + (draw s₂ n : ℕ)
    let v : Ev := match now.find? fun c => c.1 = slot with
      | some c => ⟨c, false⟩
      | none => match now.find? fun c => c.2 = h with
        | some c => ⟨c, false⟩
        | none => ⟨(slot, h), true⟩
    v :: eventsN n m s₂ (put now v)

/-- More work after a birth or a command. -/
abbrev More := LegState kit grp → Cmd → Steps Unit

/-- `m` events, a save after each `D`-th one. -/
def bill (w : More) (G : Given) (D m : ℕ) : Bill := Id.run do
  let A := legWith toySolvers kit grp
  let b := A.birth G
  let mut st : Option (LegState kit grp) := b.val
  let (c₀, js) := birthB true G
  let B₀ := 2 + (G.src.length + 1) + c₀ + (1 + G.Z.length + G.src.length) + coldsB (st.map fun s => s.C.t).get! js + ((st.map fun s => s.C.t).get! + 1)
  let mut q : Bill := { refused := if b.cost ≤ B₀ then 0 else 1, worst := b.cost - B₀, groups := (st.map fun s => s.C.t).get! }
  let mut es : List Ev := []
  let mut i := 0
  for v in eventsN G.sd.n m 7 G.Z do
    i := i + 1
    for c in Cmd.event v :: if i % D = 0 then [.finish, .renew] else [] do
      if c.event?.isSome then es := v :: es
      match st with
      | none => q := { q with refused := q.refused + 1 }
      | some s =>
        let r := A.act (some s) i c
        let s' : LegState kit grp := r.val.getD s
        let new := fresh s.seats.toList s'.seats.toList
        let B := bound s es new s'.parts.group c
        let x := r.cost + (w s' c).cost
        q := { q with cmds := q.cmds + 1, refused := q.refused + (if x ≤ B then 0 else 1), worst := max q.worst (x - B), tight := q.tight + (if x = B then 1 else 0), fresh := q.fresh + new,
                      quiet := q.quiet + (if c.isFinish then s.C.t - (groupsOf s.C es c).length else 0), share := max q.share (100 * x / B) }
        st := some s'
      if c.isRenew then es := []
  return q

def nothing : More := fun _ _ => return ()

def accept (l : List Bill) : IO Unit := do
  for q in l do IO.println s!"right: {q.show}"
  if l.any fun q => q.refused ≠ 0 then throw (IO.userError "THE RIGHT PROGRAM IS REFUSED")
  if l.any fun q => q.fresh = 0 ∨ q.quiet = 0 ∨ q.groups < 3 then throw (IO.userError "A RUN IS VACUOUS")

#eval accept [bill nothing (givenN 32 8 4 4 0) 3 24, bill nothing (givenN 128 16 8 8 0) 4 40, bill nothing (givenN 512 32 16 16 0) 5 60]

end RangeLIS.Short.FanCost
