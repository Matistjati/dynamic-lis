module

public import RangeLIS.BelowHalf.AccountTable
public import RangeLIS.BelowHalf.FrameCover
public import Tests.Lib.BelowFrameToy
public meta import RangeLIS.BelowHalf.AccountTable
public meta import RangeLIS.BelowHalf.FrameCover
public meta import Tests.Lib.BelowFrameToy

/-!
# Tests of the frame (not imported by the library)

* `stopS`, `meterS` on programs of every length around the limit. Control: running first and comparing the steps with the limit afterwards costs more than the limit.
* The frame with small numbers (2 bins, scale 1, leaves of 2 points, 5 phases in an epoch) and the toy terms, against brute force for all pairs after every phase. So there are many
  epochs, terms of all kinds and phases that go to several terms. Controls that must be noticed: a term that ignores phases,
  a limit that is too small for queries, one that is too small for phases, one that is too small for the next epoch.
* The service of `below_half` with the toy, against a policy that looks at the answers.
* The axioms.
-/

@[expose] public section

open RangeLIS RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame Steps WaveLIS
open RangeLIS.BelowHalf.Guard (stopS meterS)
open RangeLIS.BelowHalf.Odds (numBits)

def need (b : Bool) (what : String) : IO Unit := if b then pure () else throw (IO.userError s!"FAILED: {what}")

/-- splitmix -/
def rnd (s : ℕ) : ℕ :=
  let z := (s + 1) * 0x9E3779B97F4A7C15 % 2 ^ 64
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9 % 2 ^ 64
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB % 2 ^ 64
  z ^^^ (z >>> 31)

/-! ### The limits -/

def work (m : ℕ) : Steps ℕ := do wasteS m; return m + 7

/-- Wrong: the check comes after the work. -/
def late (k : ℕ) (m : Steps ℕ) : Steps (Option ℕ) := ⟨if m.cost ≤ k then some m.val else none, m.cost + 1⟩

#eval show IO Unit from do
  let mut stopped := 0; let mut done := 0; let mut caught := 0
  for m in List.range 25 do
    for k in List.range 30 do
      let a := stopS k (work m)
      let b := meterS k (work m)
      let c := m + 1
      if c ≤ k then
        need (a.val == some (m + 7) && a.cost == c + 1 && b.val == some (m + 7, c) && b.cost == 3 * c + 1) "enough"
        done := done + 1
      else
        need (a.val == none && a.cost == k + 1 && b.val == none && b.cost == 3 * k + 1) "stopped"
        stopped := stopped + 1
      if k + 1 < (late k (work m)).cost then caught := caught + 1
  IO.println s!"limits: {done} runs finish, {stopped} are stopped; the late check is over the limit in {caught}"
  need (decide (0 < stopped) && decide (0 < done) && caught == stopped) "limits"

/-! ### The frame with small numbers -/

/-- Legal phases: fill a random empty slot with a free index, or empty a full one. -/
def phases (n slots seed : ℕ) : ℕ → List (Option ℕ) → List Phase
  | 0, _ => []
  | k + 1, f =>
    let i := rnd (seed + k) % slots
    match f.getD i none with
    | some p => ⟨i, p, false⟩ :: phases n slots seed k (f.set i none)
    | none =>
      let free := (List.range n).filter fun p => !(f.contains (some p))
      match free[rnd (seed + 1000 + k) % (free.length + 1)]? with
      | some p => ⟨i, p, true⟩ :: phases n slots seed k (f.set i (some p))
      | none => phases n slots (seed + 77) k f

def small (n slots E : ℕ) : Env := ⟨n, 2, 2 * slots, [], 2, 1, 2, E⟩

/-- A term that does not notice phases. -/
def deaf : TermOps := ⟨ToyTerm, (toyOps 0 0).build, fun _ s _ _ => do tick; return s, (toyOps 0 0).ask⟩

structure Seen where
  wrong : ℕ := 0
  asked : ℕ := 0
  epochs : ℕ := 0
  terms : ℕ := 0
  several : ℕ := 0
  kinds : List ℕ := [0, 0, 0]
  off : ℕ := 0
  dear : ℕ := 0
  ledger : ℕ := 0
  /-- the ledger between two phases, and in the middle of one: `ledger_room` -/
  rest : ℕ := 0
  peak : ℕ := 0
deriving Repr

def kindNo (e : Entry) : ℕ := match e.term.kind with | .leaf => 0 | .low => 1 | .high => 2

/-- Run the frame on `k` phases and look at all pairs after each. -/
def look (O : TermOps) (n slots E U Q seed k : ℕ) (r : Seen) : Seen := Id.run do
  let env := small n slots E
  let f : List (Option ℕ) := (List.range slots).map fun i => if i < n && i % 3 != 0 then some i else none
  let zs := phases n slots seed k f
  let ops := epochOps O
  let s0 := renewS ops env f.toArray
  let mut F : Frame ops.State := ⟨env, U, Q, f.toArray, 0, 0, some s0.val⟩
  let mut m : Ledger := ⟨s0.cost, 0⟩
  let mut g := f
  let mut r := r
  let D := 3 * U + 4
  for z in zs do
    if let some G := F.live then
      let G : Epoch O.State := G
      if 2 ≤ (incidentS z.head.2 G.part).val.length then r := { r with several := r.several + 1 }
    let p := pushF ops F z
    let before := 3 * F.credit
    let peak := m.now + m.last + max p.cost D
    if peak > 2 * (s0.cost + E * D) + 2 * (E * D) then r := { r with ledger := r.ledger + 1 }
    F := p.val
    if p.cost + 3 * F.credit > before + D then r := { r with dear := r.dear + 1 }
    m := m.add p.cost F
    r := { r with rest := max r.rest (m.now + m.last), peak := max r.peak (peak) }
    if m.now + m.last > 2 * (s0.cost + E * D) + 2 * (E * D) then r := { r with ledger := r.ledger + 1 }
    g := Phase.act g z
    match F.live with
    | none => r := { r with off := r.off + 1 }
    | some G => if F.age = 0 then
        let G : Epoch O.State := G
        let es := G.part.entries
        r := { r with epochs := r.epochs + 1, terms := max r.terms es.length, kinds := (List.range 3).map fun i => r.kinds.getD i 0 + (es.filter fun e => kindNo e = i).length }
    for i in List.range (n + 1) do
      for j in List.range (n + 1) do
        if i ≤ j then
          let a := askF ops F (2 * i) (2 * j)
          r := { r with asked := r.asked + 1 }
          if (a.val : ℤ) ≠ strip (gridOf g) 0 (2 * slots) (2 * i) (2 * j) then r := { r with wrong := r.wrong + 1 }
          if a.cost > Q + 2 then r := { r with dear := r.dear + 1 }
  return r

def many (O : TermOps) (U Q : ℕ) : Seen := (List.range 5).foldl (fun r s => look O (6 + s % 5) (10 + s % 7) 5 U Q (5000 * s) 120 r) {}

#eval show IO Unit from do
  let good := many (toyOps 0 0) 4000 200
  IO.println s!"right frame: {repr good}"
  need (good.wrong == 0 && good.off == 0 && good.dear == 0 && good.ledger == 0 && decide (good.rest < good.peak)) "right frame"
  need (decide (30 ≤ good.epochs) && decide (4 ≤ good.terms) && decide (50 ≤ good.several) && good.kinds.all (decide <| 0 < ·)) "right frame: not enough happened"
  let d := many deaf 4000 200
  IO.println s!"deaf terms: {repr d}"
  need (decide (0 < d.wrong)) "deaf terms not noticed"
  -- a query that needs more than its limit: zero, and never more steps than the limit
  let q := many (toyOps 0 5000) 4000 200
  IO.println s!"slow queries: {repr q}"
  need (decide (0 < q.wrong) && q.dear == 0 && q.off == 0) "slow queries"
  -- phases that need more than their credit: the epoch is given up
  let b := many (toyOps 9000 0) 4000 200
  IO.println s!"slow phases: {repr b}"
  need (decide (0 < b.off) && b.dear == 0 && b.ledger == 0) "slow phases"
  -- too little for the next epoch only
  let t := many (toyOps 0 0) 60 200
  IO.println s!"small deposit: {repr t}"
  need (decide (0 < t.off) && t.dear == 0 && t.ledger == 0) "small deposit"

/-! ### The service -/

def policy (n s : ℕ) : Policy := fun seen =>
  let code := seen.foldl (fun c r => match r with | .ack => (3 * c + 1) % 100003 | .len k => (3 * c + 5 + 7 * k) % 100003) s
  if rnd code % 3 = 0 then some (.ask (rnd (code + 7) % (n + 1)) (rnd (code + 1) % n)) else some (.assign (rnd (code + 2) % n) (rnd (code + 3) % 5 : ℕ))

def tape (n s : ℕ) : List Bool := (List.range (numBits 1 1 n)).map fun i => decide (rnd (i + 100000 * s) % 2 = 1)

#eval show IO Unit from do
  let P := toy 1 1
  let mut ok := 0; let mut asks := 0; let mut phs := 0; let mut worst := 0
  for s in List.range 12 do
    let n := 1 + s % 6
    let A : List ℤ := (List.range n).map fun i => ((rnd (s + 50 * i) % 4 : ℕ) : ℤ)
    let len := if s = 5 then 160 else 30
    let L := P.service.play (tape n s) A (policy n s) len
    let r := P.service.reach (policy n s) len (P.service.start (tape n s) A).val []
    if Exact A (policy n s) len L then ok := ok + 1
    asks := asks + (askSteps L).length
    phs := max phs (filePhases (buildS A).val r.2).length
    worst := (askSteps L).foldl max worst
  IO.println s!"service: {ok} of 12 runs exact, {asks} queries, up to {phs} phases (an epoch has 128), slowest query {worst} steps"
  need (ok == 12 && decide (100 ≤ asks) && decide (128 < phs)) "service"

example := below_half (toy 2 3)
example := resources (toy 2 3)

#eval IO.println "BELOW Frame OK"
