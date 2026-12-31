module

public import RangeLIS.BelowHalf.RouteHighDefs
public import Tests.Lib.BelowRouteToy
public meta import RangeLIS.BelowHalf.RouteHighDefs
public meta import Tests.Lib.BelowRouteToy

/-!
# The marks on two levels alone: a second driver, written independently (run by `Tests/BelowBlind.lean`)

Added afterwards by the author of the checks: the planted errors (`push`, `build`, `ask`, with the number `bug`), the counters by run and the arguments.

Pieces by table (`BelowRouteToy.lean`), so there is no sampling. Truth by patience on the points. Marks are **any** falling chain of vertices, also without a point, not only a layer.
After every phase: all last vectors of the main rows in both directions, and random answers against the best way through a mark.

The other two of that list are not here: a mark at the end of a main piece takes a change of the inner row, or is a source of it. **Not visible here**, because a piece by table does not age. Inner rows
that are never installed anew: the test of the ages in `Tests/BelowHigh.lean`.
-/

@[expose] public section

set_option autoImplicit false
namespace RangeLIS.BelowHalf.DuoRev
open Steps WaveLIS Route
open Route.Toy (Tab Ver Name kit)

def nx (s : UInt64) : UInt64 := let s := s ^^^ (s <<< 13); let s := s ^^^ (s >>> 7); s ^^^ (s <<< 17)
abbrev RM := StateM UInt64
def roll (k : Nat) : RM Nat := do let s := nx (← getThe UInt64); set s; return (s >>> 20).toNat % max k 1

/-- longest rising chain of the points with column in `(a, b]` and height in `(i, j]`; `Z` by column -/
def lisIn (Z : Array Point) (a b i j : ℤ) : ℤ := Id.run do
  let mut t : Array ℤ := #[]
  for z in Z do
    if a < z.1 && z.1 ≤ b && i < z.2 && z.2 ≤ j then
      let mut p := 0
      while p < t.size && t.getD p 0 < z.2 do p := p + 1
      t := if p < t.size then t.set! p z.2 else t.push z.2
  return t.size

structure R where
  edits : Nat := 0
  wrong : Nat := 0
  vec : Nat := 0
  asks : Nat := 0
  inside : Nat := 0
  carried : Nat := 0
  births : Nat := 0
  first : String := ""

def names : List String := ["none", "changes of the inner row are lost", "they reach the main row in the other order", "all marks inside take the first of them", "the inner row asks the oracle with wrong numbers",
  "a point at the last column of a main piece is not in its inner row", "a ticket skips the names at the edge of its piece", "a mark at the height of the terminal is not used"]

/-- `off`: added to the number of a source. -/
def orc (off : Nat := 0) : Start (List Point × List Point) Tab where
  build ps Z := return (ps, Z)
  root hi o i p x := let Z := o.2.toArray; return Tab.of p.2 hi (if o.1[i + off]? = some p then fun j => lisIn Z p.1 x p.2 j else fun j => 7 + j)

abbrev D := Duo Tab Ver Name

def build (bug Rr : Nat) (d X lo hi : ℤ) (Z : List Point) (Ls : List (List Point)) : High Tab Ver Name :=
  let Q := (High.build kit orc Rr d X X lo hi Z Ls).val
  if bug = 4 then
    let Q' := (High.build kit (orc 1) Rr d X X lo hi Z Ls).val
    { Q with layers := Q.layers.zipWith (fun L L' => ⟨⟨L.fwd.main, L'.fwd.inner⟩, ⟨L.rot.main, L'.rot.inner⟩⟩) Q'.layers }
  else Q

def pushD (bug T : Nat) (z : Point) (up : Bool) (Q : D) : D :=
  let r := (pushInner kit T z up (if bug = 5 then Q.main.slabs.map fun s => { s with b := s.b - 1 } else Q.main.slabs) Q.inner).val
  let es := if bug = 1 then [] else if bug = 2 then r.2.reverse else if bug = 3 then r.2.map fun _ => r.2.headD .none else r.2
  let F := (Q.main.push kit T z up es).val.1
  let a := ((Q.main.slabs.find? fun s => z.1 ≤ s.b).map (·.a)).getD 0
  ⟨if bug = 6 then { F with lines := Q.main.lines.zipWith (fun L L' => if L.src.1 = a then L else L') F.lines } else F, r.1⟩

def push (bug T : Nat) (Q : High Tab Ver Name) (z : Point) (up : Bool) : High Tab Ver Name :=
  if bug = 0 then (High.push kit T Q z up).val
  else { Q with layers := Q.layers.map fun L => ⟨pushD bug T z up L.fwd, pushD bug T (turnP Q.X Q.Y z) up L.rot⟩ }

/-- 7: the lines whose mark has the height `j` are taken away before the question. -/
def ask (bug : Nat) (Q : High Tab Ver Name) (i j : ℤ) : ℤ :=
  let keep (h : ℤ) (E : D) : D := { E with main := { E.main with lines := E.main.lines.filter fun l => l.src.2 ≠ h } }
  (High.ask kit (if bug = 7 then { Q with layers := Q.layers.map fun L => ⟨keep j L.fwd, keep (Q.Y - j) L.rot⟩ } else Q) i j).val

def run (bug seed : Nat) (k T Rr d m : Nat) (dens : Nat) (r : R) : R := StateT.run' (s := nx (nx (UInt64.ofNat (seed * 2862933555777941757 + 3037000493)))) (m := Id) do
  let X : ℤ := 2 * k
  let mut r := r
  let lo : ℤ := 2 * (← roll 3)
  let hi : ℤ := X - 2 * (← roll 3)
  -- points: distinct columns and heights
  let mut Z : Array Point := #[]
  for c in [0:k] do
    let y : ℤ := 2 * (← roll k) + 2
    if (← roll 4) != 0 && !Z.any (·.2 = y) && lo < y && y ≤ hi then Z := Z.push (2 * c + 2, y)
  let base := Z
  -- two chains of marks: columns fall, heights rise. Marks at points and elsewhere.
  let mut Ls : List (List Point) := []
  for _ in [0:2] do
    let mut ps : List Point := []
    let mut y : ℤ := lo
    for t in [0:k + 1] do
      let x : ℤ := X - 2 * t
      if (← roll 100) < dens && y ≤ hi then
        -- a point at this column that is high enough is taken with chance 1/2
        let q := Z.find? fun z => z.1 = x && y ≤ z.2
        let h := match q with | some z => if (z.2 : ℤ) < y + 9 then z.2 else y | none => y
        ps := ps ++ [(x, h)]
        y := h + 2 * (← roll 3) + 2
    Ls := Ls ++ [ps]
  let mut Q := build bug Rr d X lo hi Z.toList Ls
  let mut bad := false
  for step in [0:m + 1] do
    -- compare the last vectors of the main rows, both directions
    let Zr : Array Point := (Z.map fun z => turnP X X z).reverse
    for (L, ps) in Q.layers.zip Ls do
      if L.fwd.main.lines.length != ps.length || L.rot.main.lines.length != ps.length then bad := true
      for (F, p) in L.fwd.main.lines.zip ps do
        for j in [0:((hi - p.2).toNat / 2 + 1)] do
          let j : ℤ := p.2 + 2 * j
          r := { r with vec := r.vec + 1 }
          if F.run.out.get j != lisIn Z p.1 X p.2 j then bad := true
      for (B, p) in L.rot.main.lines.zip ps.reverse do
        let v := turnV X X p
        for j in [0:(((X - lo) - v.2).toNat / 2 + 1)] do
          let j : ℤ := v.2 + 2 * j
          r := { r with vec := r.vec + 1 }
          if B.run.out.get j != lisIn Zr v.1 X v.2 j then bad := true
    -- answers
    for _ in [0:12] do
      let i : ℤ := lo + 2 * (← roll ((hi - lo).toNat / 2 + 1))
      let j : ℤ := i + 2 * (← roll ((hi - i).toNat / 2 + 1))
      let mut best : ℤ := 0
      for ps in Ls do for p in ps do
        if i ≤ p.2 && p.2 ≤ j then best := max best (lisIn Z 0 p.1 i p.2 + lisIn Z p.1 X p.2 j)
      r := { r with asks := r.asks + 1 }
      if ask bug Q i j != best then bad := true
    if bad then
      return { r with wrong := r.wrong + 1, first := if r.first = "" then s!"seed {seed} k {k} T {T} R {Rr} d {d} step {step}: base {base.toList} now {Z.toList} marks {Ls}" else r.first }
    if step = m then break
    -- a phase
    let x : ℤ := 2 * (← roll k) + 2
    let y : ℤ := 2 * (← roll k) + 2
    let mv : Option (Point × Bool) := match Z.find? (·.1 = x) with
      | some z => some (z, false)
      | none => if Z.any (·.2 = y) || y ≤ lo || hi < y then none else some ((x, y), true)
    match mv with
    | none => pure ()
    | some (z, up) =>
      Z := if up then (Z.filter (·.1 < z.1)).push z ++ Z.filter (z.1 < ·.1) else Z.filter (· != z)
      for L in Q.layers do
        for (D, z) in [(L.fwd, z), (L.rot, turnP X X z)] do
          let ws := (pushInner kit T z up D.main.slabs D.inner).val.2
          let here := D.main.slabs.find? fun s => s.a < z.1 ∧ z.1 ≤ s.b
          let more := match here with | some s => decide (s.b < X) | none => false
          r := { r with inside := r.inside + ws.length, carried := r.carried + (if more then (ws.filter fun e => decide (e.lo ≤ e.hi)).length else 0) }
      Q := push bug T Q z up
      for L in Q.layers do
        for D in [L.fwd, L.rot] do
          for s in D.main.slabs do if s.age = 0 && s.ver.base.length + 0 ≥ 0 && (D.main.lines.any fun l => l.src.1 ≤ s.a) then r := { r with births := r.births + 1 }
      r := { r with edits := r.edits + 1 }
  return r

def runs (bug a b : Nat) : IO (Nat × R) := do
  let mut r : R := {}
  let mut n := 0
  for s in [a:b] do
    for (k, T, Rr, d, m, dens) in [(7, 3, 2, 6, 14, 60), (9, 2, 2, 100, 14, 70), (8, 4, 9, 8, 14, 50), (10, 3, 2, 14, 12, 90), (6, 1, 9, 100, 12, 90), (11, 5, 3, 10, 16, 40), (9, 3, 1, 8, 12, 80)] do
      r := run bug s k T Rr d m dens r; n := n + 1
  return (n, r)

/-- The right program, then the planted errors `bugs`. Returned: is the right program right, did all that has to occur, was every planted error noticed. -/
def check (a b : Nat) (bugs : List Nat) : IO (Bool × Bool × Bool) := do
  let t₀ ← IO.monoMsNow
  let (n, r) ← runs 0 a b
  IO.println s!"duo, seeds {a} to {b - 1}, {(← IO.monoMsNow) - t₀} ms: {n} runs, second driver; {r.edits} assignments, {r.asks} ranges compared; runs with a wrong answer: {r.wrong}"
  for (x, k) in [("entries of vectors compared", r.vec), ("marks inside of the main piece of a phase", r.inside), ("changes carried from inside into later main pieces", r.carried), ("new main pieces with names", r.births)] do
    IO.println s!"    {x}: {k}"
  if r.wrong > 0 then IO.println s!"WRONG ANSWER, first: {r.first.take 700}"
  let mut seen := true
  for bug in bugs do
    let (n, r) ← runs bug a b
    IO.println s!"    variant {bug} ({names.getD bug ""}): noticed in {r.wrong} of {n} runs"
    seen := seen && 0 < r.wrong
  return (r.wrong = 0, 0 < r.inside && 0 < r.carried && 0 < r.births, seen)

/-- `FROM TO`, then planted errors. The exit code is 0 if and only if the right program gave no wrong answer. -/
def program (args : List String) : IO UInt32 := do
  let a :: b :: bugs := args.map String.toNat! | return 2
  let (right, _, _) ← check a b bugs
  return if right then 0 else 1

end RangeLIS.BelowHalf.DuoRev
