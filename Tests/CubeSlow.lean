module

public import RangeLIS.CubeOuter.SlowDefs
public meta import RangeLIS.CubeOuter.SlowDefs

/-!
# The chain of blocks without expensive assignments, against brute force

Run: `lake build Tests.CubeSlow`, one minute.

The blocks of the test compute everything by brute force, check what the contracts of parts 5 and 6 demand of the caller (the profiles, the
change, the age, the finder, the points), and charge as much as the budget allows (`dear`) or a varying part of it. After **every event** each
block is compared with the array: the copy that answers, the tree of cells, the clock, and the job: after the rounds that the invariant allows
(`M + 1 - seen * (M / q + 1)`) it must have a copy that is right for the array now, of age `2 * seen`, and an empty log. The answers are compared
after every assignment, and the steps with the bound that is proved. In long phases all assignments go to one block, so that the later ones only
get external events.

Printed: events, external events while the job is busy, take-overs, longest log, pieces of work that were an event | wrong answers, wrong states
of the copy that answers, demands violated, wrong jobs, assignments over the bound | take-overs for which the job was late. With a budget that
is too small all of this must still be right; only the jobs may take longer. `kind = 0` runs the program itself; `kind > 0` a copy of it
with a planted error; the copy without an error (`kind = 9`) must agree with the program, in values and steps.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Slow.Test

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open O7 (bd readS findS moveS Blocks blockOf Jump.real)
open RangeLIS.SqrtAlg (rankS)
open RangeLIS.Corridor (Later)

def next (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648
def rnd (s k : ℕ) : ℕ := (s / 65536) % k
def flis (l : List ℤ) : ℕ := (l.foldl (fun (t : List ℤ) y => (t.takeWhile (· < y)) ++ y :: (t.dropWhile (· < y)).drop 1) []).length

/-! ### Blocks by brute force -/

structure Stub where
  X : List Point
  D : Array ℤ
  age : ℕ
  bad : ℕ

def range (B : ℕ) : List ℤ := (List.range (2 * B + 3)).map fun (i : ℕ) => (i : ℤ) - B - 1
def ix (B : ℕ) (i : ℤ) : ℕ := (i + B + 1).toNat
def table (B : ℕ) (d : ℤ → Run ℤ) : Array ℤ := ((range B).map fun i => (d i).val).toArray
def tail (X : List Point) (i j : ℤ) : ℤ := flis ((X.filter fun z => i < z.2 && z.2 ≤ j).map Prod.snd)
/-- The profile that leaves. -/
def out (B : ℕ) (D : Array ℤ) (X : List Point) : Array ℤ := ((range B).map fun j =>
  ((range B).filter (· ≤ j)).foldl (fun (m : ℤ) i => max m (D.getD (ix B i) 0 + tail X i j)) 0).toArray

/-- The interval on which `hi = lo + 1`; an empty one if they are equal; the number of errors. -/
def gap (B : ℕ) (lo hi : Array ℤ) (find : Finder) : Option Jump × ℕ :=
  let ch := (range B).filter fun j => lo.getD (ix B j) 0 ≠ hi.getD (ix B j) 0
  let ones := ch.all fun j => lo.getD (ix B j) 0 + 1 = hi.getD (ix B j) 0
  match ch.head?, ch.getLast? with
  | some a, some b =>
    let f := (find fun j => ⟨decide (a ≤ j), 0⟩).val
    (some ⟨a, if b = B + 1 then none else some (b + 1)⟩, (if ones && (b - a + 1 : ℤ) = ch.length then 0 else 1) + if f = some a then 0 else 1)
  | _, _ => (some ⟨0, some 0⟩, if (find fun _ => ⟨false, 0⟩).val.isNone then 0 else 1)

/-- `E` is the budget. With `dear` every operation takes all that the budget leaves for it; a build also has to read the tree of cells. -/
def stub (T M B E : ℕ) (dear : Bool) (l r : ℤ) : BlockOps Stub M 0 :=
  let pay := fun (m h : ℕ) => if dear then m else rnd (next (next (h * 7919 + m))) (m + 1)
  { build := fun _ d ps => ⟨⟨ps, table B d, 0, if ps.all (fun z => l < z.1 && z.1 ≤ r) then 0 else 1⟩,
      pay (E * (M + 1) + 1 - 2 ^ (Nat.log2 M + 2)) ps.length⟩
    probe := fun _ _ _ => ⟨(⟨0, 0, 0⟩, none), 0⟩
    external := fun s find dhi dnew I =>
      let D' := table B dnew
      let up := decide (table B dhi = D')
      let lo := if up then s.D else D'
      let hi := if up then D' else s.D
      let ok := (range B).all fun i => hi.getD (ix B i) 0 = lo.getD (ix B i) 0 + bump (some I) i
      let g := gap B (out B lo s.X) (out B hi s.X) find
      let wrong := g.2 + (if ok && table B dhi = hi then 0 else 1) + (if Jump.real I then 0 else 1)
      ⟨({ s with D := D', bad := s.bad + wrong }, g.1), pay (E - 1) (s.age + I.first.toNat)⟩
    event := fun s find d z add =>
      let X' := if add then (s.X.filter (·.1 < z.1)) ++ z :: s.X.filter (z.1 < ·.1) else s.X.filter (· ≠ z)
      let g := if add then gap B (out B s.D s.X) (out B s.D X') find else gap B (out B s.D X') (out B s.D s.X) find
      let ok := table B d = s.D && l < z.1 && z.1 ≤ r && s.age + 2 ≤ T && (if add then s.X.all (·.1 ≠ z.1) else s.X.contains z)
      ⟨({ s with X := X', age := s.age + 2, bad := s.bad + g.2 + (if ok then 0 else 1) }, g.1), pay (E * (T + M / T) - 1) (s.age + z.1.toNat)⟩ }

/-! ### A copy of the program with planted errors

1: an external event pays one round only. 2: an event in the block pays only for its own entry in the log. 3: the copy takes over one event early
and does not look at the log. 4: an external event is logged with the present tails only. 5: the log is not turned around. 6: a new job is given the
cells from before the event. 7: everything is paid at the take-over. 8: the copy takes over one event late. 9: no error. 10: if the job is late, the old
copy goes on. -/

variable {β : Type} {M R : ℕ}

def roundM (kind : ℕ) (O : Blocks β M R) (N B k E : ℕ) (j : Job β) : Run (Job β) := do
  tick
  let j' : Job β := match j.now.take? with
    | none => j
    | some g => match g.rest, j.back with
      | e :: rest, back => ⟨.defer (itemS O N B k g.st e rest), back⟩
      | [], [] => j
      | [], e :: back => ⟨.defer (if kind = 5 then do let _ ← turnS (e :: back) []; return ⟨g.st, e :: back⟩ else flipS g.st (e :: back)), []⟩
  let now ← Later.work E j'.now
  return ⟨now, j'.back⟩

def roundsM (kind : ℕ) (O : Blocks β M R) (N B k E : ℕ) : ℕ → Job β → Run (Job β)
  | 0, j => do tick; return j
  | m + 1, j => do tick; let j' ← roundM kind O N B k E j; roundsM kind O N B k E m j'

def outerM (kind : ℕ) (O : Blocks β M R) (N B k E : ℕ) (t t' : Ordnode ℤ) (I : Jump) (add : Bool) (s : Slot β) : Run (Slot β × Option Jump) := do
  tick
  let r ← applyS O N B k (.outer t t' I add) s.st
  let j ← roundsM kind O N B k E (if kind = 1 then 1 else 2) ⟨s.job.now, .outer (if kind = 4 then t' else t) t' I add :: s.job.back⟩
  return (⟨r.1, s.row, s.seen, j⟩, r.2)

def innerM (kind : ℕ) (O : Blocks β M R) (T : ℕ) (ω : Tape (Shared.Scale M) R) (N B k E : ℕ) (t : Ordnode ℤ) (x : ℕ) (v : ℤ) (add : Bool)
    (s : Slot β) : Run (Slot β × Option Jump) := do
  tick
  let r ← applyS O N B k (.inner t x v add) s.st
  let row ← putS (if add then some v else none) s.row (x - k * M)
  let last := T / 4 ≤ s.seen + (if kind = 3 then 2 else if kind = 8 then 0 else 1)
  let pay := if kind = 2 then T + M / T + 1 else if kind = 7 then (if last then T / 4 * share T M else 0) else share T M
  let j ← roundsM kind O N B k E pay ⟨s.job.now, .inner t x v add :: s.job.back⟩
  if last then match j.ready with
    | some st => return (⟨st, row, 0, orderS O ω N B k (if kind = 6 then s.row else row) t⟩, r.2)
    | none =>
      if kind = 10 then return (⟨r.1, row, s.seen + 1, j⟩, r.2)
      else
        let now : Option (Stage β) := if kind = 3 then j.now.take? else none
        let g ← match now with
          | some g => pure g
          | none => makeS O ω N B k row t
        return (⟨g.st, row, 0, orderS O ω N B k row t⟩, r.2)
  else return (⟨r.1, row, s.seen + 1, j⟩, r.2)

def passM (kind : ℕ) (O : Blocks β M R) (N B E : ℕ) (add : Bool) : ℕ → ℕ → Option Jump → Array (Ordnode ℤ) → Array (Option (Slot β)) →
    Run (Array (Ordnode ℤ) × Array (Option (Slot β)))
  | 0, _, _, ts, ss => do tick; return (ts, ss)
  | fuel + 1, k, o, ts, ss => do
    tick
    match o with
    | none => return (ts, ss)
    | some I =>
      if Jump.real I then
        let t := ts.getD k .nil
        let t' ← moveS add I t
        let ts' ← writeA ts k t'
        match ss.getD k none with
        | none => return (ts', ss)
        | some s =>
          let e ← outerM kind O N B k E t t' I add s
          let ss' ← writeA ss k (some e.1)
          passM kind O N B E add fuel (k + 1) e.2 ts' ss'
      else return (ts, ss)

def eventM (kind : ℕ) (O : Blocks β M R) (T : ℕ) (ω : Tape (Shared.Scale M) R) (g : Chain β) (add : Bool) (x : ℕ) (v : ℤ) : Run (Chain β) := do
  tick
  let N := g.cells.size
  let k := x / M
  let cells ← writeA g.cells x (if add then some v else none)
  match g.slots.getD k none with
  | none => return { g with cells := cells }
  | some s =>
    let e ← innerM kind O T ω N g.B k g.E (g.tails.getD k .nil) x v add s
    let slots ← writeA g.slots k (some e.1)
    let p ← passM kind O N g.B g.E add (N / M + 1 - k) (k + 1) e.2 g.tails slots
    return { g with cells := cells, tails := p.1, slots := p.2 }

/-! ### Comparing with the array -/

/-- The errors of block `k`: of the copy that answers, violated demands, of the job. -/
def faults (O : Blocks Stub M 0) (T B : ℕ) (a : Arr) (g : Chain Stub) (k : ℕ) (inTime : Bool) : ℕ × ℕ × ℕ :=
  let X := (points a).filter fun z => ((k * M : ℕ) : ℤ) ≤ z.1 && z.1 < (((k + 1) * M : ℕ) : ℤ)
  let D := ((range B).map fun j => (flis (vals ((a.take (k * M)).map fun o => o.filter (· ≤ j))) : ℤ)).toArray
  match g.slots.getD k none with
  | none => (1, 1, 1)
  | some s =>
    let j := (if inTime then roundsS O a.length B k g.E (M + 1 - s.seen * (M / (T / 4) + 1)) s.job
      else roundsS O a.length B k 1000000 (s.job.back.length + 300) s.job).val
    let tails := (range B).map fun j => ((rankS j (g.tails.getD k .nil)).val : ℤ)
    (if s.st.X = X && s.st.D = D && tails = D.toList && (listS s.row (k * M) []).val = X && s.seen < T / 4 then 0 else 1, s.st.bad,
      match j.now.take? with
      | none => 1
      | some h => if h.rest.isEmpty && j.back.isEmpty && h.st.X = X && h.st.D = D && h.st.bad = 0 && h.st.age = 2 * s.seen then 0 else 1)

/-- The bound for one assignment that is proved, `Rig.stepE`: `F` is the unit of the work of a block, `E` the budget. -/
def bound (T N M B E F : ℕ) : ℕ := 2 * ((T + M / T) * F + share T M * (E + 3) + lg (N + M + B + 3) + 3 + (if F ≤ E then 0 else (M + 1) * F) +
  (N / M + 1) * (F + 2 * E + 8 + 54 * lg (N + M + B + 3) + 3) + 4) + 2

/-- `big`: `T ≥ 16` and `M ≥ 3 T`, so that a job lasts over several events; few cells are used, so that most changes reach the later blocks. -/
def test (runs steps kind : ℕ) (dear big : Bool) (slow : ℕ := 1) : String × Array ℕ := Id.run do
  let mut s := 4711; let mut c := Array.replicate 11 0
  for run in [0:runs] do
    s := next s; let T := if big then 16 + rnd s 10 else 5 + rnd s 9
    s := next s; let M := if big then T * (3 + rnd s 5) else T + rnd s 12
    s := next s; let N := if big then M + rnd s (2 * M) else rnd s (4 * M)
    s := next s; let B := 1 + rnd s 4 + (if big then 3 else 0)
    let mut a : Arr := []
    for _ in [0:N] do
      s := next s
      a := (if (if big then 0 < rnd s 12 else rnd s 5 = 0) then none else some ((rnd (next s) (2 * B + 1) : ℕ) - (B : ℤ))) :: a
    let E := if big then 80 else 8
    let O : Blocks Stub M 0 := Blocks.of fun _ l r => stub T M B E dear l r
    let ω : Tape (Shared.Scale M) 0 := fun _ _ => 0
    let ev := fun g add x v => if kind = 0 then eventS O T ω g add x v else eventM kind O T ω g add x v
    let mut g := (startS O ⟨E / 2 / slow, 0⟩ 1 B ω a).val
    if g.E ≠ E / 2 / slow * 2 then c := c.modify 6 (· + 1)
    let mut focus := 0; let mut left := if big then 40 else 0
    for step in [0:steps + 1] do
      if left = 0 then s := next s; focus := rnd s (N / M + 1); s := next s; left := 1 + rnd s (if big then 40 else 12)
      left := left - 1
      s := next s; let x := if big then focus * M + 5 * rnd s 12 else if run % 2 = 0 then focus * M + rnd s M else rnd s (N + 2)
      s := next s; let y : ℤ := (rnd s (2 * B + 1) : ℕ) - (B : ℤ)
      let mut cost := 0
      let todo : List (Bool × ℤ) := if step = 0 || N ≤ x then [] else ((g.cells.getD x none).map fun v => (false, v)).toList ++ [(true, y)]
      let full := assignS O T ω g (x, y)
      for (add, v) in todo do
        c := c.modify 0 (· + 1)
        let old := g
        -- the demands at this event itself: the copy may be replaced at once
        match g.slots.getD (x / M) none with
        | some u =>
          c := c.modify 7 (· + (applyS O N B (x / M) (.inner (g.tails.getD (x / M) .nil) x v add) u.st).val.1.bad)
          if T / 4 ≤ u.seen + 1 && (roundsS O N B (x / M) g.E (share T M)
              ⟨u.job.now, .inner (g.tails.getD (x / M) .nil) x v add :: u.job.back⟩).val.ready.isNone then c := c.modify 10 (· + 1)
        | none => pure ()
        let r := ev g add x v
        g := r.val; cost := cost + r.cost
        a := a.set x (if add then some v else none)
        for k in [0:N / M + 1] do
          let f := faults O T B a g k (slow == 1)
          c := c.modify 6 (· + f.1); c := c.modify 7 (· + f.2.1); c := c.modify 8 (· + f.2.2)
          match old.slots.getD k none, g.slots.getD k none with
          | some u, some w =>
            if k = x / M && w.seen = 0 then c := c.modify 2 (· + 1)
            c := c.modify 3 (max (w.job.back.length + ((w.job.now.take?).map fun h => h.rest.length).getD 0))
            if k ≠ x / M && w.st.D ≠ u.st.D && u.job.now.take?.isNone then c := c.modify 1 (· + 1)
            if let some h := w.job.now.take? then if h.st.age > 0 then c := c.modify 4 (· + 1)
          | _, _ => pure ()
      if step = 0 then
        for k in [0:N / M + 1] do
          let f := faults O T B a g k (slow == 1)
          c := c.modify 6 (· + f.1); c := c.modify 7 (· + f.2.1); c := c.modify 8 (· + f.2.2)
      else
        let ans := lastS M g
        if ans.val ≠ flis (vals a) then c := c.modify 5 (· + 1)
        if bound T N M B g.E E < cost + ans.cost + 1 then c := c.modify 9 (· + 1)
        if kind = 0 || kind = 9 then
          if full.val.2 ≠ ans.val || (N > x && full.cost ≠ cost + ans.cost + 1) then c := c.modify 5 (· + 1)
  return (s!"error {kind}, dear {dear}, big {big}: events, external at a busy job, taken over, longest log, on events | " ++
    s!"answers, states, demands, jobs, over | late = {c.toList}", c)

/-- Print the line; fail if it is not as expected. -/
def say (line : String) (ok : Bool) : IO Unit := do
  IO.println line
  unless ok do throw <| IO.userError s!"NOT AS EXPECTED: {line}"

#eval show IO Unit from do
  for (runs, steps, kind, dear, big) in [(40, 30, 0, true, false), (40, 30, 0, false, false), (4, 60, 0, true, true), (4, 60, 0, false, true),
      (2, 60, 9, true, true)] do
    let c := test runs steps kind dear big
    let n := fun i => c.2.getD i 0
    say c.1 (n 5 + n 6 + n 7 + n 8 + n 9 == 0 && n 0 > 100 && n 1 > 10 && n 2 > 10 && n 3 > 3 && n 4 > 5)
  -- a budget that is too small: 1/4 of the unit, and 2
  for (runs, steps, kind, dear, big, slow) in
      [(40, 30, 0, true, false, 4), (4, 60, 0, false, true, 4), (4, 60, 0, true, true, 40), (2, 60, 9, true, true, 4)] do
    let c := test runs steps kind dear big slow
    let n := fun i => c.2.getD i 0
    say s!"too small a budget, 1/{slow}: {c.1}" (n 5 + n 6 + n 7 + n 8 + n 9 == 0 && n 0 > 100 && n 2 > 10 && n 10 > 10)
  let c := test 2 60 10 true true 4
  say s!"the same, planted, {c.1}" (c.2.getD 5 0 + c.2.getD 6 0 + c.2.getD 7 0 > 0)
  for kind in [1, 2, 3, 4, 5, 6, 7, 8] do
    let c := test 2 60 kind true true
    let n := fun i => c.2.getD i 0
    say s!"planted, {c.1}" (n 5 + n 6 + n 7 + n 8 + n 9 > 0 && (kind ≠ 7 || n 9 > 0))
  IO.println "CUBE SLOW OK"

end DynLIS.CubeOuter.Slow.Test
