module

public import RangeLIS.Headline.CorridorWorst
public meta import RangeLIS.Headline.CorridorWorst

/-!
# Test of the worst-case variant (`Corridor/WorstDefs.lean`) against brute force. Not part of the library.

`S` is the brute-force `SnapAlg` of `Tests/CorridorWrap.lean`: a list with a repeated cell or a cell outside the array gets a wrong answer. Steps
declared: `(n + 1) Φ` for making, `(1 + e) Φ` for asking, `Φ = 7`. Checked after every assignment: answers; the whole state against `run_inv`;
every bound of `Worst.good`; and a **ledger**: what an assignment pays for the job, computed here from the steps of `renew`, and that a job is adopted
only when all its steps are paid.

The job reads its own copy of the array while the current one is written to. Counted: assignments in the course of that pass, to cells that it has
read and to cells that it has not.

Wrong variants that must give wrong answers: the job forgets the last `E` assignments; the list of the wrong period is adopted (none); the number
of the period is not increased; a cell enters `old` twice. Wrong variants that must break the ledger or the form of the state: adopting one
assignment too early, half the budget. Slow variants that must break a bound: the job is paid at once; `old` is never shortened.

**Reading the current array instead of a copy** (no copy on write) must give snapshots that are not the array of any moment. The answers stay
right, and the test shows that too: a cell that changes after the snapshot was ordered is in the list, and its content in the snapshot is not
used. The structure does not do this, because then the job would read what others write, which `Later` does not allow.
-/

@[expose] public section

open RangeLIS RangeLIS.Corridor RangeLIS.Corridor.Worst Steps

/-! ### `Later` -/

#guard ((Later.defer (lenL [5, 6, 7])).work 3).val.take? = none
#guard ((Later.defer (lenL [5, 6, 7])).work 4).val.take? = some 3
#guard ((Later.defer (lenL [5, 6, 7])).work 9).cost = 5
#guard (do let d ← (Later.defer (lenL [5, 6, 7])).work 3; d.work 9 : Steps _).cost = 6

/-! ### The factor, computed -/

#eval show IO Unit from do
  let mut bad := 0
  for n in [0:3000] do
    if (phiS 3 n).val ≠ Phi 3 n ∨ (phiS 3 n).cost > (n + 1) * (2 * Phi 3 n + 10) then bad := bad + 1
  IO.println s!"phiS: 3000 values, {bad} wrong; {(phiS 149 1000).cost} steps for n = 1000"
  unless bad = 0 do throw (IO.userError "FAILED")

/-! ### Brute force, and the variants -/

def Φ₀ : ℕ := 7

def brute : SnapAlg where
  St := Arr
  build a := ⟨a, (a.length + 1) * Φ₀⟩
  ask a ch l r := ⟨if (ch.map Prod.fst).Nodup ∧ ∀ c ∈ ch, c.1 < a.length then rangeLis (opsApply a ch) l r else 999,
    (1 + ch.length) * Φ₀⟩

abbrev St := Worst.State brute
abbrev Op := ℕ × Option ℤ

/-- `assign` with parts to be replaced: the update of the lists, their change at the end of a period, the next job, and whether to adopt now.
Adopting takes the result whether it is paid or not. -/
def variant (touch : Lists → ℕ → Lists) (turn : Lists → Lists) (next : Arr → List Op → Steps (Arr × Arr)) (now : St → Bool) (W : St) (o : Op) : St :=
  let L := touch W.lists o.1
  let A := W.arr.setIfInBounds o.1 o.2
  let log := o :: W.log
  let job := (W.job.work W.budget).val
  match if now W then ((job.work (2 ^ 60)).val).take? else none with
  | none => ⟨W.inst, A, L, log, job, W.period, W.budget, W.age + 1⟩
  | some (s, a) => ⟨s, A, turn L, [], .defer (next a log), W.period, W.budget, 0⟩

def rightTouch (L : Lists) (x : ℕ) : Lists := (L.touch x).val
def rightNext (a : Arr) (log : List Op) : Steps (Arr × Arr) := renew brute a log
def onTime (W : St) : Bool := decide (W.period ≤ W.age + 1)

/-- The last `E` assignments are forgotten. -/
def forget := variant rightTouch Lists.turn (fun a _ => rightNext a []) onTime
/-- The new snapshot is adopted with an empty list. -/
def wrongList := variant rightTouch (fun L => ⟨[], [], L.stamp, L.gen + 1⟩) rightNext onTime
/-- The number of the period stays. -/
def sameGen := variant rightTouch (fun L => ⟨L.new, [], L.stamp, L.gen⟩) rightNext onTime
/-- A cell of the period before is put into `old` once more. -/
def twice := variant (fun L x => let R := rightTouch L x; if L.stamp.getD x 0 + 1 = L.gen then { R with old := x :: L.old } else R)
  Lists.turn rightNext onTime
/-- `old` stays when a new snapshot is adopted. -/
def longList := variant rightTouch (fun L => ⟨L.old, [], L.stamp.map fun s => if s = 0 then 0 else L.gen, L.gen + 1⟩) rightNext onTime
/-- Adopting at the last assignment but one of a period. -/
def early := variant rightTouch Lists.turn rightNext fun W => decide (W.period ≤ W.age + 2)

def rnd (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def cellOf (s : ℕ) : Option ℤ := if s / 2 ^ 20 % 5 = 0 then none else some ((s / 2 ^ 30 % 7 : ℕ) - 3 : ℤ)

/-! ### The runs -/

abbrev Counts := IO.Ref (Std.HashMap String ℕ)

def count (C : Counts) (name : String) (c : Bool) : IO Unit := if c then C.modify fun m => m.insert name (m.getD name 0 + 1) else pure ()

/-- The variants that change `assign`, with the names of their counters. -/
def variants : List (String × (St → Op → St)) :=
  [("forget", forget), ("wrong list", wrongList), ("same number", sameGen), ("twice", twice), ("early", early), ("long list", longList),
   ("half", fun W o => (Worst.assign brute W o.1 o.2).val)]

/-- What the test knows without the structure: the initial and the present array, the assignments, the array when the present job was ordered, the
steps of the job, those paid; the array read cell by cell while it changes, and the snapshot made of the last such reading. -/
structure Shadow where
  a₀ : Arr
  a : Arr
  ops : List Op := []
  base : Arr
  due : ℕ := 0
  paid : ℕ := 0
  mix : Array (Option ℤ)
  torn : Arr

/-- Is the state what `run_inv` says? -/
def formOk (E n : ℕ) (W : St) (H : Shadow) : Bool :=
  let ops := H.ops
  let old := Wrap.touched n (ops.drop (served E ops))
  let new := Wrap.touched n (ops.drop (Wrap.snapAt E ops))
  decide ((show Arr from W.inst) = opsApply H.a₀ (ops.take (served E ops)) ∧ W.arr.toList = H.a) &&
  decide (W.lists.old.length = changed E n ops ∧ W.lists.old.toFinset = old ∧ W.lists.new.length = new.card ∧ W.lists.new.toFinset = new) &&
  decide (W.age = ops.length % E ∧ W.log.reverse = ops.drop (Wrap.snapAt E ops) ∧ W.job.unpaid = H.due - H.paid) &&
  decide (W.job.result.2 = opsApply H.a₀ (ops.take (Wrap.snapAt E ops)) ∧ changed E n ops < 2 * E)

/-- Count the cases that the assignment of `x` belongs to. `o` steps of a job come before the pass that reads its array. -/
def cases (C : Counts) (E n o x : ℕ) (W : St) (H : Shadow) : IO Unit := do
  count C "outside" (x = n)
  count C "again" (x ∈ W.lists.new)
  count C "only old" (x ∈ W.lists.old ∧ x ∉ W.lists.new)
  count C "n = 0" (n = 0)
  count C "E > n" (E > n)
  count C "in a job" (H.paid < H.due)
  let reading := decide (o < H.paid ∧ H.paid < o + n ∧ x < n)
  count C "read" (reading ∧ o + x + 1 ≤ H.paid)
  count C "unread" (reading ∧ H.paid < o + x + 1)

/-- One assignment: the structure against the ledger and the bounds. -/
def step (C : Counts) (E n : ℕ) (W : St) (H : Shadow) (x : ℕ) (v : Option ℤ) : IO (St × Shadow × ℕ) := do
  let R := Worst.assign brute W x v
  let pay := min W.budget (H.due - H.paid)
  let o := 1 + (n + 1) + (2 * E + 1)
  cases C E n o x W H
  count C "ledger" (R.cost ≠ 3 + (if x < n ∧ x ∉ W.lists.new then 1 else 0) + pay)
  count C "bound" (R.cost > (n / E + 1) * (Φ₀ + 11))
  count C "slow: at once" ((Worst.assign brute { W with budget := 2 ^ 60 } x v).cost > (n / E + 1) * (Φ₀ + 11))
  let a := H.a.set x v
  let ops := H.ops ++ [(x, v)]
  let mix := (List.range n).foldl (fun (m : Array (Option ℤ)) j =>
    if H.paid < o + j + 1 ∧ o + j + 1 ≤ H.paid + pay then m.setIfInBounds j (a.getD j none) else m) H.mix
  let mut H' : Shadow := { H with a := a, ops := ops, mix := mix, paid := H.paid + pay }
  if ops.length % E = 0 then
    count C "adopted" true
    count C "ledger" (H'.paid ≠ H.due)
    count C "torn" (mix.toList ≠ H.base)
    let due := (renew brute H.base (ops.drop (ops.length - E)).reverse).cost
    H' := { H' with base := a, due := due, paid := 0, torn := mix.toList }
  count C "form" (!formOk E n R.val H')
  count C "big" (changed E n ops ≥ 3)
  return (R.val, H', R.cost)

/-- All queries; on more than 9 cells only those of at most 8 cells. -/
def queries (C : Counts) (E n : ℕ) (W : St) (H : Shadow) (Ws : List (String × (St → Op → St) × St)) : IO Unit := do
  let e := changed E n H.ops
  for l in [0:n + 1] do for r in [(if n > 9 then l else 0):(if n > 9 then min (l + 8) (n + 1) else n + 1)] do
    let right := rangeLis H.a l r
    let q := Worst.query brute W l r
    count C "queries" true
    count C "wrong" (q.val ≠ right)
    count C "bound" (q.cost > (1 + e) * (Φ₀ + 2))
    for (name, _, V) in Ws do
      count C name ((Worst.query brute V l r).val ≠ right)
      if name = "long list" then count C "slow: long list" ((Worst.query brute V l r).cost > (1 + e) * (Φ₀ + 2))
    count C "torn answers" ((brute.ask H.torn (W.lists.old.map fun x => (x, H.a.getD x none)) l r).val ≠ right)

/-- One run of `len` assignments with the period `E`; every `q`-th state is asked everything. -/
def oneRun (C : Counts) (per : ℕ → Steps ℕ) (E n len q seed : ℕ) : IO ℕ := do
  let mut s := seed
  let mut a : Arr := []
  for _ in [0:n] do
    s := rnd s; a := cellOf s :: a
  let top := fun _ => pure Φ₀
  let B := Worst.build brute per top a
  count C "bound" (B.cost > (n + 1) * (3 * Φ₀ + 17))
  let mut W := B.val
  let mut H : Shadow := { a₀ := a, a := a, base := a, mix := a.toArray, torn := a }
  let mut Ws := variants.map fun (name, f) => (name, f, if name = "half" then { W with budget := W.budget / 2 } else W)
  let mut costs : List ℕ := []
  for t in [0:len] do
    s := rnd s; let x := s / 2 ^ 20 % (n + 1)
    s := rnd s; let v := cellOf s
    let (W', H', c) ← step C E n W H x v
    W := W'; H := H'; costs := costs ++ [c]
    for (name, _, V) in Ws do
      if name = "early" then count C "unpaid" (V.period ≤ V.age + 2 ∧ (V.job.work V.budget).val.unpaid > 0)
    Ws := Ws.map fun (name, f, V) => (name, f, f V (x, v))
    for (name, _, V) in Ws do
      if name = "half" then count C "too old" (V.age ≥ E)
    if t % q = 0 then queries C E n W H Ws
  let m := memory brute per top a H.ops
  count C "bound" (m ≠ B.cost + (costs.drop (served E H.ops)).sum ∨ m > (n + E + 1) * (5 * Φ₀ + 39))
  return s

#eval show IO Unit from do
  let C : Counts ← IO.mkRef {}
  let mut s := 5
  for i in [0:216] do
    let n := i % 9
    let E := [1, 2, 3, 5, n + 1, 40, 1000, 0].getD (i / 9 % 8) 1
    let per := if E = 0 then Wrap.rootPer else Wrap.fixed E
    let E := if E = 0 then Nat.sqrt n + 1 else E
    s ← oneRun C per E n (if E = 40 then 130 else 24) (if E = 40 then 10 else 2) s
  -- more cells, so that a job reads its array for more than one assignment
  for i in [0:30] do s ← oneRun C (Wrap.fixed 40) 40 (12 + i % 10) 130 15 s
  let m ← C.get
  let c := fun name => m.getD name 0
  IO.println s!"{c "queries"} queries, {c "wrong"} wrong; {c "form"} states of a wrong form, {c "bound"} bounds broken, {c "ledger"} payments wrong"
  IO.println s!"cases: {c "adopted"} snapshots adopted, {c "in a job"} assignments during a job, {c "read"} during its reading pass to a cell \
    already read, {c "unread"} to one not yet read; {c "outside"} outside the array, {c "again"} to a cell in both lists, \
    {c "only old"} to one only in `old`; {c "n = 0"} with n = 0, {c "E > n"} with E > n; {c "big"} states with 3 or more changed cells"
  IO.println s!"wrong answers: last period forgotten {c "forget"}, wrong list {c "wrong list"}, number of the period kept {c "same number"}, \
    twice in `old` {c "twice"}"
  IO.println s!"caught otherwise: adopted {c "unpaid"} times with unpaid steps ({c "early"} wrong answers), half the budget \
    {c "too old"} states too old ({c "half"} wrong answers); slow: job paid at once {c "slow: at once"}, \
    `old` never shortened {c "slow: long list"} ({c "long list"} wrong answers)"
  IO.println s!"reading the current array: {c "torn"} of {c "adopted"} snapshots are not the array they should be, {c "torn answers"} wrong answers"
  for name in ["wrong", "form", "bound", "ledger", "early", "half", "long list", "torn answers"] do
    unless c name = 0 do throw (IO.userError s!"FAILED: {name}")
  for (name, least) in [("queries", 50000), ("adopted", 500), ("in a job", 1000), ("read", 60), ("unread", 60), ("outside", 200), ("again", 200),
      ("only old", 200), ("n = 0", 100), ("E > n", 1000), ("big", 200), ("forget", 100), ("wrong list", 100), ("same number", 100), ("twice", 100),
      ("unpaid", 100), ("too old", 100), ("slow: at once", 100), ("slow: long list", 100), ("torn", 20)] do
    unless c name ≥ least do throw (IO.userError s!"a case is missing: {name}")

/-! ### The structure of the final theorem itself, on small arrays -/

#eval show IO Unit from do
  let mut s := 11; let mut asked := 0; let mut bad := 0; let mut most := 0
  for n in [0:6] do
    let mut a : Arr := []
    for _ in [0:n] do
      s := rnd s; a := cellOf s :: a
    let mut W := (Worst.build corridor Wrap.rootPer (phiS 149) a).val
    for _ in [0:9] do
      s := rnd s; let x := s / 2 ^ 20 % (n + 1)
      s := rnd s; let v := cellOf s
      let R := Worst.assign corridor W x v
      a := a.set x v; W := R.val; most := max most R.cost
      for l in [0:n + 1] do for r in [0:n + 1] do
        asked := asked + 1
        if (Worst.query corridor W l r).val ≠ rangeLis a l r then bad := bad + 1
  IO.println s!"corridor: {asked} queries, {bad} wrong; most steps of an assignment {most}"
  unless bad = 0 do throw (IO.userError "FAILED")
