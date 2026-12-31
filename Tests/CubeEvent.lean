module

public import RangeLIS.CubeOuter.EventProg
public meta import RangeLIS.CubeOuter.EventProg

/-!
# A point of the strip appears or disappears against brute force

Run: `lake build Tests.CubeEvent`, one minute. The other parts are replaced by brute-force stand-ins that satisfy their contracts, with the
freedom that the contracts leave used against the program: `lo` is the largest value that `Ends` allows, the tip is the last one that `TipOk`
allows. Windows of scale 0 come from random cuts, the one window of scale 1 is the whole strip, and its layers are all ranks, or (`thin`) about a
third of them. Cases that are not `Covered` are skipped and counted. Planted errors are made through the kit: no bands (then only the walk finds
changes), fuel for one step or two steps only, no second halves that grew, a probe that returns the greatest winner as `lo`. A run with 6000 cases, all ranks: 219 skipped, 2206 with a change, 0 wrong; planted errors wrong in 1520 (no bands), 27 and 1 (one step, two steps), 0 (no
second halves), 43 (`lo`) cases. That the test at the first key where a second half grew is needed shows `rise`: one rank only, and a change that is
neither at the value of the new point nor at the last key of the pivot.
-/

@[expose] public section

namespace DynLIS.CubeOuter.O6.Test

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps

def LO : ℤ := -2
def HI : ℤ := 11
def rng : List ℤ := (List.range 14).map fun k => (k : ℤ) - 2

structure Part where
  w : Win
  X : Grid
  V : List ℤ
  ps : List Point
  r : ℤ

def cov (w : Win) (i j : ℤ) : Bool := decide (w.Covers i j)
def sc (X : Grid) (p q : Point) : ℤ := score X p q
def ins (z : Point) (X : Grid) : Grid := (X.filter (·.1 < z.1)) ++ z :: X.filter (z.1 < ·.1)

/-- The maximal run that starts at the first column with the property (`none`: to the end). -/
def runOf (p : ℤ → Bool) : Option Jump :=
  match rng.find? p with
  | none => none
  | some a => some ⟨a, rng.find? fun j => decide (a < j) && !p j⟩

def bandsOf (w : Win) (lo hi : Grid) (r : ℤ) : List Band :=
  let row (j : ℤ) := rng.filter fun i => decide (i ≤ j) && cov w i j && sc hi (0, i) (r, j) != sc lo (0, i) (r, j)
  let one := rng.filterMap fun j => if cov w j j then match (row j).head?, (row j).getLast? with
    | some a, some b => some (j, (if w.a = none ∧ a = LO then none else some a), b)
    | _, _ => none else none
  let grp := one.foldl (fun acc x => match acc with
    | (b : Band) :: t => if b.r0 = x.2.1 ∧ b.r1 = x.2.2 ∧ b.c1 = some (x.1 - 1) then { b with c1 := some x.1 } :: t 
      else ⟨x.1, some x.1, x.2.1, x.2.2⟩ :: acc
    | [] => [⟨x.1, some x.1, x.2.1, x.2.2⟩]) []
  grp.reverse.map fun b => if b.c1 = some HI ∧ w.b = none then { b with c1 := none } else b

def longOps : PartOps Part (Array (Option Jump)) (Option (Found × ℕ × ℤ)) where
  build _ w X V ps := pure ⟨w, X, V, ps, 0⟩
  probe _ _ _ := pure none
  shift _ _ _ s := pure s
  admit _ y s := pure { s with V := y :: s.V }
  event _ z add s :=
    let X' := if add then ins z s.X else s.X.erase z
    let lo := if add then s.X else X'
    let hi := if add then X' else s.X
    pure (s, { s with X := X' }, (s.ps.map fun p => runOf fun j => decide (p.2 ≤ j) && cov s.w p.2 j && sc hi p (s.r, j) != sc lo p (s.r, j)).toArray)

def shortOps : PartOps Part (List Band) Found where
  build _ w X V ps := pure ⟨w, X, V, ps, 0⟩
  probe _ _ _ := pure ⟨0, 0, 0⟩
  shift _ _ _ s := pure s
  admit _ y s := pure { s with V := y :: s.V }
  event _ z add s :=
    let X' := if add then ins z s.X else s.X.erase z
    pure (s, { s with X := X' }, bandsOf s.w (if add then s.X else X') (if add then X' else s.X) s.r)

abbrev B := List (Room Part Part)

def table : TableOps B Part Part where
  build := pure
  near s j := pure (s.filter fun ρ => cov ρ.win j j)
  put s ρ' := pure (s.map fun ρ => if ρ.win = ρ'.win then ρ' else ρ)

/-- The points now: those of all windows. -/
def ptsOf (s : B) : Grid := (List.range 12).filterMap fun x => (s.flatMap fun ρ => (ρ.short.toList ++ ρ.layers).flatMap fun p => p.X.filter fun z =>
  decide (ρ.win.Holds z.2)).find? fun z => decide (z.1 = (x : ℤ))

def bestOf (D : ℤ → ℤ) (X : Grid) (q : Point) : ℤ := (rng.filter (· ≤ q.2)).foldl (fun m i => max m (D i + sc X (0, i) q)) (-1)

def probe (s : B) (d : ℤ → Run ℤ) (j : ℤ) : Run (Found × Option Tip) :=
  let D := fun i => (d i).val
  let X := ptsOf s
  let r := 11
  let V := s.flatMap fun ρ => (ρ.short.toList ++ ρ.layers).flatMap (·.V)
  let g := bestOf D X (r, j)
  let win := rng.filter fun i => decide (i ≤ j) && decide (D i + sc X (0, i) (r, j) = g)
  let least := win.headD 0
  let low := ((V.filter fun v => decide (least < v)).map (· - 1)).foldl min j
  let tips := (s.filter fun ρ => cov ρ.win j j).flatMap fun ρ => (ρ.layers.zipIdx.flatMap fun (l, q) => l.ps.zipIdx.filterMap fun (p, t) =>
    let W := bestOf D X p
    if p.2 ≤ j ∧ ρ.win.Covers p.2 j ∧ W + sc X p (r, j) = g then some (⟨ρ.win, q, t, p, W⟩ : Tip) else none)
  pure (⟨g, low, win.getLastD 0⟩, tips.getLast?)

def calm : BlockOps B 1 1 where
  build _ _ _ := pure []
  probe := probe
  external s _ _ _ _ := pure (s, none)
  event s _ _ _ _ := pure (s, none)

def halfOf (s : Part) (t : ℕ) (j : ℤ) : Run ℤ := pure (sc s.X (s.ps.getD t (0, 0)) (s.r, j))

def finder (S : List ℤ) : Finder := fun d => pure (S.find? fun s => (d s).val)

def next (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648
def rand (s : ℕ) (n k : ℕ) : ℕ × List ℕ := (List.range n).foldl (fun (s, l) _ => (next s, (next s / 65536 % k) :: l)) (s, [])

def rankOf (Y : Grid) (z : Point) : ℕ := lis ((Y.filter fun p => decide (p.1 ≤ z.1 ∧ p.2 < z.2)).map Prod.snd)

structure Count where
  runs : ℕ := 0
  skipped : ℕ := 0
  changed : ℕ := 0
  bad : ℕ := 0
  noBands : ℕ := 0
  oneStep : ℕ := 0
  twoSteps : ℕ := 0
  noGain : ℕ := 0
  wrongLo : ℕ := 0
  deriving Repr

def right (g g' : ℤ → ℤ) (o : Option Jump) : Bool := rng.all fun i => decide (g' i = g i + bump o i)

/-- `Y`: the points at the build; `lo`: those now, without `z`; `D`: the profile; `cc`: a window ends at `k` if entry `k` is 0; `keep`: the ranks. -/
def trial (Y lo : Grid) (D : ℤ → ℤ) (z : Point) (cc : List ℕ) (add : Bool) (keep : ℕ → Bool) (c : Count) : Count := Id.run do
  let hi := ins z lo
  let cuts := cc.zipIdx.filterMap fun (x, k) => if x = 0 then some (k : ℤ) else none
  let ends : List (Option ℤ) := none :: cuts.map some ++ [none]
  let wins : List Win := if ends.length = 2 then [⟨none, none, 0⟩] else (ends.zip (ends.drop 2)).map fun (a, b) => ⟨a, b, 0⟩
  let X := if add then lo else hi
  let V := cuts ++ (Y ++ X).map Prod.snd
  let whole : Win := ⟨none, none, 1⟩
  let layers := ((List.range 8).map fun q => Y.filter fun p => rankOf Y p = q && keep q).filter (· ≠ [])
  let sorted := layers.map fun l => l.mergeSort fun p q => decide (p.2 < q.2 ∨ (p.2 = q.2 ∧ q.1 ≤ p.1))
  let rooms : B := (wins.map fun w => ⟨w, some ⟨w, X.filter fun p => decide (w.Holds p.2), V, [], 11⟩, []⟩) ++
    [⟨whole, none, sorted.map fun ps => ⟨whole, X, V, ps, 11⟩⟩]
  let covered (X : Grid) := rng.all fun i => rng.all fun j => !decide (i ≤ j) || wins.any (fun w => cov w i j) ||
    layers.flatten.any fun p => decide (i ≤ p.2 ∧ p.2 ≤ j) && sc X (0, i) p + sc X p (11, j) == sc X (0, i) (11, j)
  if !(covered lo && covered hi) then return { c with runs := c.runs + 1, skipped := c.skipped + 1 }
  let S := (rng.filter fun i => decide (D i ≠ D (i - 1)) || V.contains i || decide (i = z.2))
  let g := fun j => bestOf D lo (11, j)
  let g' := fun j => bestOf D hi (11, j)
  let K : Kit B Part Part 1 1 := ⟨calm, table, longOps, halfOf, shortOps, Y.length + 3⟩
  let run (K : Kit B Part Part 1 1) := right g g' ((eventOps K).event rooms (finder S) (fun i => pure (D i)) z add).val.2
  let fail (K : Kit B Part Part 1 1) := if run K then 0 else 1
  return { runs := c.runs + 1, skipped := c.skipped, changed := c.changed + (if right g g' none then 0 else 1), bad := c.bad + fail K,
           noBands := c.noBands + fail { K with short := { shortOps with event := fun d z a s => do
             let e ← shortOps.event d z a s; return (e.1, e.2.1, []) } },
           oneStep := c.oneStep + fail { K with fuel := 1 }, twoSteps := c.twoSteps + fail { K with fuel := 2 },
           wrongLo := c.wrongLo + fail { K with calm := { calm with probe := fun s d j => do
             let f ← probe s d j; return (⟨f.1.value, f.1.hi, f.1.hi⟩, f.2) } },
           noGain := c.noGain + fail { K with long := { longOps with event := fun d z a s => do
             let e ← longOps.event d z a s; return (e.1, e.2.1, e.2.2.map fun _ => none) } } }

def case (thin : Bool) (seed : ℕ) (c : Count) : Count := Id.run do
  let (s1, v) := rand seed 10 10
  let (s2, u) := rand s1 10 4
  let (s3, dd) := rand s2 10 3
  let (s4, cc) := rand s3 10 4
  let (_, m) := rand s4 3 10
  -- the points at the build, the points now (some moved away), the profile
  let Y : Grid := ((v.zip u).zipIdx.filterMap fun ((v, u), x) => if u = 0 then none else some ((x + 1 : ℤ), (v : ℤ)))
  let X₀ : Grid := Y.filter fun z => decide (z.1 ≠ (m.getD 0 0 : ℤ) + 1)
  let D : ℤ → ℤ := fun i => ((dd.zipIdx.filter fun (x, k) => decide (x = 0) && decide ((k : ℤ) ≤ i)).length : ℤ)
  let z : Point := ((m.getD 1 0 : ℤ) + 1, (m.getD 2 0 : ℤ))
  let keep := fun (q : ℕ) => !thin || next (next (seed + 31 * q)) / 65536 % 3 = 0
  return trial Y (X₀.filter fun p => decide (p.1 ≠ z.1)) D z cc (seed % 2 = 0) keep c
/-- `1 2 3 7 8 _ 6 4`, and 5 comes to position 6. The only pivot is the first point; the windows of scale 0 end at 2 and 4. -/
def rise : Count :=
  let Y : Grid := [(1, 1), (2, 2), (3, 3), (4, 7), (5, 8), (7, 6), (8, 4)]
  trial Y Y (fun _ => 0) (6, 5) [1, 1, 0, 1, 0, 1, 1, 1, 1, 1] true (· = 0) {}

/-- Print the line; fail if it is not as expected. -/
def say (line : String) (ok : Bool) : IO Unit := do
  IO.println line
  unless ok do throw <| IO.userError s!"NOT AS EXPECTED: {line}"

#eval show IO Unit from do
  let r := rise
  say s!"rise: {(repr r).pretty (width := 1000)}" (r.skipped == 0 && r.changed == 1 && r.bad == 0 && r.noGain == 1)
  let a := (List.range 500).foldl (fun c k => case false (k * 7919 + 13) c) {}
  say s!"all ranks: {(repr a).pretty (width := 1000)}" (a.bad == 0 && a.skipped < 25 && a.changed > 100 && a.noBands > 50 && a.wrongLo > 0)
  let b := (List.range 100).foldl (fun c k => case true (k * 7919 + 13) c) {}
  say s!"few ranks: {(repr b).pretty (width := 1000)}" (b.bad == 0 && b.changed > 10 && b.noBands > 5)
  IO.println "CUBE EVENT OK"

end DynLIS.CubeOuter.O6.Test
