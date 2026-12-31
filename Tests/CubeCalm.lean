module

public import RangeLIS.CubeOuter.CalmDefs
public meta import RangeLIS.CubeOuter.CalmDefs

/-!
# The table of windows, probes, changes from outside against brute force

Run: `lake build Tests.CubeCalm`, 15 s.

`go`: the block programs over brute-force parts (each keeps its own copy of the profile, so a room that is not changed answers wrong), against brute
force: probes with their pivots, and changes of the profile that enters, up and down. `table`: the table alone, against a filter.

Planted errors (first argument): 1, `near` leaves out a room; 2, `put` in a wrong or ignored scale; 3, the change reads the old profile. Error 1 is
seen by `table`, not by `go`: its few windows overlap so much that one of them is never needed.
-/

@[expose] public section

set_option autoImplicit false

namespace CalmTest

open DynLIS DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS RangeLIS.Steps

def LO : ℤ := -2
def HI : ℤ := 9
def l : ℤ := -1
def r : ℤ := 20
def rng : List ℤ := (List.range 12).map fun i => LO + i

/-- A brute-force part: keeps its own copy of the profile, so a room that is not shifted answers wrong. -/
structure BL where
  w : Win
  ps : List Point
  X : List Point
  D : List ℤ

def BL.d (s : BL) (i : ℤ) : ℤ := s.D.getD (i - LO).toNat 0

def snap (d : ℤ → Steps ℤ) : List ℤ := rng.map fun i => (d i).val

/-- Best value, least and greatest winner among the thresholds of the window. -/
def bestOf (D : ℤ → ℤ) (X : List Point) (a : Option ℤ) (q : Point) : Found :=
  let c := (rng.filter fun i => decide (i ≤ q.2) && (match a with | none => true | some a => decide (a ≤ i))).map fun i => (i, D i + score X (l, i) q)
  let g := c.foldl (fun m x => max m x.2) (-100)
  let W := (c.filter fun x => x.2 == g).map Prod.fst
  ⟨g, W.foldl min 100, W.foldl max (-100)⟩

def longB : PartOps BL (Array (Option Jump)) (Option (Found × ℕ × ℤ)) where
  build d w pts _ ps := return ⟨w, ps, pts, snap d⟩
  probe _ s j := return Id.run do
    let mut o : Option (Found × ℕ × ℤ) := none
    for (p, t) in s.ps.zipIdx do
      if p.2 ≤ j then
        let f := bestOf s.d s.X s.w.a p
        let g : Found := ⟨f.value + score s.X p (r, j), f.lo, f.hi⟩
        match o with
        | none => o := some (g, t, f.value)
        | some (h, t', W) =>
          if h.value < g.value then o := some (g, t, f.value)
          else if h.value = g.value then o := some (⟨h.value, min h.lo g.lo, max h.hi g.hi⟩, t', W)
    return o
  shift _ dnew _ s := return { s with D := snap dnew }
  admit _ _ s := return s
  event _ _ _ s := return (s, s, #[])

def shortB : PartOps BL (List Band) Found where
  build d w pts _ ps := return ⟨w, ps, pts, snap d⟩
  probe _ s j := return bestOf s.d s.X s.w.a (r, j)
  shift _ dnew _ s := return { s with D := snap dnew }
  admit _ _ s := return s
  event _ _ _ s := return (s, s, [])

def adj (a d : ℤ) : List ℤ → List (ℤ × ℤ)
  | [] => [(a, d)]
  | e :: es => (a, e) :: (if es = [] then [] else adj d e es)

/-- Greedy windows with small caps; every rank is a layer. The order of the windows is mixed. -/
def cutB (Y : List Point) (R : ℕ) : List WinData := Id.run do
  let mut out := []
  for k in [0, 1, 2, 3] do
    let cap := 2 * 2 ^ k
    let g := Fixed.greedy Y l r cap (Fixed.top Y) (Fixed.labels Y).card (Fixed.bottom Y)
    for u in adj (Fixed.bottom Y) g.1 g.2 do
      let w := Win.of Y k u
      let pts := w.pts Y l r
      let lay := (List.range R).map fun x =>
        (pts.filter fun z => w.rank Y l r z = x + 1).mergeSort fun p q => decide (p.2 < q.2 ∨ (p.2 = q.2 ∧ q.1 ≤ p.1))
      let x : WinData := ⟨w, pts, (pts.map Prod.snd).dedup.mergeSort, lay⟩
      out := if out.length % 2 = 0 then x :: out else out ++ [x]
  return out

def kitB (Y : List Point) (R : ℕ) (T : TableOps (O5.Table BL BL) BL BL) : Kit (O5.Table BL BL) BL BL 8 R where
  cut _ _ _ _ := return cutB Y R
  long := longB
  pivot s t := return s.ps.getD t (0, 0)
  short := shortB
  table := T

def finder (S : List ℤ) : Finder := fun p => do
  tick
  return S.find? fun s => (p s).val

def reader (s : List ℤ) : ℤ → Steps ℤ := fun i => return ((s.filter (· ≤ i)).length : ℤ)

/-- Is the answer of a probe right? Returns also whether the case has content. -/
def okProbe (D : ℤ → ℤ) (V : List ℤ) (Y : List Point) (j : ℤ) (o : Found × Option Tip) : Bool :=
  let b := bestOf D Y none (r, j)
  let W := (rng.filter (· ≤ j)).filter fun i => D i + score Y (l, i) (r, j) == b.value
  let f := o.1
  f.value == b.value && f.hi == b.hi && W.contains f.lo && W.all (fun i => V.all fun v => !(decide (i < v)) || decide (f.lo < v)) &&
  match o.2 with
  | none => Y.all fun p => W.all fun i => !(decide (i ≤ p.2 ∧ p.2 ≤ j)) || !(route Y (l, i) (r, j) p == score Y (l, i) (r, j))
  | some u => Y.contains u.p && decide (u.p.2 ≤ j) && u.W == (bestOf D Y none u.p).value && u.W + score Y u.p (r, j) == b.value

def next (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

structure Cnt where
  cases : ℕ := 0
  probes : ℕ := 0
  tips : ℕ := 0
  maxNear : ℕ := 0
  wins : ℕ := 0
  ext : ℕ := 0
  extSome : ℕ := 0
  stopSome : ℕ := 0
  bad : ℕ := 0
  deriving Repr

def go (mu : ℕ) (n seed : ℕ) : Cnt := Id.run do
  let mut s := seed
  let mut c : Cnt := {}
  for _ in List.range n do
    c := { c with cases := c.cases + 1 }
    let mut Y : List Point := []
    for x in List.range 9 do
      s := next s
      if (s / 65536) % 8 ≠ 0 then
        s := next s
        Y := Y ++ [((x : ℤ), (((s / 65536) % 8 : ℕ) : ℤ))]
    let mut t : List ℤ := []
    for v in List.range 8 do
      s := next s
      if (s / 65536) % 2 = 0 then t := t ++ [(v : ℤ)]
    let R := 9
    let T := tableOps 8 BL BL
    let T := if mu = 1 then { T with near := fun b j => do let x ← T.near b j; return x.dropLast } else T
    let T := if mu = 2 then { T with put := fun b ρ => if ρ.win.k = 1 then return b else T.put b ρ } else T
    let K := kitB Y R T
    let V := (Y.map Prod.snd).dedup
    let cw := cutB Y R
    c := { c with wins := max c.wins cw.length }
    let b := (O5.build K 1 1 (fun _ _ => 1) (reader t) Y).val
    let D := fun i => (reader t i).val
    for j in rng do
      let o := (O5.probe K b (reader t) j).val
      c := { c with probes := c.probes + 1, tips := c.tips + (if o.2.isSome then 1 else 0), maxNear := max c.maxNear (T.near b j).val.length }
      if !(okProbe D V Y j o) then c := { c with bad := c.bad + 1 }
    -- a pulse: a tail `u` goes to `w` (or away), or back
    match t with
    | [] => pure ()
    | _ =>
      s := next s
      let u := t.getD ((s / 65536) % t.length) 0
      let nxt := (t.filter (u < ·)).foldl min 100
      s := next s
      let w := u + 1 + (((s / 65536) % 5 : ℕ) : ℤ)
      let ends : Option ℤ := if w < nxt then some w else if nxt = 100 then none else if u + 1 < nxt then some (u + 1) else some u
      let low := if ends = some u then t else (t.filter (· ≠ u)) ++ (match ends with | none => [] | some w => [w])
      let I : Jump := ⟨u, ends⟩
      let S := ((V ++ t ++ low).dedup).mergeSort
      for up in [true, false] do
        let (old, new) := if up then (low, t) else (t, low)
        let b0 := (O5.build K 1 1 (fun _ _ => 1) (reader old) Y).val
        let x := (O5.external K b0 (finder S) (reader t) (if mu = 3 then reader t else reader new) I).val
        c := { c with ext := c.ext + 1, extSome := c.extSome + (if x.2.isSome then 1 else 0),
                      stopSome := c.stopSome + (match x.2 with | some ⟨_, some _⟩ => 1 | _ => 0) }
        for j in rng do
          let g := (bestOf (fun i => (reader low i).val) Y none (r, j)).value
          let g' := (bestOf (fun i => (reader t i).val) Y none (r, j)).value
          if g' ≠ g + bump x.2 j then c := { c with bad := c.bad + 1 }
          if !(okProbe (fun i => (reader new i).val) V Y j (O5.probe K x.1 (reader new) j).val) then c := { c with bad := c.bad + 1 }
  return c

/-- The table alone: `m` cuts in each of 5 scales, `near` at every column and after some `put`s, against a filter. -/
def table (mu : ℕ) (m : ℕ) : ℕ × ℕ × ℕ × ℕ := Id.run do
  let mut bad := 0
  let mut full := 0
  let mut cost := 0
  let mut rs : List (Room ℕ ℕ) := []
  for k in List.range 5 do
    let n := m / 2 ^ k + 1
    let cut : ℕ → ℤ := fun i => ((i * 3 * 2 ^ k + (i * i) % 2 : ℕ) : ℤ)
    for i in List.range n do
      let w : Win := ⟨if i = 0 then none else some (cut i), if i + 1 = n then none else some (cut (i + 2)), k⟩
      rs := if i % 3 = 0 then ⟨w, none, [i]⟩ :: rs else rs ++ [⟨w, none, [i]⟩]
  let O := tableOps 1000 ℕ ℕ
  let mut b := (O.build rs).val
  for r in List.range (rs.length + 1) do
    if r % 7 = 0 then
      for j0 in List.range (3 * m + 10) do
        let j : ℤ := (j0 : ℤ) - 2
        let x := O.near b j
        let y := (if mu = 1 then x.val.dropLast else x.val).map fun ρ => (ρ.win, ρ.layers)
        let z := (rs.filter fun ρ => decide (ρ.win.Covers j j)).map fun ρ => (ρ.win, ρ.layers)
        cost := max cost x.cost
        full := full + (if z.length ≥ 10 then 1 else 0)
        if y.length ≠ z.length ∨ !(z.all y.contains) then bad := bad + 1
    match rs[(r * 5) % rs.length]? with
    | none => pure ()
    | some ρ =>
      let ρ' : Room ℕ ℕ := ⟨if mu = 2 then { ρ.win with k := ρ.win.k + 1 } else ρ.win, none, [1000 + r]⟩
      b := (O.put b ρ').val
      rs := rs.map fun x => if x.win = ρ.win then ⟨ρ.win, none, [1000 + r]⟩ else x
  return (rs.length, full, cost, bad)

/-- Print the line; fail if it is not as expected. -/
def say (line : String) (ok : Bool) : IO Unit := do
  IO.println line
  unless ok do throw <| IO.userError s!"NOT AS EXPECTED: {line}"

#eval show IO Unit from do
  let t := table 0 40
  say s!"table: {t.1} rooms, {t.2.1} queries that find at least ten, at most {t.2.2.1} steps of `near`, {t.2.2.2} errors"
    (t.2.2.2 == 0 && t.2.1 ≥ 1000)
  let c := go 0 60 1
  say s!"{(repr c).pretty (width := 1000)}" (c.bad == 0 && c.tips ≥ 500 && c.extSome ≥ 20 && c.stopSome ≥ 10)
  let b := (table 1 40).2.2.2
  say s!"planted, `near` leaves out a room: {b} errors" (b > 0)
  let b := ((table 2 40).2.2.2, (go 2 20 3).bad)
  say s!"planted, `put` in a wrong or ignored scale: {b} errors" (b.1 > 0 && b.2 > 0)
  let b := (go 3 20 4).bad
  say s!"planted, the change reads the old profile: {b} errors" (b > 0)
  IO.println "CUBE CALM OK"

end CalmTest
