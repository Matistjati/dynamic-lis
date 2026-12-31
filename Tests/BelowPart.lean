module

public import RangeLIS.BelowHalf.PartDefs
public meta import RangeLIS.BelowHalf.PartDefs

/-!
# Tests of the partition against brute force

Random sorted points with different heights; `B` from 2 to 4, `S` from 1 to 3, `P` from 1 to 4. For every pair: how many terms have it (one), and the two
inequalities for the scores of its term. The points of the terms, their numbers, the walk down, the counts. The bounds of the theorems for steps,
splits and mass.

**Wrong variants**, each of which must be noticed: the scan down from the divider without reversing the columns; low products not merged; one width
for all scores; bins that are twice too wide from the start; the walk that goes left at the divider. A control that must **not** be noticed: the head at
the divider left out of the starts. It shifts a test by at most one, and the inequalities have this slack.
-/

@[expose] public section

open RangeLIS RangeLIS.BelowHalf WaveLIS
open DynLIS.CubeOuter (lg)

def rnd (s : ℕ) : ℕ := ((s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64) / 4096

def need (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError msg

def fast (Z : List Point) (u v : Point) : ℕ := Id.run do
  let c := ((Z.filter (interior u v)).map Prod.snd).toArray; let mut e : Array ℕ := #[]; let mut top := 0
  for i in [0:c.size] do
    let mut m := 1
    for j in [0:i] do if c.getD j 0 < c.getD i 0 then m := max m (e.getD j 0 + 1)
    e := e.push m; top := max top m
  return top

/-- `n` points in columns `1 … n`, heights a shuffle of some of `1 … h`. Kinds: 0 random, 1 mostly increasing, 2 increasing blocks. -/
def points (kind n h s : ℕ) : List Point :=
  let ys := (List.range n).map fun i => match kind with
    | 0 => (rnd (s + 31 * i), i)
    | 1 => (i * 1000 + rnd (s + 31 * i) % 3500, i)
    | _ => ((n / 4 + 1 - i / 4) * 4 + i % 4, i)
  let order := ys.mergeSort fun a b => decide (a.1 ≤ b.1)
  -- the q-th smallest gets height 1 + q + (gaps)
  let hs := (List.range n).map fun q => 1 + q * h / (max n 1)
  ((order.zip hs).map fun x => ((x.1.2 + 1 : ℕ), (x.2 : ℤ))).map (fun x => ((x.1 : ℤ), x.2)) |>.mergeSort fun a b => decide (a.1 ≤ b.1)

structure Count where
  pairs : ℕ := 0
  high : ℕ := 0
  wide : ℕ := 0
  low : ℕ := 0
  leaf : ℕ := 0
  splits : ℕ := 0
  loss : ℕ := 0
deriving Repr

/-- `none` if all is right for the term list `ts` of `[a, b]`, else what is wrong. -/
def wrong (Z : List Point) (n : ℕ) (B S : ℕ) (a b : ℤ) (ts : List Term) : Option String × Count := Id.run do
  let H := fun i j => (fast Z (0, i) (n, j) : ℤ)
  let mut c : Count := {}
  for t in ts do
    let top := H t.l t.w
    match t.kind with
    | .low => c := { c with low := c.low + 1 }; if 2 * (B * S) ≤ top then return (some "low", c)
    | .high =>
      let loss := top - H t.h t.v
      c := { c with high := c.high + 1, wide := c.wide + (if t.l < t.h && t.v < t.w then 1 else 0), loss := c.loss + (if 0 < loss then 1 else 0) }
      if top < B * S then return (some "high", c)
      if 2 * top < B * loss then return (some "loss", c)
    | .leaf => c := { c with leaf := c.leaf + 1 }
  for i' in List.range (b - a + 1).toNat do for j' in List.range (b - a + 1).toNat do
    let (i, j) := (a + i', a + j')
    if i ≤ j then
      c := { c with pairs := c.pairs + 1 }
      let k := (ts.filter fun t => decide (t.Has i j)).length
      if k = 0 then return (some "not covered", c)
      if 1 < k then return (some "twice", c)
  return (none, c)

def both (r r' : Count) : Count := ⟨r.pairs + r'.pairs, r.high + r'.high, r.wide + r'.wide, r.low + r'.low, r.leaf + r'.leaf, r.splits + r'.splits, r.loss + r'.loss⟩

#eval show IO Unit from do
  let mut tot : Count := {}; let mut runsN := 0; let mut most := 0; let mut maxSteps := 0
  for s in List.range 90 do
    let n := 1 + s * 7 % 28; let h := n + s % 9; let kind := s % 3
    let B := 2 + s % 3; let S := 1 + s / 3 % 3; let P := 1 + s / 2 % 4
    let Z := points kind n h (1000 * s)
    need (decide (Sorted Z) && decide ((Z.map Prod.snd).Nodup) && Z.length == n) "points"
    let (a, b) : ℤ × ℤ := (0, h + 1)
    let R := partS B S P ((b - a).toNat + 1) a b 5 Z
    let es := R.val.1.entries
    let (bad, c) := wrong Z n B S a b (es.map Entry.term)
    need (bad = none) s!"{bad} at {s}"
    tot := both tot { c with splits := R.val.1.splits }
    runsN := runsN + 1
    need (es.map Entry.id == List.range' 5 es.length && R.val.2 == 5 + es.length) "numbers"
    need (es.all fun e => e.pts == band Z e.term.l e.term.w) "points of a term"
    -- depth: 2 ^ k > b - a
    let k := Nat.log 2 (b - a).toNat + 1
    let Q := perNode B n
    need (P * R.val.1.splits ≤ k * n) "splits"
    need ((es.map fun e => e.pts.length).sum ≤ Q * (k + 1) * n) "mass"
    need (es.length ≤ (Q + 1) * R.val.1.splits + 1) "number of terms"
    need (R.cost ≤ (8 * Q + 60 * lg n) * (2 * R.val.1.splits + 1 + (k + 1) * n)) "steps"
    maxSteps := max maxSteps R.cost
    for y in List.range (h + 2) do
      let near := nearS y R.val.1
      need (near.val.length ≤ Q * k + 1 && near.cost ≤ (Q + 2) * k + 1) "near"
      need ((es.filter fun e => decide (e.term.l ≤ (y : ℤ) ∧ (y : ℤ) ≤ e.term.w)).all fun e => (near.val.map Entry.id).contains e.id) "near misses a term"
      let seen := (incidentS y R.val.1).val.map Entry.id
      need (seen == (es.filter fun e => decide (e.term.Sees y)).map Entry.id) "incident"
      most := max most seen.length
      for j in List.range (h + 2) do if y ≤ j then
        need (((findS y j R.val.1).val.map Entry.id) == ((es.filter fun e => decide (e.term.Has y j)).map Entry.id).head?) "find"
  IO.println s!"partition: {runsN} trees, {repr tot}; at most {most} terms see a height; at most {maxSteps} steps"
  need (100 ≤ tot.high && 20 ≤ tot.wide && 20 ≤ tot.loss && 20 ≤ tot.low && 60 ≤ tot.splits) "not exercised"

/-! ### Wrong variants of one node -/

/-- One node: `B`, `S`, points, right or wrong. -/
def node (v B S : ℕ) (Z : List Point) (b : ℤ) : List Term :=
  let c := (0 + b + 1) / 2
  let below := Z.filter fun z => decide (z.2 ≤ if v = 5 then c - 1 else c)
  let above := Z.filter fun z => decide (c < z.2)
  if v = 1 then
    let A' := (binsS B S (1 - c) 0 (below.map fun z => (z.1, 1 - z.2))).val
    let J := (binsS B S c b above).val
    let A := A'.map fun x => (⟨-x.hi, -x.lo, x.low⟩ : Bin)
    (gridS J [⟨.low, -(lastLow (1 - c) A').val, c - 1, c, (lastLow c J).val⟩] A).val
  else if v = 2 then
    let A := ((binsS B S (1 - c) 0 (below.map (turnP 0 0))).val).map fun x => (⟨-x.hi, -x.lo, x.low⟩ : Bin)
    let J := (binsS B S c b above).val
    (A.flatMap fun s => J.map fun e => ⟨.high, s.lo, s.hi, e.lo, e.hi⟩)
  else if v = 3 then (crossS 1000 S 0 c b below above).val.flatMap fun t => [{ t with kind := if (B * S : ℤ) ≤ fast Z (0, t.l) (100, t.w) then .high else .low }]
  else if v = 4 then ((crossS B (2 * S) 0 c b below above).val).map fun t => { t with kind := if (B * S : ℤ) ≤ fast Z (0, t.l) (100, t.w) then .high else .low }
  else (crossS B S 0 c b below above).val

/-- What is wrong at one node (pairs that cross the divider only). -/
def wrongNode (Z : List Point) (n B S : ℕ) (b : ℤ) (ts : List Term) : Option String :=
  let c := (0 + b + 1) / 2
  let (r, _) := wrong Z n B S 0 b (ts ++ [⟨.leaf, 0, c - 1, 0, c - 1⟩, ⟨.leaf, c, b, c, b⟩])
  r

#eval show IO Unit from do
  let mut found : Array (List String) := #[[], [], [], [], [], []]
  for s in List.range 150 do
    let n := 6 + s % 20; let kind := s % 3
    let Z := points kind n n (77 * s)
    for v in List.range 6 do
      let (B, S) := (2 + s % 3, 1 + s / 3 % 2)
      match wrongNode Z n B S n (node v B S Z n) with
      | none => pure ()
      | some e => found := found.modify v (e :: ·)
  for v in List.range 6 do IO.println s!"variant {v}: wrong in {(found.getD v []).length} of 150: {(found.getD v []).eraseDups}"
  need (found[0]!.isEmpty && found[5]!.isEmpty && (List.range 4).all fun v => 5 ≤ (found.getD (v + 1) []).length) "variants"

/-- The walk that goes left at the divider. -/
def nearLeft (y : ℤ) : Part → List Entry
  | .leaf e => [e]
  | .node c es L R => es ++ if y ≤ c then nearLeft y L else nearLeft y R

#eval show IO Unit from do
  let Z := points 0 20 20 5
  let p := (partS 2 1 1 22 0 21 0 Z).val.1
  let miss := (List.range 22).filter fun y => !(p.entries.filter fun e => decide (e.term.l ≤ y ∧ y ≤ e.term.h)).all fun e => ((nearLeft y p).map Entry.id).contains e.id
  IO.println s!"going left at the divider: {miss.length} of 22 heights miss a term"
  need (1 ≤ miss.length) "nearLeft"

#eval IO.println "BELOW Part OK"
