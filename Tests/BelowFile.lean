module

public import RangeLIS.BelowHalf.Transcript
public import RangeLIS.BelowHalf.FileRun
public meta import RangeLIS.BelowHalf.Transcript
public meta import RangeLIS.BelowHalf.FileRun

/-!
# Tests of the statements of `BelowHalf`, parts 1 and 2, against brute force

1. **Small arrays, all of them**: `n ≤ 4`, values in `{0, 1, 2}`, every single assignment. The file, legality, clear before fill, the states between
   the phases, every query, the bounds for phases and steps.
2. **Longer runs**: random and one-sided assignments, `n` up to 300, few and many values; the bounds in every prefix.
3. **The grid**: `score_eq_T` for all thresholds, odd ones included, on files with gaps; reflection; boxes; strips; one phase, with vertices on the
   point that comes or goes.
4. **Services**: policies that look at the answers and stop, against `ideal`.
5. **Wrong variants**, each of which must be noticed: equal values in increasing order of their indices; a query that ends one row too early; points
   filled before others are cleared; the box property without the order of its corners; a service that counts nondecreasing sequences;
   one that forgets every fifth assignment.
Counters are printed, and a test fails if what it is about did not occur.
-/

@[expose] public section

open RangeLIS RangeLIS.BelowHalf RangeLIS.Gap WaveLIS

def rnd (s : ℕ) : ℕ := ((s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64) / 4096

def dp (strict : Bool) (l : List ℤ) : ℕ := Id.run do
  let c := l.toArray; let mut e : Array ℕ := #[]; let mut top := 0
  for i in [0:c.size] do
    let mut m := 1
    for j in [0:i] do if (if strict then decide (c.getD j 0 < c.getD i 0) else decide (c.getD j 0 ≤ c.getD i 0)) then m := max m (e.getD j 0 + 1)
    e := e.push m; top := max top m
  return top

def want (A : List ℤ) (l r : ℕ) : ℕ := if l ≤ r then dp true ((A.take (r + 1)).drop l) else 0

/-- `score` by dynamic programming. -/
def fast (Z : List Point) (u v : Point) : ℕ := dp true ((Z.filter (interior u v)).map Prod.snd)

def arrays (vals : List ℤ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (arrays vals n).flatMap fun A => vals.map (· :: A)

def potOf (F : File) : ℕ := 2 * F.gap.s * Gap.pot F.gap.s F.gap.H F.gap.lay

def need (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError msg

/-! ### 1. All small arrays -/

/-- `true` if `f` is right for `A` in all queries; `cut` is subtracted from the last row. -/
def answers (brute : Bool) (A : List ℤ) (f : Slots) (cut : ℤ) : Bool :=
  (List.range (A.length + 1)).all fun l => (List.range A.length).all fun r =>
    if brute then (rangeLis (A.map some) l r : ℤ) == score (gridOf f) (0, 2 * l) (wide f, 2 * r + 2 - cut)
    else want A l r == fast (gridOf f) (0, 2 * l) (wide f, 2 * r + 2 - cut)

def states (f : Slots) (zs : List Phase) : List Slots := (List.range (zs.length + 1)).map fun i => after f (zs.take i)

#eval show IO Unit from do
  let mut cases := 0; let mut moved := 0; let mut phases := 0; let mut most := 0; let mut cutBad := 0; let mut swapBad := 0
  for n in [1, 2, 3, 4] do
    for A in arrays [0, 1, 2] n do
      let F := (buildS A).val
      need (decide (Holds A F.slots) && F.slots.length == slotN n && potOf F == 0) "build"
      need ((buildS A).cost ≤ 50 * (n + 1) * PivotAlg.lg n && F.cells ≤ 29 * (n + 1)) "build cost"
      need (answers true A F.slots 0) "answers"
      if !answers true A F.slots 1 then cutBad := cutBad + 1
      for p in List.range n do
        for v in [0, 1, 2] do
          let R := assignS F p v
          let F' := R.val.1; let zs := R.val.2; let A' := A.set p v
          cases := cases + 1; phases := phases + zs.length; most := max most zs.length
          if zs.length > 2 then moved := moved + 1
          need (decide (Holds A' F'.slots)) "holds"
          need (decide (Legal n F.slots zs)) "legal"
          need (after F.slots zs == F'.slots) "after"
          need ((states F.slots zs).all fun f => decide (Proper n f)) "proper"
          need (zs.length ≤ 4 * n && zs.length + 2 * potOf F' ≤ 2 * potOf F + 20 * PivotAlg.lg n ^ 2) "phases"
          need (R.cost + 22 * potOf F' ≤ 22 * potOf F + 240 * PivotAlg.lg n ^ 2) "cost"
          need (answers (n ≤ 3) A' F'.slots 0) "answers after"
          let bad := zs.filter Phase.fill ++ zs.filter fun z => !z.fill
          if !decide (Legal n F.slots bad) then swapBad := swapBad + 1
  IO.println s!"small: {cases} assignments, {phases} phases, at most {most}, {moved} with other indices moving"
  IO.println s!"wrong variants: last row cut {cutBad} arrays wrong, fill before clear illegal {swapBad} times"
  need (1000 ≤ cases && 100 ≤ moved && 1 ≤ cutBad && 1 ≤ swapBad) "not exercised"

/-! ### 2. Longer runs -/

/-- Kinds: 0 anything, 1 always the greatest value so far, 2 always the least, 3 into the middle. -/
def pick (kind n vals s t : ℕ) : ℕ × ℤ :=
  (rnd (s + 13 * t) % n, match kind with | 1 => (1000 + t : ℤ) | 2 => (-1000 - t : ℤ) | 3 => (vals / 2 : ℤ) | _ => (rnd (s + 7 * t + 1) % vals : ℕ))

def long (kind n vals s m : ℕ) : IO (ℕ × ℕ × ℕ × ℕ × ℕ) := do
  let mut A : List ℤ := (List.range n).map fun i => ((rnd (s * 977 + i) % vals : ℕ) : ℤ)
  let f0 := (buildS A).val
  let mut F := f0; let mut sum := 0; let mut cost := 0; let mut most := 0; let mut spreads := 0; let mut mid := 0
  need ((buildS A).cost ≤ 50 * (n + 1) * PivotAlg.lg n) "build cost"
  let mut M := F.own
  for t in [0:m] do
    let (p, v) := pick kind n vals s t
    let R := assignS F p v
    let zs := R.val.2
    if n ≤ 40 then need (decide (Legal n F.slots zs)) "legal"
    for z in zs do M := (mirS M z).val
    need (M == R.val.1.own) "mirror"
    need (zs.length ≤ 4 * n) "absolute"
    need (zs.length + 2 * potOf R.val.1 ≤ 2 * potOf F + 20 * PivotAlg.lg n ^ 2) "phases"
    need (R.cost + 22 * potOf R.val.1 ≤ 22 * potOf F + 240 * PivotAlg.lg n ^ 2) "cost"
    if zs.length > 2 * slotS n then spreads := spreads + 1
    if zs.any (fun z => z.fill) && (zs.dropWhile fun z => !z.fill).any (fun z => !z.fill) then mid := mid + 1
    A := A.set p v; F := R.val.1; sum := sum + zs.length; cost := cost + R.cost; most := max most zs.length
    need (decide (Holds A F.slots)) "holds"
    need (sum ≤ (t + 1) * (20 * PivotAlg.lg n ^ 2) && cost ≤ (t + 1) * (240 * PivotAlg.lg n ^ 2)) "prefix"
  need (F.cells ≤ 29 * (n + 1)) "cells"
  need ((pointsS M M.size []).val == gridOf F.slots && (pointsS M M.size []).cost == M.size + 1) "points"
  if n ≤ 40 then need (answers false A F.slots 0) "answers"
  return (sum, cost, most, spreads, mid)

#eval show IO Unit from do
  let mut total := 0
  for (n, vals, m) in [(1, 3, 30), (2, 2, 60), (7, 3, 150), (40, 5, 150), (40, 1000, 150), (300, 1000, 300)] do
    for kind in [0, 1, 2, 3] do
      let (sum, cost, most, spreads, mid) ← long kind n vals (n + kind) m
      total := total + spreads
      IO.println s!"n {n}, {vals} values, kind {kind}: {m} assignments, {sum} phases, at most {most}, {spreads} large, {cost} steps"
      need (n ≤ 2 || kind = 1 || 1 ≤ mid) "both rewrites change something"
  need (10 ≤ total) "no large rewrite"

/-- Equal values in increasing order of their indices: the wrong order of the file. -/
def wrongOrder (A : List ℤ) : Slots :=
  (((List.range A.length).map fun p => (A.getD p 0, p)).mergeSort (fun x y => decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)))).map fun x => some x.2

#eval show IO Unit from do
  let all := [1, 2, 3, 4].flatMap (arrays [0, 1])
  let bad := all.filter fun A => !answers true A (wrongOrder A) 0
  let held := all.filter fun A => decide (Holds A (wrongOrder A))
  IO.println s!"wrong order of equal values: {bad.length} of {all.length} arrays have a wrong answer; `Holds` accepts {held.length}, those without equal values"
  need (held.length = 4 && 1 ≤ bad.length && bad.all fun A => !decide (Holds A (wrongOrder A))) "wrong order"

/-! ### 3. The grid -/

/-- A proper file with gaps: `n` indices in `S` slots. -/
def randomSlots (n S s : ℕ) : Slots :=
  (List.range n).foldl (fun f p => if rnd (s + 5 * p) % 4 = 0 then f else
    let k := rnd (s + 11 * p + 3) % S
    if f[k]? = some none then f.set k (some p) else f) (List.replicate S none)

#eval show IO Unit from do
  let mut c := 0; let mut odd := 0; let mut pos := 0
  for s in List.range 4 do
    let S := 6; let n := 5
    let f := randomSlots n S (100 * s)
    need (decide (Proper n f)) "proper"
    let Z := gridOf f
    need (turn 12 10 (turn 12 10 Z) == Z) "turn twice"
    for a in List.range (2 * S + 1) do for b in List.range (2 * S + 2) do for i in List.range (2 * n + 1) do for j in List.range (2 * n + 2) do
      let x := score Z (a, i) (b, j)
      c := c + 1
      if a % 2 = 1 && i % 2 = 1 then odd := odd + 1
      if 0 < x then pos := pos + 1
      need (x == Corridor.T (wordIn ((f.take (b / 2)).drop (a / 2))) (i / 2) (j / 2)) "score_eq_T"
      need (x == score (turn 12 10 Z) (turnV 12 10 (b, j)) (turnV 12 10 (a, i))) "score_turn"
  IO.println s!"grid: {c} pairs, {odd} odd, {pos} with a chain"
  need (1000 ≤ pos && 1000 ≤ odd) "grid"

def corner (s X Y : ℕ) : Point := ((rnd s % (X + 1) : ℕ), (rnd (s + 1) % (Y + 1) : ℕ))

instance (a b : Point) : Decidable (NW a b) := inferInstanceAs (Decidable (_ ∧ _))

def nw (a b : Point) : Bool := decide (NW a b)

#eval show IO Unit from do
  let mut hits := 0; let mut boxes := 0; let mut on := 0; let mut boxed := 0
  for s in List.range 60 do
    let S := 5; let n := 5
    let f := randomSlots n S (1000 * s + 7)
    let cand := (List.range S).flatMap fun k => (List.range n).flatMap fun p => [(⟨k, p, true⟩ : Phase), ⟨k, p, false⟩]
    for z in cand.filter fun z => decide (z.Ok n f) do
      let lo := gridOf (Phase.low f z); let hi := gridOf (Phase.high f z)
      need (decide (Proper n (Phase.act f z)) && hi.contains z.head && lo == hi.erase z.head) "gridOf_low"
      -- vertices near the point, so that many of them lie in its row or column
      let vs := (List.range 7).flatMap fun a => (List.range 7).map fun b => (z.head.1 - 3 + a, z.head.2 - 3 + b)
      let pairs := (vs.flatMap fun u => vs.map fun v => (u, v)).filter fun w => decide (w.1.1 ≤ w.2.1 ∧ w.1.2 ≤ w.2.2) && rnd (s + (w.1.1 * 31 + w.1.2 * 17 + w.2.1 * 7 + w.2.2).toNat) % 40 = 0
      let changed := pairs.filter fun w => fast lo w.1 w.2 < fast hi w.1 w.2
      need (pairs.all fun w => fast lo w.1 w.2 ≤ fast hi w.1 w.2 && fast hi w.1 w.2 ≤ fast lo w.1 w.2 + 1) "unit"
      need (changed.all fun w => interior w.1 w.2 z.head) "inside"
      hits := hits + changed.length
      for x in changed.take 6 do for y in changed.take 6 do
        for w in pairs do
          if nw x.1 w.1 && nw w.1 y.1 && nw x.2 w.2 && nw w.2 y.2 then
            boxes := boxes + 1
            if w.1.1 = z.head.1 - 1 || w.1.2 = z.head.2 - 1 then on := on + 1
            need (changed.contains w) "box"
    for t in List.range 30 do
      let Z := gridOf f; let g (k : ℕ) := corner (7 * (30 * s + t) + 2 * k) 10 10
      let (u, v, p, q) := (g 0, g 1, g 2, g 3)
      if decide (u ≤ p ∧ q ≤ v) then
        boxed := boxed + 1
        need (score (boxOf u v Z) p q == score Z p q) "box score"
      let (a, b) := (min p.1 q.1, max p.1 q.1)
      for i in List.range 10 do for j in List.range 10 do
        need (strip Z a b (i + 1) j ≤ strip Z a b i j && strip Z a b i j ≤ strip Z a b (i + 1) j + 1) "start"
        need (strip Z a b i j ≤ strip Z a b i (j + 1) && strip Z a b i (j + 1) ≤ strip Z a b i j + 1) "end"
        if i ≤ j then
          let c := (a + b) / 2
          let best := ((List.range (j - i + 1)).map fun d => strip Z a c i (i + d) + strip Z c b (i + d) j).foldl max 0
          need (best == strip Z a b i j) "join"
          if i + 1 ≤ j then need (strip Z a b i (j + 1) + strip Z a b (i + 1) j ≤ strip Z a b i j + strip Z a b (i + 1) (j + 1)) "monge"
  IO.println s!"phases: {hits} changed pairs, {boxes} between two changed ones, {on} next to the point, {boxed} boxes"
  need (1000 ≤ hits && 1000 ≤ boxes && 100 ≤ on && 50 ≤ boxed) "phases"
  -- the wrong variant: sources ordered by `≤` and not by `NW`; the middle one of three does not change although the others do
  let f : Slots := [some 2, some 0, some 1]
  let z : Phase := ⟨2, 1, false⟩
  need (decide (z.Ok 3 f ∧ z.Hits f (0, 0) (6, 6) ∧ ¬ z.Hits f (0, 2) (6, 6) ∧ z.Hits f (2, 2) (6, 6))) "box property without order"

/-! ### 4. Services -/

/-- The sorted file, with every query answered by looking at the whole grid (its steps are only a mark). -/
def slow (strict : Bool) (skip : ℕ) : Service Unit where
  State := File × ℕ
  start _ A := do let F ← buildS A; return (F, 0)
  assign σ p v := do
    if (σ.2 + 1) % skip = 0 then return (σ.1, σ.2 + 1)
    let R ← assignS σ.1 p v
    return (R.1, σ.2 + 1)
  ask σ l r := do
    Steps.tick
    let Z := (gridOf σ.1.slots).filter (interior (0, 2 * l) (wide σ.1.slots, 2 * r + 2))
    return if strict then dp true (Z.map Prod.snd) else dp false (((List.range (r + 1)).drop l).map fun p => σ.1.keys.getD p 0)

/-- A policy that depends on what it has seen, and stops when the sum of the last answers is 7 modulo 11. -/
def policy (n s : ℕ) : Policy := fun seen =>
  let code := seen.foldl (fun c r => match r with | .ack => (3 * c + 1) % 1009 | .len k => (3 * c + 5 + 7 * k) % 1009) s
  if 10 < seen.length && code % 11 = 7 then none
  else if code % 3 = 0 then some (.ask (rnd code % (n + 1)) (rnd (code + 1) % n))
  else some (.assign (rnd (code + 2) % n) (rnd (code + 3) % 4 : ℕ))

#eval show IO Unit from do
  let mut ok := 0; let mut stop := 0; let mut asks := 0; let mut b1 := 0; let mut b2 := 0; let mut diverge := 0
  for s in List.range 60 do
    let n := 1 + s % 7
    let A : List ℤ := (List.range n).map fun i => ((rnd (s + 50 * i) % 4 : ℕ) : ℤ)
    let L := (slow true 1000).play () A (policy n s) 40
    if Exact A (policy n s) 40 L then ok := ok + 1
    if L.length < 40 then stop := stop + 1
    asks := asks + (askSteps L).length
    need ((slow true 1000).play () A (policy n s) 9 == L.take 9) "run_take"
    need (L == (slow true 1000).runOn ((slow true 1000).start () A).val ((ideal (policy n s) 40 A []).map Prod.fst)) "coupling"
    need (idealOn A ((ideal (policy n s) 40 A []).map Prod.fst) == ideal (policy n s) 40 A []) "idealOn"
    need ((List.range 41).all fun i => numUpd (L.take i) + (askSteps (L.take i)).length == (L.take i).length) "accounts"
    need ((List.range 41).all fun i => updSteps (L.take i) ≤ numUpd (L.take i) * (240 * PivotAlg.lg n ^ 2)) "potential"
    let L1 := (slow false 1000).play () A (policy n s) 40
    let L2 := (slow true 5).play () A (policy n s) 40
    if !decide (Exact A (policy n s) 40 L1) then b1 := b1 + 1
    if !decide (Exact A (policy n s) 40 L2) then b2 := b2 + 1
    if L1.map Event.req != L.map Event.req then diverge := diverge + 1
  IO.println s!"services: {ok} of 60 runs exact, {stop} stopped early, {asks} queries; wrong ones noticed: nondecreasing {b1}, lost assignment {b2}; other requests after a wrong answer {diverge}"
  need (ok = 60 && 10 ≤ stop && 100 ≤ asks && 10 ≤ b1 && 5 ≤ b2 && 1 ≤ diverge) "services"

#eval IO.println "BELOW File OK"
