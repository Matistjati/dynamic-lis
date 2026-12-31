module

public import Tests.Lib.CorridorParts
public import RangeLIS.Corridor.AlgSpec
public meta import Tests.Lib.CorridorParts
public meta import RangeLIS.Corridor.AlgSpec

/-!
# The contracts of `RangeLIS/Corridor/AlgSpec.lean`, checked on real blocks

Every block of an edited tree gets the `View` that it should stand for, and the conclusions of the contracts are evaluated with brute
force on random inputs that satisfy their hypotheses (an input that does not is counted, not used). Covered: `Is` (`Frame`, `LeafIs`,
`NodeIs`), `EditedStmt`, `KidsStmt`, `FactsStmt` (its identities), `SweepGood`, `OldGood`, `CertsGood`, `PathsGood`, `AgreeStmt`,
`ScreenGood`, `OpsGood`, `JobStmt`, `ConvStmt`, `RunsAlgStmt`.
-/

@[expose] public section

namespace Smoke.Corridor

open RangeLIS RangeLIS.Corridor RangeLIS.Corridor.Alg

deriving instance BEq for WavTree
deriving instance BEq for WIdx
deriving instance BEq for WinNode
deriving instance BEq for SwTree
deriving instance BEq for Split

/-- Named counters: how often a check ran, and how often it failed. -/
abbrev Log := List (String × ℕ × ℕ)

def Log.put (L : Log) (s : String) (ok : Bool) : Log :=
  match L with
  | [] => [(s, 1, if ok then 0 else 1)]
  | (t, a, b) :: l => if s = t then (t, a + 1, if ok then b else b + 1) :: l else (t, a, b) :: Log.put l s ok

/-- A counter without a claim. -/
def Log.see (L : Log) (s : String) (b : Bool) : Log := if b then L.put ("(seen) " ++ s) true else L

def nodup (w : Word) : Bool := w.eraseDups.length == w.length
def onGrid (n : ℕ) (w : Word) : Bool := nodup w && w.all fun h => decide (1 ≤ h ∧ h ≤ n)

/-- The length of a longest common sublist. -/
def lcs : Word → Word → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: u, b :: v => if a = b then lcs u v + 1 else max (lcs u (b :: v)) (lcs (a :: u) v)
termination_by u v => u.length + v.length
def frameOk {C : Type} (n : ℕ) (b : Block C) (v : Alg.View) : Bool :=
  ([false, true].all fun rev => b.kerD rev == (kerBuild (Alg.dirW n rev v.old)).val &&
    b.selD rev == (splitBuild (Alg.dirW n rev v.old) (v.next n rev)).val) &&
  b.d == v.d && onGrid n (v.pre ++ v.old ++ v.post) && onGrid n v.new &&
  decide ((v.old.length - lcs v.old v.new) + (v.new.length - lcs v.old v.new) ≤ v.d) && !v.kids.isEmpty

/-- What a block with these words before and behind it should stand for. -/
def viewOf : (j : ℕ) → Blk j → Word → Word → Alg.View
  | 0, b, l, r => ⟨[(b.body.old, b.body.new)], l, r, b.d⟩
  | j + 1, b, l, r => ⟨(show List (Blk j) from b.body).map fun c => (wordOld j c, wordNew j c), l, r, b.d⟩

/-- `Is n j b (viewOf j b l r)`. -/
def isOk (n : ℕ) : (j : ℕ) → Blk j → Word → Word → Bool
  | 0, b, l, r =>
    let v := viewOf 0 b l r
    let w := b.body.old; let w' := b.body.new
    frameOk n b v && (w == [] || w' == [] || (v.d == 0 && w == w')) &&
      [false, true].all fun rev => liveD b rev == (kerBuild (Alg.dirW n rev v.new)).val
  | j + 1, b, l, r =>
    let kids := (show List (Blk j) from b.body)
    frameOk n b (viewOf (j + 1) b l r) && ((kids.map Block.d).sum == b.d) &&
      kids.zipIdx.all fun (c, i) => isOk n j c ((kids.take i).flatMap (wordOld j)) ((kids.drop (i + 1)).flatMap (wordOld j))

/-- The tables of a view in a direction. -/
structure Tabs where
  C₀ : Array (Array ℤ)
  C : Array (Array ℤ)
  W : Array (Array ℤ)
  A₀ : Array (Array (Array ℤ))
  A : Array (Array (Array ℤ))
  P₀ : Array (Array (Array ℤ))
  P : Array (Array (Array ℤ))
def tabsOf (n : ℕ) (v : Alg.View) (rev : Bool) : Tabs :=
  let ks := v.dirKids n rev
  let pre := fun (f : Word × Word → Word) => ((List.range (v.k + 1)).map fun t => tab n ((ks.take t).flatMap f)).toArray
  ⟨tab n (Alg.dirW n rev v.old), tab n (Alg.dirW n rev v.new), tab n (v.next n rev),
    (ks.map fun p => tab n p.1).toArray, (ks.map fun p => tab n p.2).toArray, pre Prod.fst, pre Prod.snd⟩
def weight (t : Tabs) (q : Req) (z : ℕ) : ℤ := look t.W z q.y + Alg.runAt q.runs z

/-- Greatest best place. -/
def lastBest (f : ℕ → ℤ) (lo hi : ℕ) : ℕ :=
  let b := (bestOf f lo hi).1
  ((upto lo hi).filter fun s => decide (f s = b)).getLastD 0

/-- The canonical path by brute force, with its score. -/
def canonP (k : ℕ) (C W : ℕ → ℕ → ℤ) (P A : Array (Array (Array ℤ))) (q : Req) (x : ℕ) : List ℕ × ℤ :=
  let e := bestOf (fun z => C x z + (W z q.y + Alg.runAt q.runs z)) (max x q.box.z0) q.box.z1
  let l := (List.range k).foldl (fun (l : List ℕ) i =>
    let t := k - 1 - i
    if t = 0 then x :: l
    else lastBest (fun s => look (P.getD t #[]) x s + look (A.getD t #[]) s (l.headD 0)) x (l.headD 0) :: l) [e.2.1]
  (l, e.1)
def nowP (k : ℕ) (t : Tabs) (q : Req) (x : ℕ) := canonP k (look t.C) (look t.W) t.P t.A q x
def oldP (k : ℕ) (t : Tabs) (q : Req) (x : ℕ) := canonP k (look t.C₀) (look t.W) t.P₀ t.A₀ q x
def Path.is (p : Path) (r : List ℕ × ℤ) : Bool := p.bd == r.1 && p.score == r.2

/-- `Flat`. -/
def flatOk (k : ℕ) (t : Tabs) (p : List ℕ × List ℕ) : Bool :=
  (List.range k).all fun i =>
    let ds := (upto (bdF p.1 i) (bdF p.2 i)).flatMap fun x => ((upto (bdF p.1 (i + 1)) (bdF p.2 (i + 1))).filter (x ≤ ·)).map fun z =>
      look (t.A.getD i #[]) x z - look (t.A₀.getD i #[]) x z
    ds.all (· == ds.headD 0)

/-- Random asks, ordered by `Ask.Le`: a few starts in every box; `single`: also two pairs of heights in place of a box. -/
def rndAsks (S : Split) (s n m : ℕ) (pairs : Bool) : List (Req × ℕ × ℕ × Bool) × List (Ask × Ask) × ℕ :=
  let (qs, s) := rndReqs s n m
  let (us, s) := draws s (3 * m) 0 1000000
  let l := qs.zipIdx.map fun (q, i) =>
    let w := q.box.x1 + 1 - q.box.x0
    let a := q.box.x0 + us.getD (3 * i) 0 % w; let b := q.box.x0 + us.getD (3 * i + 1) 0 % w
    (q, min a b, max a b, pairs && us.getD (3 * i + 2) 0 % 3 == 0)
  (l, l.map fun (q, a, b, sg) =>
    if sg then (⟨pairJob q.box.x0 q.box.z0, q.box.x0⟩, ⟨pairJob q.box.x1 q.box.z1, q.box.x1⟩)
    else let J := (mkJob S q).val; (⟨J, a⟩, ⟨J, b⟩), s)

/-- The checks of a level at one block in one direction. -/
def lvlChecks {C : Type} (n j : ℕ) (V : Lvl C) (b : Block C) (v : Alg.View) (rev : Bool) (s : ℕ) (L : Log) : Log × ℕ := Id.run do
  let mut L := L
  let t := tabsOf n v rev
  let k := v.k
  -- FactsStmt: the compositions of all children; no edits, no change
  L := L.put "Facts: P k = C, P₀ k = C₀" (t.P.getD k #[] == t.C && t.P₀.getD k #[] == t.C₀)
  if v.d = 0 then L := L.put "Facts: d = 0" (t.C == t.C₀)
  let (_, as, s) := rndAsks (b.selD rev) (rng s) n (draw s 1 6) true
  let flat := as.flatMap fun a => [a.1, a.2]
  let can := flat.map fun a => nowP k t a.job.toReq a.x
  -- AgreeStmt, PathsGood, OldGood
  let ps := (panes V b rev flat).val
  let pv := (paths V b rev flat).val
  L := L.put "PathsGood" (pv.length == flat.length && (pv.zip can).all fun (p, c) => Path.is p c)
  L := L.put "OldGood" (flat.all fun a => Path.is (V.old b rev a).val (oldP k t a.job.toReq a.x))
  L := L.put "Agree: panes" (ps.length == as.length && (as.zip ps).all fun (a, p) =>
    Path.is p.now0 (nowP k t a.1.job.toReq a.1.x) && Path.is p.now1 (nowP k t a.2.job.toReq a.2.x) &&
    Path.is p.old0 (oldP k t a.1.job.toReq a.1.x) && Path.is p.old1 (oldP k t a.2.job.toReq a.2.x))
  let ag := (agree V b rev ps).val
  L := L.put "Agree: length" (ag.length == ps.length)
  for (p, o) in ps.zip ag do
    if let some c := o then
      L := L.put "Agree: some c" (flatOk k t (p.now0.bd, p.now1.bd) && flatOk k t (p.old0.bd, p.old1.bd) &&
        p.now0.score - p.old0.score == c && p.now1.score - p.old1.score == c)
      L := L.see "agree with c ≠ 0" (c != 0)
    else L := L.see "agree: none" true
  -- SweepGood: midpoints with any neighbours among the asks before and behind, if the rows are ordered
  let arr := (flat.zip can).toArray
  let (us, s) := draws s (3 * arr.size) 0 1000000
  let mut ms : List (Mid × (List ℕ × ℤ)) := []
  for i in List.range arr.size do
    if us.getD (3 * i) 0 % 3 = 0 then
      let bdOf := fun (h : ℕ) => (arr.getD h (default, [], 0)).2.1
      let near := us.getD (3 * i) 0 % 4 ≠ 0
      let l := if near then i else us.getD (3 * i + 1) 0 % (i + 1)
      let r := if near then i + 1 else i + 1 + us.getD (3 * i + 2) 0 % (arr.size - i)
      let (a, c) := arr.getD i (default, [], 0)
      let m : Mid := ⟨a, if l = 0 then none else some (bdOf (l - 1)), if r < arr.size then some (bdOf r) else none⟩
      -- the hypothesis on neighbouring rows
      let ok := match ms.head? with
        | none => true
        | some (m', _) => (upto 0 k).all fun u => decide (m'.hi n u ≤ m.lo v u)
      L := L.see "sweep: midpoint left out (rows not ordered)" (!ok)
      if ok then ms := (m, c) :: ms
  let mr := ms.reverse
  let sw := (V.sweep b rev (mr.map Prod.fst)).val
  L := L.put "SweepGood" (sw.length == mr.length && (sw.zip mr).all fun (p, _, c) => Path.is p c)
  L := L.see "sweep: several midpoints" (decide (2 ≤ mr.length))
  L := L.see "sweep: a midpoint with two neighbours" (mr.any fun (m, _) => m.lb.isSome && m.rb.isSome)
  -- CertsGood: ordered pairs of arbitrary nondecreasing paths
  let c := draw (rng s) 1 4
  let mut s := rng s; let mut raw : List (Array ℕ) := []
  for _ in List.range (2 * c) do
    let (h, s') := draws s (k + 1) 0 n
    raw := (h.mergeSort fun a b => decide (a ≤ b)).toArray :: raw; s := s'
  let cols := (List.range (k + 1)).map fun u => ((raw.map (·.getD u 0)).mergeSort fun a b => decide (a ≤ b)).toArray
  -- half of the time one path is close to the other
  let row := fun (i : ℕ) => cols.map (·.getD i 0)
  let prs := (List.range c).map fun i => (row (2 * i), if (s / 65536 + i) % 2 = 0 then row (2 * i + 1) else row (2 * i))
  let cs := (V.certs b rev prs).val
  L := L.put "CertsGood: length" (cs.length == c)
  for (p, o) in prs.zip cs do
    if o then L := L.put "CertsGood: true" (flatOk k t p) else L := L.see "certs: false" true
    L := L.see "certs: true on a block with edits" (o && v.d != 0)
  return (L, s)

/-- `JobStmt`, `ConvStmt`, `RunsAlgStmt` for the words of a block. -/
def jobChecks (n : ℕ) (u w : Word) (s : ℕ) (L : Log) : Log × ℕ := Id.run do
  let mut L := L
  let U := tab n u; let W := tab n w
  let S := (splitBuild u w).val
  let (qs, s) := rndReqs (rng s) n 2
  let mut s := s
  for q in qs do
    let J := (mkJob S q).val
    let g := fun x z => look U x z + (look W z q.y + Alg.runAt q.runs z)
    for x in upto q.box.x0 q.box.x1 do
      let (h, s') := draws s 4 0 n; s := s'
      let lo := h.getD 0 0; let hi := h.getD 1 0
      let l' := max (max x lo) q.box.z0; let h' := min hi q.box.z1
      let e := bestOf (g x) l' h'
      L := L.put "Job.best" (match (J.best S x lo hi).val with
        | none => decide (h' < l')
        | some p => decide (l' ≤ h' ∧ p = (e.1, e.2.1)))
      L := L.see "Job.best on an empty interval" (decide (h' < l'))
      let e := bestOf (g x) (max x q.box.z0) q.box.z1
      L := L.put "Job.top" ((J.top S x).val == (e.1, e.2.1))
      let r := (J.sel.pick x).val
      L := L.put "Sel.pick" (decide (r.lo ≤ e.2.1 ∧ e.2.1 ≤ r.hi) && q.runs.any fun r' => decide (r'.lo = r.lo ∧ r'.hi = r.hi ∧ r'.val = r.val))
      -- choose, over runs in the other order
      let lo := draw (rng s) (max x q.box.z0) q.box.z1; s := rng s
      let hi := draw (rng s) lo q.box.z1; s := rng s
      let (ds, s'') := draws s (hi + 1 - lo) 0 4; s := s''
      let rs := (joinRuns (((upto lo hi).zip ds).map fun (z, d) => (⟨z, z, (d : ℤ) - 2⟩ : Run))).val
      let e := bestOf (fun z => g x z + Alg.runAt rs z) lo hi
      L := L.put "choose" ((choose S ⟨J, x⟩ rs.reverse).val == some (e.1, e.2.1))
    let cv := (J.convert S).val
    L := L.put "Conv" (cv.flatMap (fun r => upto r.lo r.hi) == upto q.box.x0 q.box.x1 &&
      (upto q.box.x0 q.box.x1).all fun x => Alg.runAt cv x ==
        (bestOf (g x) (max x q.box.z0) q.box.z1).1 - (bestOf (fun z => look U x z + look W z q.y) x q.y).1)
    L := L.see "Conv: several runs" (decide (2 ≤ cv.length))
  -- runs
  let (us, s') := draws s 12 0 3; s := s'
  let up := us.foldl (fun (l : List ℕ) d => (l.headD 0 + d / 2) :: l) []
  for (f, down) in [(up.reverse, false), (up, true)] do
    let a := f.toArray
    let rs := (monoRuns (fun i => pure ((a.getD i 0 : ℕ) : ℤ)) 12 3 12).val
    L := L.put "monoRuns" (rs.flatMap (fun r => upto r.lo r.hi) == upto 3 11 && (upto 3 11).all fun x => Alg.runAt rs x == ((a.getD x 0 : ℕ) : ℤ))
    L := L.see "monoRuns: decreasing" (down && decide (2 ≤ rs.length))
  return (L, s)
/-- `KidsStmt` at a node: the children of a direction, seen from the opposite direction. -/
def kidsOk (n j : ℕ) (b : Blk (j + 1)) (l r : Word) : Bool :=
  let v := viewOf (j + 1) b l r
  let kids := (show List (Blk j) from b.body)
  let us := kids.zipIdx.map fun (c, i) => viewOf j c ((kids.take i).flatMap (wordOld j)) ((kids.drop (i + 1)).flatMap (wordOld j))
  [false, true].all fun rev =>
    let t := tabsOf n v rev
    let ks := (kidsD (show Node (Blk j) from b) rev).val
    let ud := if rev then us.reverse else us
    ks.length == v.k && (ks.zip ud).zipIdx.all fun (((c, u), i) : (Blk j × Alg.View) × ℕ) =>
      let o := tabsOf n u (!rev)
      let e := tabsOf n u rev
      wordNew j c == u.new && decide (u.d ≤ v.d) && e.C == t.A.getD i #[] && e.C₀ == t.A₀.getD i #[] &&
      (upto 0 n).all fun x => (upto 0 n).all fun z => look o.C (n - z) (n - x) == look (t.A.getD i #[]) x z &&
        look o.C₀ (n - z) (n - x) == look (t.A₀.getD i #[]) x z && look o.W (n - z) (n - x) == look (t.P₀.getD i #[]) x z
/-- All blocks of a tree, in both directions; blocks without edits are taken one time in six. -/
def contractWalk (n : ℕ) : (j : ℕ) → Blk j → Word → Word → ℕ → Log → Log × ℕ
  | 0, b, l, r, s, L => Id.run do
    let mut L := L; let mut s := rng s
    if b.d ≠ 0 ∨ s / 65536 % 6 = 0 then
      for rev in [false, true] do
        let (L', s') := lvlChecks n 0 (lvlLeaf n) b (viewOf 0 b l r) rev s (L.map fun (a, c) => (a, c))
        L := L'; s := s'
    return (L, s)
  | j + 1, b, l, r, s, L => Id.run do
    let mut L := L; let mut s := rng s
    let v := viewOf (j + 1) b l r
    if b.d ≠ 0 ∨ s / 65536 % 6 = 0 then
      L := L.put "KidsStmt" (kidsOk n j b l r)
      for rev in [false, true] do
        let (L', s') := lvlChecks n (j + 1) (lvlNode (ops n j) n) b v rev s L
        let (L'', s'') := jobChecks n (Alg.dirW n rev v.old) (v.next n rev) s' L'
        L := L''; s := s''
    let kids := (show List (Blk j) from b.body)
    for (c, i) in kids.zipIdx do
      let (L', s') := contractWalk n j c ((kids.take i).flatMap (wordOld j)) ((kids.drop (i + 1)).flatMap (wordOld j)) s L
      L := L'; s := s'
    return (L, s)
/-- `rounds` random arrays. `deep`: also the levels, not only `Is` and `EditedStmt`. -/
def contractRun (seed rounds lo hi K : ℕ) (deep : Bool) : Log := Id.run do
  let mut L : Log := []; let mut s := seed
  for _ in [0:rounds] do
    s := rng s; let n := draw s lo hi
    s := rng s; let V := draw s 1 (n + 1)
    let (a, s1) := rndArr s n V
    let (ch, s2) := if n = 0 then ([], s1) else rndChg s1 n V (s1 / 65536 % 5)
    s := s2
    let S := (buildK K a).val
    let b := (edited S ch).val
    L := L.put "Edited: grid" (S.n == a.length)
    L := L.put "Is" (isOk n (S.j + 1) b [] [])
    L := L.put "Edited: wordNew = wordOf" (wordNew (S.j + 1) b == wordOf (opsApply a ch))
    L := L.put "Edited: wordOld = wordOf" (wordOld (S.j + 1) b == wordOf a)
    L := L.put "Edited: d ≤ 2 |ch|" (decide (b.d ≤ 2 * ch.length))
    L := L.see "two or more points in one gap" (gapMany (S.j + 1) b)
    L := L.see "an empty cell in the array" (a.any Option.isNone)
    if deep then
      let (L', s') := contractWalk n (S.j + 1) b [] [] s L
      L := L'; s := s'
  return L
where
  gapMany : (j : ℕ) → Blk j → Bool
    | 0, b => decide (2 ≤ b.body.new.length)
    | j + 1, b => (show List (Blk j) from b.body).any (gapMany j)
def Log.report (L : Log) : List String :=
  L.map fun (s, a, b) => if b = 0 then s!"  {s}: {a}" else s!"  FALSE {s}: {b} of {a}"
def Log.bad (L : Log) : ℕ := (L.map fun t => t.2.2).sum

end Smoke.Corridor
