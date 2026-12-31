module

public import Tests.Lib.CorridorUtil
public meta import Tests.Lib.CorridorUtil

/-!
# Tests of the procedures of single blocks of the corridor algorithm, against brute force

For a block with the words `w₀` (snapshot) and `w` (present), and the snapshot word `s` of the blocks that follow it, all in one
direction: `C₀, C, B` are their transfers. Random ordered boxes with random weights. Checked:
* `screen`: a certified value is the value of `C − C₀` on every pair of the box; at most `a_j d` boxes are undecided
  (`a₀ = 2`, `a_{j+1} = 4 a_j + 4`);
* `points`: the best score and the least best end; `join` likewise for the snapshot;
* `profiles`: the runs cover the starts, neighbours differ, and every value is right;
* the paths of `panes`: the least best end, then the greatest best predecessor at every boundary, for the present and the snapshot.
-/

@[expose] public section

namespace Smoke.Corridor

open RangeLIS RangeLIS.Corridor RangeLIS.Corridor.Alg

/-- What happened. -/
structure Tally where
  blocks : ℕ := 0
  boxes : ℕ := 0
  none : ℕ := 0
  noneConst : ℕ := 0
  apart : ℕ := 0
  cornerNo : ℕ := 0
  runsIn : ℕ := 0
  runsOut : ℕ := 0
  tieEnd : ℕ := 0
  tiePred : ℕ := 0
  overD : ℕ := 0
  badScreen : ℕ := 0
  badPoint : ℕ := 0
  badProf : ℕ := 0
  badPath : ℕ := 0
  badJoin : ℕ := 0

def Tally.bad (t : Tally) : ℕ := t.badScreen + t.badPoint + t.badProf + t.badPath + t.badJoin

def Tally.str (t : Tally) : String :=
  s!"{t.blocks} blocks, {t.boxes} boxes; undecided {t.none} (constant after all {t.noneConst}); corridors apart {t.apart}, rejected by the " ++
  s!"corner stage {t.cornerNo}; requests with several runs {t.runsIn}, answers with several runs {t.runsOut}; ties at the end {t.tieEnd}, " ++
  s!"at a predecessor {t.tiePred}; over the count {t.overD}; WRONG screen {t.badScreen}, points {t.badPoint}, profiles {t.badProf}, " ++
  s!"paths {t.badPath}, join {t.badJoin}"

def Tally.add (a b : Tally) : Tally :=
  ⟨a.blocks + b.blocks, a.boxes + b.boxes, a.none + b.none, a.noneConst + b.noneConst, a.apart + b.apart, a.cornerNo + b.cornerNo,
    a.runsIn + b.runsIn, a.runsOut + b.runsOut, a.tieEnd + b.tieEnd, a.tiePred + b.tiePred, a.overD + b.overD,
    a.badScreen + b.badScreen, a.badPoint + b.badPoint, a.badProf + b.badProf, a.badPath + b.badPath, a.badJoin + b.badJoin⟩

/-- `lo, …, hi`. -/
def upto (lo hi : ℕ) : List ℕ := List.range' lo (hi + 1 - lo)

/-- The best value of `f` on `lo, …, hi`, the least place, and in how many places. -/
def bestOf (f : ℕ → ℤ) (lo hi : ℕ) : ℤ × ℕ × ℕ :=
  (upto lo hi).foldl (fun (m, a, c) z => if c = 0 ∨ m < f z then (f z, z, 1) else if m = f z then (m, a, c + 1) else (m, a, c))
    (0, lo, 0)

def runAt (rs : List Run) (z : ℕ) : ℤ := ((rs.find? fun r => decide (r.lo ≤ z ∧ z ≤ r.hi)).map Run.val).getD 1000

def aOf : ℕ → ℕ
  | 0 => 2
  | j + 1 => 4 * aOf j + 4

/-- `m` random ordered weighted boxes. -/
def rndReqs (s n m : ℕ) : List Req × ℕ :=
  let (u, s) := draws s (m + 1) 0 n
  let (v, s) := draws s (m + 1) 0 n
  let le := fun (a b : ℕ) => decide (a ≤ b)
  let l := (((u.zip v).map fun p => min p.1 p.2).mergeSort le).toArray
  let r := (((u.zip v).map fun p => max p.1 p.2).mergeSort le).toArray
  (List.range m).foldr (fun i (qs, s) =>
    let q : Box := ⟨l.getD i 0, l.getD (i + 1) 0, r.getD i 0, r.getD (i + 1) 0⟩
    let s := rng s
    let y := draw s q.z1 n
    let (ds, s) := draws s (q.z1 + 1 - q.z0) 0 5
    let rs := ((upto q.z0 q.z1).zip ds).map fun (z, d) => (⟨z, z, (d : ℤ) - 2⟩ : Run)
    (⟨q, y, (joinRuns rs).val⟩ :: qs, s)) ([], s)

/-- Is `bd` the canonical path from `x` that ends in its last height? `P t`: the prefixes, `A t`: the children. -/
def canonOk (P A : Array (Array (Array ℤ))) (k x : ℕ) (bd : Array ℕ) : Bool × ℕ :=
  (List.range (k - 1)).foldl (fun (ok, ties) i =>
    let t := i + 1
    let e := bd.getD (t + 1) 0
    let f := fun s => look (P.getD t #[]) x s + look (A.getD t #[]) s e
    let b := bestOf f x e
    let top := ((upto x e).filter fun s => decide (f s = b.1)).getLastD 0
    (ok && bd.getD t 1000 == top, if 1 < b.2.2 then ties + 1 else ties)) (bd.size == k + 1 && bd.getD 0 1000 == x, 0)

variable {j : ℕ}

/-- One batch of `m` boxes at a block, in one direction. `V`: the three steps of the block; `ws₀, ws`: the words of its children (or its own
word at a leaf), `sib`: the snapshot word that follows, all in this direction. -/
def batch (n j : ℕ) (O : Ops (Blk j)) (V : Lvl (Body j)) (b : Blk j) (rev : Bool) (ws₀ ws : List Word) (sib : Word) (m s : ℕ) :
    Tally × ℕ := Id.run do
  let C₀ := tab n ws₀.flatten; let C := tab n ws.flatten; let B := tab n sib
  let pre := fun (ws : List Word) => ((List.range (ws.length + 1)).map fun t => tab n (ws.take t).flatten).toArray
  let A₀ := (ws₀.map (tab n)).toArray; let A := (ws.map (tab n)).toArray
  let P₀ := pre ws₀; let P := pre ws
  let (qs, s) := rndReqs s n m
  let (us, s) := draws s m 0 1000000
  let mut r : Tally := { blocks := 1, boxes := m }
  -- screen
  let bs := qs.map Req.box
  let vs := (O.screen b rev bs).val
  if vs.length ≠ m then r := { r with badScreen := r.badScreen + 1 }
  for (q, v) in bs.zip vs do
    let ds := (upto q.x0 q.x1).flatMap fun x => ((upto q.z0 q.z1).filter (x ≤ ·)).map fun z => look C x z - look C₀ x z
    match v with
    | some c => if ds.any (· != c) then r := { r with badScreen := r.badScreen + 1 }
    | none => r := { r with none := r.none + 1, noneConst := r.noneConst + if ds.all (· == ds.headD 0) then 1 else 0 }
  if aOf j * b.d < (vs.filter Option.isNone).length then r := { r with overD := r.overD + 1 }
  -- how often the corner stage has something to do
  if b.d ≠ 0 then
    let ps := (panes V b rev (boxAsks bs).val).val
    let ag := (agree V b rev ps).val
    for (q, p, a) in bs.zip (ps.zip ag) do
      let t := (trialOf (q, p, a)).val
      if t.open then
        r := { r with apart := r.apart + 1 }
        let c := a.getD 0
        if look C q.x0 q.z1 - look C₀ q.x0 q.z1 ≠ c ∨ look C q.x1 q.z0 - look C₀ q.x1 q.z0 ≠ c then
          r := { r with cornerNo := r.cornerNo + 1 }
  -- points
  let xs := (qs.zip us).map fun (q, u) => q.box.x0 + u % (q.box.x1 + 1 - q.box.x0)
  let pts := (O.points b rev (qs.zip xs)).val
  if pts.length ≠ m then r := { r with badPoint := r.badPoint + 1 }
  for (q, x, p) in qs.zip (xs.zip pts) do
    if 1 < q.runs.length then r := { r with runsIn := r.runsIn + 1 }
    let w := fun z => look B z q.y + runAt q.runs z
    let e := bestOf (fun z => look C x z + w z) (max x q.box.z0) q.box.z1
    if p ≠ (e.1, e.2.1) then r := { r with badPoint := r.badPoint + 1 }
    if 1 < e.2.2 then r := { r with tieEnd := r.tieEnd + 1 }
    let f := bestOf (fun z => look C₀ x z + look B z q.y) (max x q.box.z0) q.box.z1
    if (O.join b rev x q.y q.box.z0 q.box.z1).val ≠ (f.1, f.2.1) then r := { r with badJoin := r.badJoin + 1 }
  -- profiles
  let prs := (O.profiles b rev qs).val
  if prs.length ≠ m then r := { r with badProf := r.badProf + 1 }
  for (q, rs) in qs.zip prs do
    if 1 < rs.length then r := { r with runsOut := r.runsOut + 1 }
    let cover := rs.flatMap fun u => upto u.lo u.hi
    let apart := (rs.zip rs.tail).all fun (u, v) => u.val != v.val
    let good := (upto q.box.x0 q.box.x1).all fun x =>
      let e := bestOf (fun z => look C x z + look B z q.y + runAt q.runs z) (max x q.box.z0) q.box.z1
      let f := bestOf (fun z => look C₀ x z + look B z q.y) x q.y
      runAt rs x == e.1 - f.1
    unless cover = upto q.box.x0 q.box.x1 ∧ apart ∧ good do r := { r with badProf := r.badProf + 1 }
  -- all starts of all boxes as one batch of paths
  if b.d ≠ 0 then
    let one := qs.flatMap fun q => let J := (mkJob (b.selD rev) q).val; (upto q.box.x0 q.box.x1).map fun x => (⟨J, x⟩ : Ask)
    for (a, p) in one.zip (panes V b rev (one.flatMap fun a => [a, a])).val do
      let w := fun z => look B z a.job.y + runAt a.job.runs z
      for (p, C, P, A) in [(p.now0, C, P, A), (p.old0, C₀, P₀, A₀)] do
        let e := bestOf (fun z => look C a.x z + w z) (max a.x a.job.box.z0) a.job.box.z1
        let bd := p.bd.toArray
        let (ok, ties) := canonOk P A ws.length a.x bd
        r := { r with tiePred := r.tiePred + ties }
        unless ok ∧ p.score = e.1 ∧ bd.getD ws.length 1000 = e.2.1 do r := { r with badPath := r.badPath + 1 }
  return (r, s)

/-- Test the blocks below `b` in both directions: every block with edits, and some without. `T h` collects the blocks of height `h`.
`lft`, `rgt`: the snapshot words of the blocks before and behind it under its parent. -/
def walk (m : Mut) (n : ℕ) : (j : ℕ) → Blk j → Word → Word → ℕ → Array Tally → Array Tally × ℕ
  | 0, b, lft, rgt, s, T =>
    if b.d = 0 ∧ s / 65536 % 8 ≠ 0 then (T, rng s) else
    [false, true].foldl (fun (T, s) rev =>
      let sib := if rev then RangeLIS.Corridor.flip n lft else rgt
      let k := draw s 1 6
      let (t, s) := batch n 0 (mops m n 0) (lvlLeaf n) b rev [dirW n rev (wordOld 0 b)] [dirW n rev (wordNew 0 b)] sib k (rng s)
      (T.modify 0 (·.add t), s)) (T, rng s)
  | j + 1, b, lft, rgt, s, T => Id.run do
    let kids := (show List (Blk j) from b.body)
    let mut T := T; let mut s := rng s
    if b.d ≠ 0 ∨ s / 65536 % 8 = 0 then
      for rev in [false, true] do
        let sib := if rev then RangeLIS.Corridor.flip n lft else rgt
        let k := draw s 1 6
        let (t, s') := batch n (j + 1) (mops m n (j + 1)) (mlvl m n j (mops m n j)) b rev (dirWs n rev (kids.map (wordOld j)))
          (dirWs n rev (kids.map (wordNew j))) sib k (rng s)
        T := T.modify (j + 1) (·.add t); s := s'
    let olds := kids.map (wordOld j)
    for (c, i) in kids.zipIdx do
      let (T', s') := walk m n j c (olds.take i).flatten (olds.drop (i + 1)).flatten s T
      T := T'; s := s'
    return (T, s)

/-- `rounds` random arrays of `lo … hi` cells with up to 4 changed cells, fan-out `K`; the tallies by height. -/
def partRun (m : Mut) (seed rounds lo hi K : ℕ) : Array Tally := Id.run do
  let mut T : Array Tally := Array.replicate 12 {}
  let mut s := seed
  for _ in [0:rounds] do
    s := rng s; let n := draw s lo hi
    s := rng s; let V := draw s 1 (n + 1)
    let (a, s1) := rndArr s n V
    let (ch, s2) := rndChg s1 n V (1 + s1 / 65536 % 4)
    let S := (buildK K a).val
    let b := (edited S ch).val
    let (T', s3) := walk m S.n (S.j + 1) b [] [] s2 T
    T := T'; s := s3
  return T

/-! ### Nodes from words -/

/-- The edits that make `new` from `old` in a child whose first leaf is number `o`; common heights must have the same order. -/
def wordChgs (o : ℕ) (old new : Word) : List Chg :=
  let z : Key := toLex (0, 0)
  let gone := (old.zipIdx.filter fun (h, _) => !new.contains h).map fun (_, i) => (⟨o + 2 * i + 1, z, none⟩ : Chg)
  let come := (new.foldl (fun (l, g) h => match old.idxOf? h with
    | some i => (l, 2 * i + 2)
    | none => ((⟨o + g, z, some h⟩ : Chg) :: l, g)) (([] : List Chg), 0)).1.reverse
  (gone ++ come).mergeSort fun a b => decide (a.leaf ≤ b.leaf)

/-- A block of height 2 whose children (height 1) have the given old and present words. -/
def ofWords (n : ℕ) (kids : List (Word × Word)) : Blk 2 :=
  let kid := fun (w : Word) => (nodePre n (leaves n (w.map fun h => (h - 1, 0))).val).val
  let b : Blk 2 := (mkRoot n (nodePre n (kids.map fun p => kid p.1)).val).val
  let cs := (kids.foldl (fun (l, o) (u, w) => (l ++ wordChgs o u w, o + 2 * u.length + 1)) (([] : List Chg), 0)).1
  (put n 2 b 0 cs).val

/-- Screen one box in a direction: the answer of the variant `m`, and whether the difference is constant. -/
def oneBox (m : Mut) (n : ℕ) (b : Blk 2) (rev : Bool) (q : Box) : Option ℤ :=
  (((mops m n 2).screen b rev [q]).val).headD none

/-- The good boxes on the grid. -/
def allBoxes (n : ℕ) : List Box :=
  (upto 0 n).flatMap fun x0 => (upto x0 n).flatMap fun x1 => (upto x0 n).flatMap fun z0 => (upto (max z0 x1) n).map fun z1 => ⟨x0, x1, z0, z1⟩

/-- Every box of random nodes with 3 children on `n` heights, for the algorithm and the variants: nodes, boxes, not constant, undecided, and
for each variant (the algorithm first) the wrong certificates. -/
def boxRun (seed rounds n : ℕ) : List ℕ × Array ℕ := Id.run do
  let mut s := seed; let mut wrong : Array ℕ := Array.replicate 5 0
  let mut nodes := 0; let mut boxes := 0; let mut non := 0; let mut und := 0
  for _ in [0:rounds] do
    let (us, s') := draws s (3 * n) 0 1000000; s := s'
    -- a random order of the heights, a child for each, and whether it is old, present or both
    let hs := ((upto 1 n).map fun h => (us.getD (h - 1) 0, h)).mergeSort fun a b => decide (a.1 ≤ b.1)
    let cell := hs.map fun (_, h) => (h, us.getD (n + h - 1) 0 % 3, us.getD (2 * n + h - 1) 0 % 4)
    let kids := (List.range 3).map fun i =>
      (cell.filterMap fun (h, c, a) => if c = i ∧ (a = 0 ∨ a = 1) then some h else none,
       cell.filterMap fun (h, c, a) => if c = i ∧ (a = 0 ∨ a = 2) then some h else none)
    let b := ofWords n kids
    nodes := nodes + 1
    for rev in [false, true] do
      let t := tab n (dirW n rev (wordNew 2 b)); let u := tab n (dirW n rev (wordOld 2 b))
      for q in allBoxes n do
        let ds := (upto q.x0 q.x1).flatMap fun x => ((upto q.z0 q.z1).filter (x ≤ ·)).map fun z => look t x z - look u x z
        let const := ds.all (· == ds.headD 0)
        boxes := boxes + 1
        unless const do non := non + 1
        for (m, i) in [Mut.none, .diagonal, .least, .noOld, .noCorner].zipIdx do
          match oneBox m n b rev q with
          | some c => if ds.any (· != c) then wrong := wrong.modify i (· + 1)
          | none => if i = 0 then und := und + 1
  return ([nodes, boxes, non, und], wrong)

end Smoke.Corridor
