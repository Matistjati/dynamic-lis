module

public import RangeLIS.Corridor.AlgDefsAsk
public meta import RangeLIS.Corridor.AlgDefsAsk

/-!
# Helpers for the tests of the corridor algorithm: brute force, random data, wrong variants

Nothing here is counted: `.val` is taken freely. `lisP` (patience sorting) is compared with the `lis` of the
specification in `Tests/Corridor.lean`.
-/

@[expose] public section

namespace Smoke.Corridor

open RangeLIS RangeLIS.Corridor RangeLIS.Corridor.Alg RangeLIS.Steps

def insP (x : ℤ) : List ℤ → List ℤ
  | [] => [x]
  | t :: ts => if x ≤ t then x :: ts else t :: insP x ts

def lisP (l : List ℤ) : ℕ := (l.foldl (fun ts x => insP x ts) []).length

def rangeP (a : Arr) (l r : ℕ) : ℕ := lisP (vals (seg a l (r + 1)))

/-- `T w x z` for all `x, z ≤ n`. -/
def tab (n : ℕ) (w : Word) : Array (Array ℤ) :=
  ((List.range (n + 1)).map fun x => ((List.range (n + 1)).map fun z =>
    ((lisP ((w.filter fun h => decide (x < h ∧ h ≤ z)).map fun h => (h : ℤ)) : ℕ) : ℤ)).toArray).toArray

def look (t : Array (Array ℤ)) (x z : ℕ) : ℤ := (t.getD x #[]).getD z 0

def rng (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

/-- A number in `[lo, hi]` from the state `s`. -/
def draw (s lo hi : ℕ) : ℕ := lo + s / 65536 % (hi + 1 - lo)

/-- `m` numbers in `[lo, hi]`, and the new state. -/
def draws (s m lo hi : ℕ) : List ℕ × ℕ :=
  (List.range m).foldl (fun (l, s) _ => (draw (rng s) lo hi :: l, rng s)) ([], s)

/-! ### Wrong variants -/

inductive Mut where
  /-- the algorithm itself -/
  | none
  /-- certify a box by its two diagonal corners -/
  | diagonal
  /-- backtrack to the least best predecessor -/
  | least
  /-- no child certificate for the snapshot paths -/
  | noOld
  /-- no corner stage in `compare` -/
  | noCorner
  deriving DecidableEq

section
variable {C : Type}

def testDiagonal (V : Lvl C) (b : Block C) (rev : Bool) (qs : List Box) : Steps (List (Option ℤ)) := do
  let ps ← panes V b rev (← boxAsks qs)
  mapL (fun p => verdict (p, (true, true))) ps

def testNoCorner (V : Lvl C) (b : Block C) (rev : Bool) (qs : List Box) : Steps (List (Option ℤ)) := do
  agree V b rev (← panes V b rev (← boxAsks qs))

/-- `test` with the certificates of the present paths only. -/
def testNoOld (V : Lvl C) (b : Block C) (rev : Bool) (qs : List Box) : Steps (List (Option ℤ)) := do
  let ps ← panes V b rev (← boxAsks qs)
  let u ← V.certs b rev (ps.map fun p => (p.now0.bd, p.now1.bd))
  let vs := (ps.zip u).map fun t => verdict (t.1, (t.2, true))
  let t0 ← traverseL trialOf (qs.zip (ps.zip vs))
  let t1 ← corner V b rev true t0
  let t2 ← corner V b rev false t1
  mapL Trial.ans t2

end

/-- Backwards from the end `z` with the **least** best predecessor, by brute force; `ws`: the words of the children. -/
def backLeast (n x z : ℕ) (ws : List Word) : List ℕ :=
  let k := ws.length
  (List.range k).foldl (fun l i =>
    let t := k - 1 - i
    let e := l.headD z
    if t = 0 then x :: l
    else
      let P := tab n (ws.take t).flatten
      let A := tab n (ws.getD t [])
      let f := fun s => look P x s + look A s e
      let best := ((List.range (e + 1)).filter (x ≤ ·)).foldl (fun m s => max m (f s)) (f x)
      (((List.range (e + 1)).filter fun s => decide (x ≤ s) && decide (f s = best)).headD x) :: l) [z]

def dirW (n : ℕ) (rev : Bool) (w : Word) : Word := if rev then RangeLIS.Corridor.flip n w else w
def dirWs (n : ℕ) (rev : Bool) (ws : List Word) : List Word := if rev then (ws.map (RangeLIS.Corridor.flip n)).reverse else ws

def lvlLeast (n j : ℕ) (V : Lvl (Body (j + 1))) : Lvl (Body (j + 1)) where
  sweep b rev ms := do
    let ps ← V.sweep b rev ms
    let ws := dirWs n rev ((show List (Blk j) from b.body).map (wordNew j))
    return (ms.zip ps).map fun (m, p) => ⟨p.score, backLeast n m.ask.x (p.bd.getLastD 0) ws⟩
  old b rev a := do
    let p ← V.old b rev a
    let ws := dirWs n rev ((show List (Blk j) from b.body).map (wordOld j))
    return ⟨p.score, backLeast n a.x (p.bd.getLastD 0) ws⟩
  certs := V.certs

/-- The three steps of height `j + 1` in a variant, from the procedures of height `j`. -/
def mlvl (m : Mut) (n j : ℕ) (O : Ops (Blk j)) : Lvl (Body (j + 1)) :=
  if m = .least then lvlLeast n j (lvlNode O n) else lvlNode O n

def mops (m : Mut) (n : ℕ) : (j : ℕ) → Ops (Blk j)
  | 0 => opsLeaf n
  | j + 1 =>
    let V := mlvl m n j (mops m n j)
    let tst := match m with
      | .diagonal => testDiagonal V
      | .noOld => testNoOld V
      | .noCorner => testNoCorner V
      | _ => test V
    opsOf V (fun b rev qs => screenWith (tst b rev) b.d qs) n

/-- `ask` in a variant, for a root that has its edits. -/
def askM (m : Mut) (S : Snap) (b : Blk (S.j + 1)) (l r : ℕ) : ℕ :=
  let x := min l S.n; let z := min (r + 1) S.n
  if z ≤ x then 0
  else if b.d = 0 then (kerAt b.ker x z).val.toNat
  else match (paths (mlvl m S.n S.j (mops m S.n S.j)) b false [⟨pairJob x z, x⟩]).val with
    | [] => 0
    | p :: _ => p.score.toNat

def muts : List (Mut × String) :=
  [(.diagonal, "diagonal corners"), (.least, "least predecessor"), (.noOld, "no old certificate"), (.noCorner, "no corner stage")]

/-- An array of `n` cells with values `< V`; one cell in seven is absent. -/
def rndArr (s n V : ℕ) : Arr × ℕ :=
  let (l, s) := draws s n 0 (7 * V - 1)
  (l.map fun v => if v % 7 = 0 then Option.none else some ((v / 7 : ℕ) : ℤ), s)

/-- About `c` distinct changed cells with contents. -/
def rndChg (s n V c : ℕ) : List (ℕ × Option ℤ) × ℕ :=
  let (ps, s) := draws s c 0 (n - 1)
  let ps := ps.eraseDups
  let (vs, s) := draws s ps.length 0 (5 * V - 1)
  (ps.zip (vs.map fun v => if v % 5 = 0 then Option.none else some ((v / 5 : ℕ) : ℤ)), s)

end Smoke.Corridor
