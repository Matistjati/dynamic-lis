module

public import RangeLIS.BelowHalf.LiveDefs
public meta import RangeLIS.BelowHalf.LiveDefs

/-!
# Part 5: brute force and random events for the tests of `edit` (used by `BelowLiveRuns.lean`; do not import elsewhere)

A `World` has `m` rows and `n` arguments and the begin of each row. All truth is by enumeration (`truth`). The readers given to the program return nonsense
where an entry does not exist, so a program that uses such a value is noticed. The program is a parameter (`Prog`), so that wrong variants run on the same events.
`play` checks after every event, and at the end again for **every old version**: maxima, first and last winner, gaps, the witness, and `J`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Dual.Cases

open Steps Store

abbrev Tab := Array ℤ

def rng (a b : ℤ) : List ℤ := (List.range (b + 1 - a).toNat).map fun (i : ℕ) => a + (i : ℤ)

structure World where
  m : ℕ
  n : ℕ
  adm : Tab

namespace World
variable (w : World)
def rows : List ℤ := rng 0 (w.m - 1)
def cols : List ℤ := rng 0 (w.n - 1)
def ad (z : ℤ) : ℤ := w.adm[z.toNat]!
def feas (z x : ℤ) : Bool := decide (0 ≤ z) && decide (z < w.m) && decide (w.ad z ≤ x) && decide (x < w.n)
def get (t : Tab) (z x : ℤ) : ℤ := if w.feas z x then t[(z * w.n + x).toNat]! else 9999 - 13 * z + 7 * x
end World

structure Truth where
  G : Tab
  l : Tab
  g : Tab
  h : Tab
  sit : Array (List ℤ)

def truth (w : World) (b M : Tab) : Truth := Id.run do
  let val := fun z x => b[z.toNat]! + w.get M z x
  let win := w.cols.map fun x =>
    let zs := w.rows.filter (w.feas · x)
    let v := (zs.map (val · x)).foldl max (-100000)
    (v, zs.filter fun z => val z x == v)
  let G : Tab := (win.map (·.1)).toArray
  let f := fun z x => G[x.toNat]! - w.get M z x
  let hs := w.rows.map fun z => ((w.cols.filter (w.feas z)).map (f z)).foldl min 100000
  return ⟨G, (win.map (·.2.head!)).toArray, (win.map (·.2.getLast!)).toArray, hs.toArray,
    ((w.rows.zip hs).map fun (z, h) => w.cols.filter fun x => w.feas z x && f z x == h).toArray⟩

/-- The initial functions, read from tables. -/
def base (w : World) (b M : Tab) : Base :=
  let t := truth w b M
  { lo := 0, hi := w.m - 1, x0 := 0, x1 := w.n - 1
    adm := fun z => do tick; return if 0 ≤ z ∧ z < w.m then w.ad z else 777
    b := .points fun z => do tick; return b[z.toNat]!
    G := .points fun x => do tick; return t.G[x.toNat]!
    u := .points fun z => do tick; return t.sit[z.toNat]!.head!
    z := ⟨fun z => do tick; return t.h[z.toNat]! - b[z.toNat]!, fun l h => do tick; return ((rng l h).map fun z => t.h[z.toNat]! - b[z.toNat]!).foldl min 100000⟩ }

def reader (w : World) (M : Tab) (z x : ℤ) : Steps ℤ := do tick; return w.get M z x

inductive Ed where
  | weight (up : Bool) (v w : ℤ)
  | matrix (up : Bool) (M' : Tab)

/-- The rectangles of the changed entries: one for each run in a row. -/
def rects (w : World) (M M' : Tab) : List Rect := w.rows.filterMap fun z =>
  let l := w.cols.filter fun x => w.feas z x && w.get M z x != w.get M' z x
  match l.head?, l.getLast? with
  | some a, some e => some ⟨z, z + 1, a, e + 1⟩
  | _, _ => none

abbrev Prog := Base → (ℤ → ℤ → Steps ℤ) → (ℤ → ℤ → Steps ℤ) → Roots → Event → Steps (Roots × (ℤ × ℤ))

structure Version where
  R : Roots
  b : Tab
  M : Tab

/-- Everything that can be read from a version is right. -/
def right (w : World) (B : Base) (v : Version) : Bool := Id.run do
  let t := truth w v.b v.M
  let M := reader w v.M
  let a := w.cols.all fun x => (ask B M v.R x).val == (t.G[x.toNat]!, t.l[x.toNat]!, t.g[x.toNat]!)
  let c := w.rows.all fun z => (v.R.z.get B.z z).val == t.h[z.toNat]! - v.b[z.toNat]! && (v.R.b.get B.b z).val == v.b[z.toNat]!
  let us := w.rows.map fun z => (v.R.u.get B.u z).val
  return a && c && ((w.rows.zip us).all fun (z, u) => t.sit[z.toNat]!.contains u) && (us.zip us.tail).all fun (x, y) => x ≤ y

/-- Convex runs of a list of rows. -/
def runsOf (l : List ℤ) : ℕ := (l.zip (l.tail ++ [-5])).countP fun (a, b) => a + 1 != b

/-- What happens in one event, by name, from the truth alone. -/
def events (w : World) (up weight : Bool) (o t : Truth) (M M' : Tab) (u u' : List ℤ) : List String := Id.run do
  let J := w.cols.filter fun x => o.G[x.toNat]! != t.G[x.toNat]!
  let d := fun (z : ℤ) => t.h[z.toNat]! - o.h[z.toNat]!
  let mut r := [(if weight then "weight" else "matrix") ++ (if up then " up" else " down"), if J.isEmpty then "no maximum changes" else
    if J.length == w.n then "all maxima change" else "some maxima change"]
  let hi := if up then t else o
  let lo := if up then o else t
  let mask := fun (z x : ℤ) => w.feas z x && w.get M z x != w.get M' z x
  let first := fun (l : List ℤ) => l.head?.getD 0
  let inn := fun z => (w.cols.filter (mask z))
  let rise := w.rows.filter fun z => hi.sit[z.toNat]!.any fun x => J.contains x && !mask z x
  let fall := w.rows.filter fun z => lo.sit[z.toNat]!.any fun x => !J.contains x && mask z x
  if !rise.isEmpty then r := "minimum rises" :: r
  if !fall.isEmpty then r := "minimum falls" :: r
  if runsOf rise ≥ 2 then r := "rises on two intervals" :: r
  if runsOf fall ≥ 2 then r := "falls on two intervals" :: r
  if w.rows.any fun z => !(inn z).isEmpty && (hi.sit[z.toNat]!.any fun x => J.contains x && x < first (inn z)) &&
    (hi.sit[z.toNat]!.any fun x => J.contains x && x > (inn z).getLast!) then r := "one row passes both complementary tests" :: r
  let empt := w.rows.filter fun z => (inn z).isEmpty
  if !weight && (empt.any fun z => (w.rows.any fun s => s < z && !(inn s).isEmpty) && w.rows.any fun s => z < s && !(inn s).isEmpty) then
    r := "mask with an empty row inside" :: r
  if up && !J.isEmpty && (J.any fun x => !(mask o.l[x.toNat]! x) && !(mask o.g[x.toNat]! x)) && !weight then r := "both old extremes miss the gain" :: r
  let mv := u.zip u' |>.filter fun (a, b) => a != b
  if mv.any fun (a, b) => a < b then r := "witness moves right" :: r
  if mv.any fun (a, b) => b < a then r := "witness moves left" :: r
  let k := (mv.map (·.2)).eraseDups.length
  if k ≥ 2 then r := "two new witness values or more" :: r
  if k ≥ 3 then r := "three new witness values or more" :: r
  if (w.rows.any fun z => d z != 0) && mv.isEmpty then r := "minimum changes, witness stays" :: r
  return r

abbrev Count := List (String × ℕ)

def bump (c : Count) (s : String) : Count := if c.any (·.1 == s) then c.map fun (t, k) => if t == s then (t, k + 1) else (t, k) else (s, 1) :: c

/-- Play a list of events. Returned: the counters, the greatest cost of an event, and whether all was right; stops at the first error. -/
def playFrom (B : Base) (P : Prog) (w : World) (b₀ M₀ : Tab) (es : List Ed) (c : Count) : Count × ℕ × Bool := Id.run do
  let mut v : Version := ⟨(start B).val, b₀, M₀⟩
  let mut old := [v]
  let mut c := c
  let mut mx := 0
  for e in es do
    let N := w.m + w.n + 2
    let (E, b', M', up) := match e with
      | .weight up x y => (Event.weight B up x y, (w.rows.zip v.b.toList |>.map fun (z, q) => if x ≤ z ∧ z ≤ y then q + (if up then 1 else -1) else q).toArray, v.M, up)
      | .matrix up M' =>
        let D := (Mask.build N 0 (w.m - 1) 0 (w.n - 1) (rects w v.M M')).val
        let k := (Event.clip B D).val
        (Event.matrix up D k.1 k.2, v.b, M', up)
    let r := P B (reader w v.M) (reader w M') v.R E
    let v' : Version := ⟨r.val.1, b', M'⟩
    let o := truth w v.b v.M
    let t := truth w b' M'
    let us := fun (v : Version) => w.rows.map fun z => (v.R.u.get B.u z).val
    c := (events w up E.wt.isSome o t v.M M' (us v) (us v')).foldl bump c
    mx := max mx r.cost
    let J := r.val.2
    unless (w.cols.all fun x => (decide (J.1 ≤ x) && decide (x ≤ J.2)) == (o.G[x.toNat]! != t.G[x.toNat]!)) && right w B v' do return (c, mx, false)
    v := v'
    old := v :: old
  return (c, mx, old.all (right w B))

/-- The same with the initial functions from tables. -/
def play (P : Prog) (w : World) (b₀ M₀ : Tab) (es : List Ed) (c : Count) : Count × ℕ × Bool := playFrom (base w b₀ M₀) P w b₀ M₀ es c

/-! ### Random numbers and worlds -/

def next (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
def die (s k : ℕ) : ℕ := (s / 2 ^ 33) % k

/-- Longest chain of the points with heights in `(i, j]`; `p k` is the height in column `k`, zero for no point. -/
def height (p : List ℤ) (i j : ℤ) : ℤ := Id.run do
  let mut best : List (ℤ × ℤ) := []
  for y in p do
    if i < y ∧ y ≤ j then
      let r := (best.map fun (y', k) => if y' < y then k else 0).foldl max 0
      best := (y, r + 1) :: best
  return (best.map (·.2)).foldl max 0

/-- The strip of the points: rows and arguments are the heights `0 … h - 1`, row `i` begins at `i`. -/
def strip (h : ℕ) (p : List ℤ) : Tab := ((rng 0 (h - 1)).flatMap fun i => (rng 0 (h - 1)).map fun j => if i ≤ j then height p i j else 0).toArray

/-- A random sequence: one half are intervals of the weights, one half are points that come and go. -/
def randomRun (h cols len seed : ℕ) : World × Tab × Tab × List Ed := Id.run do
  let mut s := next (seed * 7919 + 17)
  let w : World := ⟨h, h, (rng 0 (h - 1)).toArray⟩
  let mut p : List ℤ := []
  for _ in List.range cols do
    s := next s
    let y : ℤ := die s h
    p := (if p.contains y then 0 else y) :: p
  let M₀ := strip h p
  let mut b : List ℤ := []
  for _ in List.range h do s := next s; b := (die s 3 : ℤ) :: b
  let mut es := []
  for _ in List.range len do
    s := next s
    if die s 2 == 0 then
      s := next s; let x := die s h
      s := next s; let y := die s h
      s := next s
      es := Ed.weight (die s 2 == 0) (min x y) (max x y) :: es
    else
      s := next s; let k := die s cols
      let q := p.getD k 0
      if q ≠ 0 then
        p := p.set k 0
        es := Ed.matrix false (strip h p) :: es
      else
        s := next s
        let y : ℤ := die s h
        if y ≠ 0 ∧ !p.contains y then
          p := p.set k y
          es := Ed.matrix true (strip h p) :: es
  return (w, b.toArray, M₀, es.reverse)

/-- Random sequences; fails if one is wrong. Returned: how often each case occurred. -/
def runMany (P : Prog) (h cols len seeds : ℕ) (mk : World → Tab → Tab → Base := base) (c₀ : Count := []) : IO Count := do
  let mut c := c₀
  let mut mx := 0
  let mut bad := 0
  let mut n := 0
  for k in List.range seeds do
    let (w, b, M, es) := randomRun h cols len k
    let (c', m, ok) := playFrom (mk w b M) P w b M es c
    c := c'; mx := max mx m; n := n + es.length
    if !ok then bad := bad + 1
  IO.println s!"{h} rows, {cols} columns, {seeds} sequences, {n} events: {bad} sequences wrong; most steps of one event {mx}"
  unless bad == 0 do throw <| IO.userError s!"{bad} sequences wrong"
  return c

/-- Print the counters; fails if one of `names` did not occur. -/
def report (c : Count) (names : List String) : IO Unit := do
  for (s, k) in c.toArray.qsort (fun a b => a.1 < b.1) do IO.println s!"    {s}: {k}"
  for s in names do unless c.any (·.1 == s) do throw <| IO.userError s!"did not occur: {s}"

end RangeLIS.BelowHalf.Dual.Cases
