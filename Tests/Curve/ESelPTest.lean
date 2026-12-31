import RangeLIS.Curve.ESelDefs

/-!
# E2: random test of the selector program against brute force

**Paper:** `lem:pick`.

The programs of `ESelDefs.lean` themselves run here.  A history of one layer: heights, scores with increasing differences, events whose masks are random boxes or staircases inside the block of an event height `y`
(`x < y ≤ h k`, and `h k < y ≤ j`), accepted only if every hypothesis of `SelectorGood` holds after them.  Outside of the domain the readers return garbage.
`askM` is the question with one planted error; each must be caught.
-/

namespace RangeLIS.Curve.Rates.Test

open RangeLIS RangeLIS.BelowHalf.Sel DynLIS.CubeBlock.K3

abbrev Tab := Array (Array Int)
def at2 (T : Tab) (i j : Int) : Int := (T.getD i.toNat #[]).getD j.toNat 0

structure Layer where
  g : Geo
  h : Array Int            -- h[k-1]
  A : Tab                  -- A[x - x0][k-1]
  C : Tab                  -- C[k-1][j - z0]

namespace Layer
def ht (L : Layer) (k : Int) : Int := L.h.getD (k - 1).toNat 0
def okA (L : Layer) (x k : Int) : Bool := L.g.x0 ≤ x && x ≤ L.g.x1 && 1 ≤ k && k ≤ L.g.r && x ≤ L.ht k
def okC (L : Layer) (k j : Int) : Bool := 1 ≤ k && k ≤ L.g.r && L.g.z0 ≤ j && j ≤ L.g.z1 && L.ht k ≤ j
def a (L : Layer) (x k : Int) : Int := at2 L.A (x - L.g.x0) (k - 1)
def c (L : Layer) (k j : Int) : Int := at2 L.C (k - 1) (j - L.g.z0)
def legs (L : Layer) : Legs := ⟨fun k => if 1 ≤ k ∧ k ≤ L.g.r then pure (L.ht k) else pure 777, fun x k => if L.okA x k then pure (L.a x k) else pure (100000 + 7 * x - 13 * k),
  fun k j => if L.okC k j then pure (L.c k j) else pure (100000 - 11 * k + 5 * j)⟩
end Layer

def range (a b : Int) : List Int := (List.range (b + 1 - a).toNat).map fun i => a + i

/-- `Inc`, with the existence of the straight entries, for neighbouring and all other rows and columns. -/
def incB (ok : Int → Int → Bool) (v : Int → Int → Int) (R C : List Int) : Bool :=
  R.all fun i => R.all fun t => t < i || C.all fun j => C.all fun k => k < j || !(ok i k && ok t j) || (ok i j && ok t k && v i k + v t j ≤ v i j + v t k)

def boxedB (m : Int → Int → Bool) (R C : List Int) : Bool :=
  R.all fun s => C.all fun j => !m s j || R.all fun t => C.all fun k => t < s || k < j || !m t k || R.all fun z => C.all fun x => z < s || t < z || x < j || k < x || m z x

def Layer.good (L : Layer) : Bool :=
  let X := range L.g.x0 L.g.x1; let K := range 1 L.g.r; let Z := range L.g.z0 L.g.z1
  incB L.okA L.a X K && incB L.okC L.c K Z

abbrev Rnd := StateM StdGen
def pick (a b : Int) : Rnd Int := modifyGet fun s => let (v, s) := randNat s 0 (b - a).toNat; (a + (v : Int), s)

/-- A random mask in rows `r0 … r1`, columns `c0 … c1`: one interval for each row, ends moving monotonically (either way), some rows empty at the ends; or everything. -/
def mask (r0 r1 c0 c1 : Int) : Rnd (List (Int × Int × Int)) := do
  if r1 < r0 || c1 < c0 then return []
  let kind ← pick 0 5
  if kind = 0 then return (range r0 r1).map fun r => (r, c0, c1)
  let a ← pick r0 r1; let b ← pick r0 r1
  let (a, b) := (min a b, max a b)
  let mut lo ← pick c0 c1; let mut hi ← pick c0 c1
  if hi < lo then (lo, hi) := (hi, lo)
  let mut out := []
  for r in range a b do
    if lo ≤ hi then out := (r, lo, hi) :: out
    if kind ≥ 3 then
      let d ← pick 0 2; let e ← pick 0 2
      if kind = 3 then lo := max c0 (lo - d); hi := hi - e
      else lo := lo + d; hi := min c1 (hi + e)
  return out.reverse

/-- One event. `none` if the changed layer violates a hypothesis. -/
def change (L : Layer) : Rnd (Option (Layer × List (Int × Int) × List (Int × Int))) := do
  let g := L.g
  let K := range 1 g.r
  let y ← pick (g.x0 + 1) g.z1
  let K1 := K.filter fun k => y ≤ L.ht k          -- first legs `x < y ≤ h k`
  let K2 := K.filter fun k => L.ht k < y          -- second legs `h k < y ≤ j`
  let leg ← pick 0 3
  let ma ← if leg = 1 || K1.isEmpty then pure [] else mask (K1.headD 1) (K1.getLastD 0) g.x0 (min g.x1 (y - 1))
  let mc ← if leg = 2 || K2.isEmpty then pure [] else mask (K2.headD 1) (K2.getLastD 0) (max g.z0 y) g.z1
  let e := 2 * (← pick 0 1) - 1
  let f := 2 * (← pick 0 1) - 1
  let find (m : List (Int × Int × Int)) (k : Int) : Int × Int := (m.find? fun t => t.1 = k).elim (1, 0) (·.2)
  let inA (k x : Int) : Bool := (find ma k).1 ≤ x && x ≤ (find ma k).2
  let inC (k j : Int) : Bool := (find mc k).1 ≤ j && j ≤ (find mc k).2
  let X := range g.x0 g.x1; let Z := range g.z0 g.z1
  let L' : Layer := { L with
    A := (X.map fun x => (K.map fun k => L.a x k + if inA k x then e else 0).toArray).toArray
    C := (K.map fun k => (Z.map fun j => L.c k j + if inC k j then f else 0).toArray).toArray }
  let sub := K.all fun k => (X.all fun x => !inA k x || L.okA x k) && Z.all fun j => !inC k j || L.okC k j
  if sub && boxedB (fun x k => inA k x) X K && boxedB inC K Z && L'.good then return some (L', K.map (find ma), K.map (find mc)) else return none

def fresh : Rnd Layer := do
  let r ← pick 1 9
  let x1 ← pick 0 5
  let mu ← pick (x1 + 1) (x1 + 2)
  let z0 ← pick mu (mu + 1)
  let z1 ← pick z0 (z0 + 5)
  -- `r` distinct heights in `-1 … z1 + 1`
  let mut H := range (-1) (z1 + 1)
  while (H.length : Int) > r do
    let i ← pick 0 (H.length - 1)
    H := H.eraseIdx i.toNat
  let g : Geo := ⟨0, x1, z0, z1, mu, H.length⟩
  let K := range 1 g.r
  let X := range g.x0 g.x1; let Z := range g.z0 g.z1
  -- row and column functions and steps on quadrants
  let u ← X.mapM fun _ => pick 0 3; let v ← K.mapM fun _ => pick 0 3; let w ← K.mapM fun _ => pick 0 3; let q ← Z.mapM fun _ => pick 0 3
  let qa ← (List.range 4).mapM fun _ => return (← pick 0 x1, ← pick 1 g.r)
  let qc ← (List.range 4).mapM fun _ => return (← pick 1 g.r, ← pick z0 z1)
  let n (b : Bool) : Int := if b then 1 else 0
  return ⟨g, H.toArray, (X.map fun x => (K.map fun k => 40 + u.getD x.toNat 0 + v.getD (k - 1).toNat 0 + (qa.map fun p => n (p.1 ≤ x && p.2 ≤ k)).sum).toArray).toArray,
    (K.map fun k => (Z.map fun j => 40 + w.getD (k - 1).toNat 0 + q.getD (j - z0).toNat 0 + (qc.map fun p => n (p.1 ≤ k && p.2 ≤ j)).sum).toArray).toArray⟩

def brute (L : Layer) (x j : Int) : Option Int :=
  (range 1 L.g.r).foldl (fun o k => if x ≤ L.ht k && L.ht k ≤ j then maxO o (some (L.a x k + L.c k j)) else o) none

/-! ### Planted errors -/

/-- The enumeration that stops at its first pivot (the error that this program had). -/
def enumStop (R : Legs) (x j : Int) (r : Int) : Option Int := if x ≤ (R.h 1).val ∧ (R.h 1).val ≤ j ∧ 1 ≤ r then some ((R.A x 1).val + (R.C 1 j).val) else none

/-- 1: `enumT` stops; 2: the last pivot of a map is left out; 3: no maps of the second legs; 4: no maps; 5: the scores of the last build (`R₀`); 6: only the tree of the low pivots; 7: the maps of the newest event are lost; 8: the boundaries are not sorted. -/
def askM (m : ℕ) (D : ℕ) (R R₀ : Legs) (g : Geo) (s : Selector) (x j : Int) : Option Int :=
  if g.r ≤ D then if m = 1 then enumStop R x j g.r else (enumT R x j g.r.toNat 1).val
  else
    let log := if m = 4 then [] else if m = 7 then s.log.drop 1 else s.log
    let cuts : List Int := log.flatMap fun e =>
      let u := (e.1.at g.r x).val; let v := (e.2.at g.r j).val
      if m = 2 then [u.1, u.2 - 1, v.1, v.2 - 1] else if m = 3 then [u.1, u.2] else [u.1, u.2, v.1, v.2]
    let L := if m = 8 then cuts else cuts.mergeSort (fun a b => decide (a ≤ b))
    let s := if m = 6 then { s with up := none } else s
    (partsT (if m = 5 then R₀ else R) g s x j 1 L).val

structure Count where
  asks : ℕ := 0
  wrong : ℕ := 0
  tree : ℕ := 0            -- questions to trees
  pending : ℕ := 0         -- with at least one pending map
  split : ℕ := 0           -- with at least two parts that both have an eligible pivot
  empty : ℕ := 0
  both : ℕ := 0            -- layers with both trees
  events : ℕ := 0
  changed : ℕ := 0         -- events with a changed score in each leg
  rejected : ℕ := 0
  bad : Array ℕ := Array.replicate 9 0
deriving Repr

def history (cnt : Count) : Rnd Count := do
  let mut c := cnt
  let mut L ← fresh
  while !L.good do L ← fresh
  let D := (← pick 1 4).toNat
  let g := L.g
  let mut s := (buildT D L.legs g).val
  let mut R₀ := L.legs
  if s.low.isSome && s.up.isSome then c := { c with both := c.both + 1 }
  for _ in List.range 12 do
    for x in range g.x0 g.x1 do
      for j in range g.z0 g.z1 do
        let want := brute L x j
        let got := (s.askT D L.legs g x j).val
        c := { c with asks := c.asks + 1, wrong := c.wrong + if got = want then 0 else 1, empty := c.empty + if want = none then 1 else 0 }
        if g.r > D then
          c := { c with tree := c.tree + 1, pending := c.pending + if s.log.isEmpty then 0 else 1 }
          let cuts := (cutsT g.r x j s.log).val
          let el := (range 1 g.r).filter fun k => x ≤ L.ht k && L.ht k ≤ j
          if cuts.any fun b => el.any (· < b) && el.any (b ≤ ·) then c := { c with split := c.split + 1 }
        for m in List.range 9 do
          if askM m D L.legs R₀ g s x j ≠ want then c := { c with bad := c.bad.modify m (· + 1) }
    let mut tries := 0
    let mut done := false
    while !done && tries < 60 do
      tries := tries + 1
      match ← change L with
      | none => c := { c with rejected := c.rejected + 1 }
      | some (L', a, d) =>
        done := true
        if D ≤ s.k + 1 then R₀ := L'.legs
        s := (eventT D L'.legs g s a d).val
        L := L'
        c := { c with events := c.events + 1, changed := c.changed + if a.any (fun p => p.1 ≤ p.2) && d.any (fun p => p.1 ≤ p.2) then 1 else 0 }
  return c

def run (n seed : ℕ) : Count := (Id.run do
  let mut c : Count := {}
  let mut s := mkStdGen seed
  for _ in List.range n do
    let (c', s') := (history c).run s
    c := c'; s := s'
  return c)

#eval run 400 1

end RangeLIS.Curve.Rates.Test
