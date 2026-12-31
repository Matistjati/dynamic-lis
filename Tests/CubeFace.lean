module

public import RangeLIS.CubeBlock.FaceDefs
public meta import RangeLIS.CubeBlock.FaceDefs

/-!
# The programs of `Face*.lean` (a face: two sides and a strip) against brute force

Run: `lake build Tests.CubeFace`, 20 s.

Parts 5 and 7 are replaced by brute force states (`side`, `strip`) that also check the hypotheses under which their contracts promise something
(`ok`). Spans are returned longer than needed where the contract allows it. Values have ties, windows have infinite ends, pivots disappear and
new points come to their positions, and the state before each event is read again after it. Printed: counters and the number of errors, then the
same for planted errors, which must be found.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K9.Test

open WaveLIS CubeOuter RangeLIS

/-! ### Brute force for parts 7 and 5 -/

structure S7 where
  X : ℤ
  Y : ℤ
  src : List Point
  Z : List Point
  v : ℤ → ℤ
  T : ℕ
  age : ℕ
  ok : Bool

def rangeI (a b : ℤ) : List ℤ := (List.range (b + 1 - a).toNat).map fun k => a + k

def ins (z : Point) (Z : List Point) : List Point := Z.filter (·.1 < z.1) ++ z :: Z.filter (z.1 < ·.1)

def gridOk (X Y : ℤ) (Z : List Point) : Bool := decide (Z.Pairwise fun p q => p.1 < q.1) && decide ((Z.map Prod.snd).Nodup) &&
  Z.all fun z => decide (1 ≤ z.1 ∧ z.1 ≤ X ∧ 1 ≤ z.2 ∧ z.2 ≤ Y)

def cutOk (X Y : ℤ) (V : ℤ → ℤ) : Bool := V (-X) == X && V Y == 0 && (rangeI (-X) (Y - 1)).all fun s => V (s + 1) == V s || V (s + 1) == V s - 1

/-- The spans are found at the keys of the points and next to them. -/
def spanOf (S : S7) (Z' : List Point) (z : Point) (p : Point) : Span :=
  let js := ((p.2 :: S.Y :: ((z :: S.Z).map Prod.snd)).filter fun j => decide (p.2 ≤ j)).mergeSort
  let ds := js.filter fun j => score S.Z p (S.X, j) != score Z' p (S.X, j)
  match ds.head? with
  | none => none
  | some a =>
    let b := match js.filter (fun j => decide (ds.getLastD 0 < j)) with | [] => S.Y + 3 | j :: _ => j - 1
    some (if a = p.2 then a - 5 else a, b)

def side : SideOps S7 where
  build n T X Y v src Z := ⟨⟨X, Y, src, Z, fun s => (v s).val, T, 0,
    gridOk X Y Z && cutOk X Y (fun s => (v s).val) && decide (src.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2) &&
    decide (X + Y ≤ n ∧ src.length ≤ n) && (src.all fun p => (v (p.2 - p.1)).val == p.1 && decide (0 ≤ p.1 ∧ p.1 ≤ X ∧ 0 ≤ p.2 ∧ p.2 ≤ Y)) &&
    Z.all fun z => decide ((v (z.2 - z.1)).val < z.1) && src.all fun p => z.1 != p.1 && z.2 != p.2⟩, 0⟩
  read S i j := ⟨let p := S.src.getD i (0, 0); if S.ok && i < S.src.length && decide (p.2 ≤ j ∧ j ≤ S.Y) then score S.Z p (S.X, j) else -77, 0⟩
  toggle S z := ⟨
    let Z' := if S.Z.contains z then S.Z.erase z else ins z S.Z
    ({ S with Z := Z', age := S.age + 1,
              ok := S.ok && decide (S.age < S.T) && gridOk S.X S.Y (if S.Z.contains z then S.Z else Z') && decide (S.v (z.2 - z.1) < z.1) },
      S.src.map (spanOf S Z' z)), 0⟩

structure S5 where
  X : ℤ
  Y : ℤ
  Z : List Point
  P : ℤ → ℤ
  Q : ℤ → ℤ
  ok : Bool

/-- The cells with the labels of some points, for the lowest and the highest cut. -/
def cellsOf (S : S5) (G Z : List Point) : List (ℤ × ℤ) :=
  let es := G.flatMap fun z => [-z.1, z.2 - 1]
  let cs := G.flatMap fun z => [z.2 - S.X - 1, S.Y - z.1]
  es.flatMap fun e => (cs.filter fun c => raw (mat S.P S.Q Z) e c == 1).map fun c => (e, c)

def strip : StripOps S5 where
  build n X Y p q Z := ⟨(⟨X, Y, Z, fun s => (p s).val, fun s => (q s).val,
    gridOk X Y Z && cutOk X Y (fun s => (p s).val) && cutOk X Y (fun s => (q s).val) &&
    decide (X + Y ≤ n) && Z.all fun z => decide (Past (fun s => (p s).val) z ∧ ¬ Past (fun s => (q s).val) z)⟩, []), 0⟩
  read S s t := ⟨if S.ok && decide (-S.X ≤ s ∧ s ≤ S.Y ∧ -S.X ≤ t ∧ t ≤ S.Y) then mat S.P S.Q S.Z s t else -77, 0⟩
  toggle S z := ⟨
    let Z' := if S.Z.contains z then S.Z.erase z else ins z S.Z
    let G := if S.Z.contains z then S.Z else Z'
    let A := cellsOf S G S.Z
    let B := cellsOf S G Z'
    ({ S with Z := Z', ok := S.ok && gridOk S.X S.Y G && decide (Past S.P z ∧ ¬ Past S.Q z) },
      (A.flatMap fun x => (B.filter fun y => y.1 == x.1 && y.2 != x.2).map fun y => (x.1, x.2, y.2)).reverse, []), 0⟩

/-! ### One run -/

def next (g : ℕ) : ℕ := (g * 1103515245 + 12345) % 2147483648
def pick (g k : ℕ) : ℕ := g / 65536 % k

structure Count where
  legs : ℕ := 0
  events : ℕ := 0
  upper : ℕ := 0
  vacated : ℕ := 0
  front : ℕ := 0
  after : ℕ := 0
  bands : ℕ := 0
  peak : ℕ := 0
  short : ℕ := 0
  bad : ℕ := 0
  deriving Repr

def Count.err (c : Count) (b : Bool) : Count := if b then c else { c with bad := c.bad + 1 }

def ptsOf (w : Win) (l r : ℤ) (X : List Point) : List Point := X.filter fun z => decide (l < z.1 ∧ z.1 ≤ r) && decide (w.Holds z.2)

def bandAt (b : Band) (i : ℤ) : Bool := (b.r0.all fun c => decide (c ≤ i)) && decide (i ≤ b.r1)
def bandCol (b : Band) (j : ℤ) : Bool := decide (b.c0 ≤ j) && b.c1.all fun c => decide (j ≤ c)

/-- Readings, for all pivots, thresholds and columns. -/
def readings (n : ℕ) (l r : ℤ) (w : Win) (ps X : List Point) {σ τ : Type} (O : LegOps σ) (Q : ShortOps τ) (s : σ) (q : τ)
    (c : Count) : Count := Id.run do
  let mut c := c
  let vals := rangeI (-n - 3) (n + 3)
  for t in List.range ps.length do
    let p := ps.getD t (0, 0)
    for i in vals do
      if i ≤ p.2 ∧ w.Covers i p.2 then c := { c with legs := c.legs + 1 }.err ((O.readF s t i).val == score X (l, i) p)
      if p.2 ≤ i ∧ w.Covers p.2 i then c := { c with legs := c.legs + 1 }.err ((O.readB s t i).val == score X p (r, i))
  for i in vals do
    for j in vals do
      if i ≤ j ∧ w.Covers i j then c := c.err ((Q.read q i j).val == score X (l, i) (r, j))
  return c

def run {σ τ : Type} (ops : ℕ → ℕ → ℤ → ℤ → LegOps σ) (sh : ℕ → ℤ → ℤ → ShortOps τ) (seed cases edits : ℕ) : Count := Id.run do
  let mut c : Count := {}
  let mut g := seed
  for _ in List.range cases do
    g := next g; let M := 1 + pick g 5
    let n := 5; g := next g; let l : ℤ := (pick g 7 : ℤ) - 3; let r := l + M
    let mut X : List Point := []
    for x in List.range (M + 2) do
      g := next g; if pick g 6 > 0 then
        g := next g; X := X ++ [(l + x, [-5, -1, 0, 1, 2, 5].getD (pick g 6) 0)]
    g := next g; let a : ℤ := (pick g 5 : ℤ) - 3; g := next g; let b := max (a + 1) (2 - pick g 3)
    g := next g; let w : Win := ⟨if pick g 2 = 0 then none else some a, if pick (next g) 2 = 0 then none else some b, 0⟩
    let W := ptsOf w l r X
    g := next g; let k := pick g 8 / 2
    let rk := fun z : Point => lis ((W.filter fun p => decide (p.1 ≤ z.1 ∧ p.2 < z.2)).map Prod.snd)
    let ps := (if k = 3 then [] else W.filter fun z => rk z == k).reverse
    let O := ops 9 n l r; let Q := sh n l r
    let mut s := (O.build w W ps).val
    let mut q := (Q.build w W).val
    c := readings n l r w ps X O Q s q c
    for _ in List.range edits do
      g := next g; let x := l + 1 + pick g M; g := next g; let y : ℤ := [-5, -1, 0, 1, 2, 5].getD (pick g 6) 0
      let old := X.filter (·.1 == x)
      let z := old.headD (x, y)
      if w.Holds z.2 then
        let add := old.isEmpty
        let X' := if add then ins z X else X.erase z
        let lo := if add then X else X'; let hi := if add then X' else X
        let e := (O.event s z add).val; let f := (Q.event q z add).val
        let high := ps.any fun p => decide (p.1 < z.1 ∧ p.2 < z.2)
        let free := add && ps.any fun p => p.1 == z.1 && p.2 != z.2
        c := { c with events := c.events + 1, upper := c.upper + high.toNat, vacated := c.vacated + free.toNat }
        c := { c with bands := c.bands + f.2.2.length, peak := max c.peak f.2.2.length }
        c := readings n l r w ps X O Q e.1 f.1 c
        c := readings n l r w ps X' O Q e.2.1 f.2.1 c
        c := c.err (e.2.2.length == ps.length)
        let vals := rangeI (-n - 3) (n + 3)
        for t in List.range ps.length do
          let p := ps.getD t (0, 0); let o := e.2.2.getD t (none, none)
          for i in vals do
            if i ≤ p.2 ∧ w.Covers i p.2 then
              let d := score hi (l, i) p != score lo (l, i) p
              c := { c with front := c.front + (if d then 1 else 0) }.err (d == o.1.any (bandAt · i))
            if p.2 ≤ i ∧ w.Covers p.2 i then
              let d := score hi p (r, i) - score lo p (r, i)
              c := { c with after := c.after + d.toNat }.err (d == bump o.2 i)
        for i in vals do
          for j in vals do
            if i ≤ j ∧ w.Covers i j then
              let d := score hi (l, i) (r, j) != score lo (l, i) (r, j)
              c := { c with short := c.short + (if d then 1 else 0) }.err (d == f.2.2.any fun b => bandCol b j && bandAt b i)
        c := c.err (decide (f.2.2.Pairwise fun b b' => ∃ x ∈ b.c1, x < b'.c0))
        c := c.err (f.2.2.all fun b => match b.r0 with
          | none => w.a.isNone
          | some x => w.a == some x || (decide (w.Holds x) && hi.any fun z => decide (l < z.1 ∧ z.1 ≤ r ∧ z.2 = x)))
        s := e.2.1; q := f.2.1; X := X'
  return c

/-- Planted errors: a frame with too few values, and the moves of a deletion read as those of an insertion. -/
def legBad (T n : ℕ) (l r : ℤ) : LegOps (Face S7) :=
  let F : Frame := ⟨r - l, n - 1, l⟩
  ⟨fun _ => legBuildS side T n F, legFrontS side F, legBackS side F, fun s z _ => legEventS side F s z⟩

def shortBad (n : ℕ) (l r : ℤ) : ShortOps (Whole S5) :=
  let F := frame n l r
  ⟨shortBuildS strip n F, shortReadS strip F, fun s z _ => shortEventS strip F s z true⟩

/-- Print the line; fail if it is not as expected. -/
def say (line : String) (ok : Bool) : IO Unit := do
  IO.println line
  unless ok do throw <| IO.userError s!"NOT AS EXPECTED: {line}"

#eval show IO Unit from do
  let c := run (legOps side) (shortOps strip) 1 400 8
  say s!"{(repr c).pretty (width := 1000)}" (c.bad == 0 && c.events > 1000 && c.upper > 50 && c.vacated > 50 && c.front > 1000 && c.after > 200 &&
    c.bands > 1000 && c.short > 10000)
  let b := (run legBad (shortOps strip) 1 60 5).bad
  say s!"planted, a frame with too few values: {b} errors" (b > 0)
  let b := (run (legOps side) shortBad 1 60 5).bad
  say s!"planted, a deletion read as an insertion: {b} errors" (b > 0)
  IO.println "CUBE FACE OK"

end DynLIS.CubeBlock.K9.Test
