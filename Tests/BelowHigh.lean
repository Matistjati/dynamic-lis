module

public import RangeLIS.BelowHalf.HighTermDefs
public import Tests.Lib.BelowRouteToy
public meta import RangeLIS.BelowHalf.HighTermDefs
public meta import Tests.Lib.BelowRouteToy

/-!
# Tests of a high term with marks on two levels

Pieces and vectors by brute force (`Tests/Lib/BelowRouteToy.lean`), small numbers.

1. `levels`: the program with one layer for each rank. After every edit all vectors at all cuts of **both levels**, all present points of the pieces, the numbers of `FamAt`, and every answer against
   the best way through a mark. Controls that must be noticed (`bad`): 1 the changes from inside are lost; 2 the inner families are never changed; 3 the changes from inside in the wrong order.
   Counters: `inside`: marks strictly inside of a main piece; `enter`: changes that come from inside and enter a later main piece; `freshIn`, `freshMain`: new installations with names.
2. `run`: `highOps` with the layers of the words. The answer is the best way through a mark, and the score whenever one layer attains it. Control: the layers of other words.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame.HighTests

open Steps WaveLIS
open Route (Start Family Duo Layer High pushInner turnS)
open Route.Toy (Tab Ver Name kit)

/-! ### Grids, points, oracle -/

def oracle : Start (List Point × List Point) Tab where
  build ps Z := return (ps, Z)
  root hi o i p x := return if o.1[i]? = some p then Tab.of p.2 hi (strip o.2 p.1 x p.2) else default

def rnd (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

/-- A toggle in the span `(lo, hi]` of the grid with `k` columns; heights stay different. -/
def toggle (k : ℕ) (lo hi : ℤ) (Z : List Point) (r : ℕ) : Option (Point × Bool) :=
  let x : ℤ := 2 * (r / 64 % k : ℕ) + 2
  match Z.find? (·.1 = x) with
  | some z => some (z, false)
  | none => let y : ℤ := 2 * (r / 4096 % k : ℕ) + 2; if Z.any (·.2 = y) ∨ y ≤ lo ∨ hi < y then none else some ((x, y), true)

def act (Z : List Point) (z : Point) (up : Bool) : List Point :=
  if up then (Z.filter fun p => decide (p.1 < z.1)) ++ z :: Z.filter fun p => decide (z.1 < p.1) else Z.erase z

def start (k : ℕ) (lo hi : ℤ) : ℕ → ℕ → List Point → List Point × ℕ
  | 0, r, Z => (Z, r)
  | m + 1, r, Z => start k lo hi m (rnd r) (match toggle k lo hi Z r with | some (z, up) => act Z z up | none => Z)

/-- Decreasing blocks: large layers. -/
def falling (k b : ℕ) (lo hi : ℤ) : List Point :=
  ((List.range k).map fun (x : ℕ) => (((2 * x + 2 : ℕ) : ℤ), ((2 * (x / b * b + (b - 1 - x % b)) + 2 : ℕ) : ℤ))).filter fun p => decide (lo < p.2 ∧ p.2 ≤ hi)

/-! ### Both levels -/

/-- Every vector of the family is right for the points `Z`; `X` is its last column. -/
def famOk (R : Family Tab Ver Name) (Z : List Point) (X : ℤ) : Bool :=
  (R.lines.all fun L =>
    let vec (x : ℤ) := Tab.of L.src.2 R.hi (strip Z L.src.1 x L.src.2)
    L.run.out == vec X && L.run.cells.length == (R.slabs.filter fun s => decide (L.src.1 ≤ s.a)).length &&
      (L.run.cells.zip (R.slabs.filter fun s => decide (L.src.1 ≤ s.a))).all fun c => c.1.b == c.2.b && c.1.inp == vec c.2.a && c.1.name.w == vec c.2.a) &&
  R.slabs.all fun s => (s.pts.list).val == (Route.Frame.mk s.a s.b R.lo R.hi).box Z && s.ver.Z == (Route.Frame.mk s.a s.b R.lo R.hi).box Z

/-- `h`: a main cut at every `h`-th mark; `g'`: the pieces by width; `T`: the lifetime. -/
def duoOk (h g' T : ℕ) (D : Duo Tab Ver Name) (ps Z : List Point) (X : ℤ) : Bool :=
  famOk D.main Z X && D.main.lines.map (·.src) == ps && D.inner.length == D.main.slabs.length && D.main.slabs.length ≤ g' + ps.length / h && D.main.slabs.all (·.age < T) &&
    (D.main.slabs.zip D.inner).all fun s => famOk s.2 Z s.1.b && s.2.lines.map (·.src) == ps.filter (fun p => decide (s.1.a < p.1 ∧ p.1 < s.1.b)) &&
      s.2.lines.length < h && s.2.slabs.length == s.2.lines.length + 1 && s.2.slabs.all (·.age < T)

structure Count where
  runs : ℕ := 0
  edits : ℕ := 0
  inside : ℕ := 0
  mostIn : ℕ := 0
  enter : ℕ := 0
  freshIn : ℕ := 0
  freshMain : ℕ := 0
  asked : ℕ := 0
  bad : ℕ := 0
deriving Repr

/-- The program (0) and the controls. -/
def pushV (v T : ℕ) (D : Duo Tab Ver Name) (z : Point) (up : Bool) : Duo Tab Ver Name :=
  let r := (pushInner kit T z up D.main.slabs D.inner).val
  match v with
  | 0 => (D.push kit T z up).val
  | 1 => ⟨(D.main.push kit T z up []).val.1, r.1⟩
  | 2 => ⟨(D.main.push kit T z up r.2).val.1, D.inner⟩
  | _ => ⟨(D.main.push kit T z up r.2.reverse).val.1, r.1⟩

def count (C : Count) (D D' : Duo Tab Ver Name) (T : ℕ) (z : Point) (up : Bool) (X : ℤ) : Count :=
  let here := (D.main.slabs.zip D.inner).filter fun s => decide (s.1.a < z.1 ∧ z.1 ≤ s.1.b)
  let here' := (D'.main.slabs.zip D'.inner).filter fun s => decide (s.1.a < z.1 ∧ z.1 ≤ s.1.b)
  let ws := (pushInner kit T z up D.main.slabs D.inner).val.2
  { C with
    inside := C.inside + (D.inner.map (·.lines.length)).sum
    mostIn := max C.mostIn ((D.inner.map (·.lines.length)).foldl max 0)
    enter := C.enter + if here.all (·.1.b < X) then (ws.filter fun e => decide (e.lo ≤ e.hi)).length else 0
    freshIn := C.freshIn + (here'.map fun s => (s.2.slabs.filter fun p => decide (p.a < z.1 ∧ z.1 ≤ p.b ∧ p.age = 0) && s.2.lines.any fun L => decide (L.src.1 ≤ p.a)).length).sum
    freshMain := C.freshMain + (here'.filter fun s => decide (s.1.age = 0) && D'.main.lines.any fun L => decide (L.src.1 ≤ s.1.a)).length }

def levels (v k T R : ℕ) (d m : ℕ) (Z₀ : List Point) (lo hi : ℤ) (seed : ℕ) (C : Count) : Count := Id.run do
  let X : ℤ := 2 * k
  let g' := (2 * k + d - 1) / d
  let mut C := { C with runs := C.runs + 1 }
  let mut Z := Z₀
  let mut r := seed
  let H := (strip Z 0 X lo hi).toNat
  let Ls := (List.range H).map fun h => (BelowHalf.level Z (h + 1)).reverse
  let mut Q := (High.build kit oracle R d X X lo hi Z Ls).val
  for (L, ps) in Q.layers.zip Ls do
    if !(duoOk (R * R) g' T L.fwd ps Z X && duoOk (R * R) g' T L.rot (ps.reverse.map (turnV X X)) (turnS X X Z).val X) then C := { C with bad := C.bad + 1 }
  for _ in List.range m do
    r := rnd r
    match toggle k lo hi Z r with
    | none => pure ()
    | some (z, up) =>
      Z := act Z z up
      let Q' := if v = 0 then (High.push kit T Q z up).val else ⟨Q.X, Q.Y, Q.layers.map fun L => ⟨pushV v T L.fwd z up, pushV v T L.rot (turnP X X z) up⟩⟩
      C := { C with edits := C.edits + 1 }
      for (L, L') in Q.layers.zip Q'.layers do
        C := count (count C L.fwd L'.fwd T z up X) L.rot L'.rot T (turnP X X z) up X
      Q := Q'
      let Zr := (turnS X X Z).val
      for (L, ps) in Q.layers.zip Ls do
        if !(duoOk (R * R) g' T L.fwd ps Z X && duoOk (R * R) g' T L.rot (ps.reverse.map (turnV X X)) Zr X) then C := { C with bad := C.bad + 1 }
      for i in List.range ((hi - lo).toNat / 2 + 1) do
        for j in List.range ((hi - lo).toNat / 2 + 1) do
          let i : ℤ := lo + 2 * i
          let j : ℤ := lo + 2 * j
          if i ≤ j then
            let best := (Ls.flatten.filter fun p => i ≤ p.2 ∧ p.2 ≤ j).foldl (fun v p => max v (through Z 0 X p i j)) 0
            C := { C with asked := C.asked + 1 }
            if (High.ask kit Q i j).val ≠ best then C := { C with bad := C.bad + 1 }
  return C

def rep (N : ℕ) (f : ℕ → Count → Count) : Count := (List.range N).foldl (fun C n => f (rnd (rnd (7919 * n + 13))) C) {}

/-- Three kinds of grids: random, large layers, large layers in a part of the heights. -/
def mix (v s : ℕ) (C : Count) : Count :=
  levels v 6 2 2 5 8 (start 6 0 12 18 s []).1 0 12 s <| levels v 7 2 2 8 8 (falling 7 7 0 14) 0 14 s <| levels v 8 3 1 6 8 (falling 8 4 0 16) 0 16 s <| levels v 8 1 2 16 5 (falling 8 8 2 14) 2 14 s C

/-! ### The operations -/

def ops : TermOps := highOps ⟨fun _ => kit, fun _ => oracle⟩

structure Seen where
  asked : ℕ := 0
  sure : ℕ := 0
  marks : ℕ := 0
  top : ℕ := 0
  inside : ℕ := 0
  bad : ℕ := 0
  wrong : ℕ := 0
deriving Repr

def run (other : Bool) (k R : ℕ) (lo hi : ℤ) (d words m : ℕ) (Z₀ : List Point) (seed : ℕ) (S : Seen) : Seen := Id.run do
  let X : ℕ := 2 * k
  let mut S := S
  let mut Z := Z₀
  let mut r := seed
  let ws := (List.range words).map fun q => rnd (rnd (seed + 31 * q)) / 4096
  let env : Env := ⟨k, R, X, ws, 8, 1, d, 100⟩
  let en : Entry := ⟨0, ⟨.high, lo, lo, hi, hi⟩, Z⟩
  let Ls := (layersS 8 (if other then ws.map (· + 1) else ws) Z).val.2
  let mut Q : High Tab Ver Name := (ops.build env en).val
  for _ in List.range m do
    r := rnd r
    match toggle k lo hi Z r with
    | none => pure ()
    | some (z, up) =>
      Z := act Z z up
      Q := (ops.edit env Q z up).val
      S := { S with inside := S.inside + (Q.layers.map fun L => ((L.fwd.inner ++ L.rot.inner).map (·.lines.length)).sum).sum }
      for i in List.range (hi - lo + 1).toNat do
        for j in List.range (hi - lo + 1).toNat do
          let i : ℤ := lo + i
          let j : ℤ := lo + j
          if i ≤ j then
            let best := (Ls.flatten.filter fun p => i ≤ p.2 ∧ p.2 ≤ j).foldl (fun v p => max v (through Z 0 X p i j)) 0
            let sure := Ls.any fun L => decide (Attains Z 0 X L i j)
            let v := (ops.ask env Q i j).val
            S := { S with asked := S.asked + 1, sure := S.sure + if sure then 1 else 0, top := max S.top (strip Z 0 X lo hi).toNat, marks := max S.marks (Ls.foldl (fun v L => max v L.length) 0),
                          bad := S.bad + if v = best then 0 else 1, wrong := S.wrong + if sure && v ≠ strip Z 0 X i j then 1 else 0 }
  return S

def runs (other : Bool) (words : ℕ) : Seen := (List.range 5).foldl (fun S n =>
  let s := rnd (rnd (7919 * n + 13))
  run other 6 1 0 12 5 words 8 (start 6 0 12 18 s []).1 s <| run other 7 2 0 14 9 words 8 (falling 7 4 0 14) s S) {}

def need (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError s!"FAILED: {msg}"

#eval show IO Unit from do
  let c := rep 12 (mix 0)
  IO.println s!"both levels: {repr c}"
  need (c.bad = 0) "a level of a high term"
  need (200 ≤ c.edits ∧ 1000 ≤ c.inside ∧ 2 ≤ c.mostIn ∧ 20 ≤ c.enter ∧ 20 ≤ c.freshIn ∧ 20 ≤ c.freshMain ∧ 1000 ≤ c.asked) "not exercised"
  for (v, s) in [(1, "the changes from inside are lost"), (2, "the inner families are never changed"), (3, "the changes from inside in the wrong order")] do
    let c := rep 2 (mix v)
    IO.println s!"planted: {s}, {c.bad} wrong"
    need (0 < c.bad) s!"NOT NOTICED: {s}"

#eval show IO Unit from do
  let a := runs false 2
  IO.println s!"the operations: {repr a}"
  need (a.bad = 0 ∧ a.wrong = 0) "a high term"
  need (1000 ≤ a.sure ∧ a.sure < a.asked ∧ 2 ≤ a.marks ∧ 2 ≤ a.top ∧ 0 < a.inside) "not exercised"
  let b := runs true 1
  IO.println s!"planted: the layers of other words, {repr b}"
  need (0 < b.bad ∧ 0 < b.wrong) "NOT NOTICED: the layers of other words"

#eval IO.println "BELOW High OK"

end RangeLIS.BelowHalf.Frame.HighTests
