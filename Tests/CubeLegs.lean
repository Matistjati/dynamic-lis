module

public import RangeLIS.CubeBlock.LegsProg
public import RangeLIS.CubeBlock.WaveDefs
public meta import RangeLIS.CubeBlock.LegsProg
public meta import RangeLIS.CubeBlock.WaveDefs

/-!
# The legs of a side against brute force

Run: `lake build Tests.CubeLegs`, 10 s.

The programs of `Legs*.lean` with brute-force stores, snapshots, strips and selectors, and with the wave of `Wave*.lean`. The selector keeps tables of the
scores that it saw at `build`, `source` and `strip`; a probe compares them with the eyes and gives a wrong answer if they differ, so a missing
or wrong call is seen. Random cuts `V`, sources on `V`, points past `V`; then random insertions and deletions, also at coordinates of
sources. After each: all reads and all spans against scores. Printed: numbers of operations, of insertions, of answers, of spans that are
not empty, of stages, of points in a later strip, and of errors. Planted errors: moves in the wrong direction, a wave that forgets to pass,
sources not repaired.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K8.Test

open WaveLIS DirectLIS CubeOuter RangeLIS Steps

def next (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648
def rnd (s k : ℕ) : ℕ := (s / 65536) % k
def rng (a b : ℤ) : List ℤ := (List.range (b - a + 1).toNat).map fun (k : ℕ) => a + k

/-- `score`, by dynamic programming. -/
def sc (Z : Grid) (p q : Point) : ℤ :=
  let l := (Z.filter (WaveLIS.interior p q)).foldl (fun (l : List (ℤ × ℤ)) z =>
    (z.2, 1 + (l.foldl (fun m x => if x.1 < z.2 then max m x.2 else m) 0)) :: l) []
  l.foldl (fun m x => max m x.2) 0

def matF (P Q : ℤ → ℤ) (Z : Grid) (s t : ℤ) : ℤ :=
  let u := vertex P s; let v := vertex Q t
  if u ≤ v then sc Z u v else - max 0 (u.1 - v.1) - max 0 (u.2 - v.2)

abbrev Table := Array (Array ℤ)
def tab (f : ℤ → ℤ → ℤ) (l r : List ℤ) : Table := (l.map fun s => (r.map fun t => f s t).toArray).toArray
def Table.at (T : Table) (i j : ℕ) : ℤ := (T.getD i #[]).getD j 0

def domB : DomOps (List (ℤ × ℤ × ℤ)) := ⟨fun _ => pure [], fun d e c v => pure ((e, c, v) :: d),
  fun d s t => pure (d.foldl (fun x m => if m.1 < s ∧ m.2.1 < t then x + m.2.2 else x) 0)⟩

def snapB : SnapOps (List Point × Grid) := ⟨fun _ s Z => pure (s, Z), fun s i v => pure (sc s.2 (s.1.getD i (0, 0)) v)⟩

structure StripB where
  X : ℤ
  Y : ℤ
  P : Array ℤ
  Q : Array ℤ
  Z : Grid
  M : Table

def cell (X Y : ℤ) (M : Table) (e : ℤ) : ℤ := ((rng (-X) (Y - 1)).find? fun c =>
  let i := (e + X).toNat; let j := (c + X).toNat
  M.at (i + 1) (j + 1) + M.at i j - M.at i (j + 1) - M.at (i + 1) j == 1).getD 0

def stripB (flip : Bool) : StripOps StripB where
  build _ X Y p q Z :=
    let P := ((rng (-X) Y).map fun s => (p s).val).toArray; let Q := ((rng (-X) Y).map fun s => (q s).val).toArray
    let pf := fun s : ℤ => P.getD (s + X).toNat 0; let qf := fun s : ℤ => Q.getD (s + X).toNat 0
    let M := tab (matF pf qf Z) (rng (-X) Y) (rng (-X) Y)
    let lab := fun e => if pf (e + 1) < pf e then Z.any fun z => z.1 == pf e else Z.any fun z => z.2 == pf e + e + 1
    pure (⟨X, Y, P, Q, Z, M⟩, ((rng (-X) (Y - 1)).filter lab).map fun e => (e, cell X Y M e))
  read s i t := pure (s.M.at (i + s.X).toNat (t + s.X).toNat)
  toggle s z :=
    let V := rng (-s.X) s.Y; let E := rng (-s.X) (s.Y - 1)
    let pf := fun i : ℤ => s.P.getD (i + s.X).toNat 0; let qf := fun i : ℤ => s.Q.getD (i + s.X).toNat 0
    let Z' := if s.Z.contains z then s.Z.erase z else (z :: s.Z).mergeSort fun a b => decide (a.1 ≤ b.1)
    let M := tab (matF pf qf Z') V V
    let mv := (E.map fun e => (e, cell s.X s.Y s.M e, cell s.X s.Y M e)).filter fun m => m.2.1 != m.2.2
    let sees := fun u : Point => decide (u.1 < z.1 ∧ u.2 < z.2)
    let row := E.filter fun e => sees (vertex pf e) || sees (vertex pf (e + 1))
    let box := (row.map fun e => (e, cell s.X s.Y M e)).filter fun m => decide (z ≤ vertex qf m.2) || decide (z ≤ vertex qf (m.2 + 1))
    pure ({ s with Z := Z', M := M }, (if flip then mv.map swap else mv).reverse, box)

structure SelB where
  X : ℤ
  Y : ℤ
  src : List Point
  F : Table
  A : Table
  ok : Bool

def sees (o : Eyes) (X Y : ℤ) (src : List Point) : Table × Table × (ℕ → ℤ → Bool) :=
  let V := rng (-X) Y
  let P := (V.map fun s => (o.P s).val).toArray
  ((src.mapIdx fun i p => (V.map fun w => if p ≤ vertex (fun s => P.getD (s + X).toNat 0) w then (o.f i w).val else -1000).toArray).toArray,
    tab (fun w t => (o.A w t).val) V V, fun _ _ => true)

def selB (lazy : Bool) : SelOps SelB where
  build _ X Y o src _ := let (F, A, _) := sees o X Y src; pure ⟨X, Y, src, F, A, true⟩
  source o s i a b := if lazy then pure s else
    let (F, _, _) := sees o s.X s.Y s.src
    let new := (rng (-s.X) s.Y).map fun w => if a ≤ w ∧ w ≤ b then F.at i (w + s.X).toNat else s.F.at i (w + s.X).toNat
    pure { s with F := s.F.setIfInBounds i new.toArray, ok := s.ok && decide (-s.X ≤ a ∧ a ≤ b ∧ b ≤ s.Y) }
  strip o s _ _ _ := let (_, A, _) := sees o s.X s.Y s.src; pure { s with A := A }
  probe o s i t a b :=
    let (F, A, _) := sees o s.X s.Y s.src; let p := s.src.getD i (0, 0)
    let v := (rng (-s.X) s.Y).filter fun w => decide (a ≤ w ∧ w ≤ b) && decide (p ≤ vertex (fun u => (o.P u).val) w ∧
      vertex (fun u => (o.P u).val) w ≤ vertex (fun u => (o.Q u).val) t)
    let r := v.foldl (fun m w => let x := F.at i (w + s.X).toNat + A.at (w + s.X).toNat (t + s.X).toNat
      match m with | none => some x | some y => some (max x y)) (none : Option ℤ)
    pure (if F == s.F && A == s.A && s.ok then r else some 12345)

/-- A wave that says that nothing passes. -/
def deaf : WaveOps := ⟨fun _ _ _ _ _ _ _ _ => pure none, waveOps.edit⟩

structure Tally where
  ops : ℕ := 0
  ins : ℕ := 0
  reads : ℕ := 0
  spans : ℕ := 0
  stages : ℕ := 0
  late : ℕ := 0
  bad : ℕ := 0
  deriving Repr

/-- A random order; keys far from their place are rare if `tall`. -/
def shuffle (tall : Bool) (l : List ℤ) (s : ℕ) : List ℤ × ℕ := Id.run do
  let mut s := s; let mut a : List (ℕ × ℤ) := []
  for x in l do
    s := next s; a := (if tall then 100 * x.toNat + rnd s 300 else rnd s 1000, x) :: a
  return ((a.mergeSort fun x y => decide (x.1 ≤ y.1)).map Prod.snd, s)

def one (O : SideOps (Leg (List Point × Grid) StripB SelB (List (ℤ × ℤ × ℤ)))) (X Y T edits s₀ : ℕ) (T₀ : Tally) : Tally × ℕ := Id.run do
  let mut t := T₀; let mut s := s₀
  let mut x := X; let mut y := Y; let mut a : Array ℤ := #[(X : ℤ)]
  let tall := rnd s 4 != 0                             -- then the cut is near the origin and the points near the diagonal
  for _ in [0:X + Y] do
    s := next s
    if y == 0 || (x > 0 && if tall then x > 2 && rnd s 5 != 0 else rnd s (x + y) < x) then x := x - 1 else y := y - 1
    a := a.push (x : ℤ)
  let V : ℤ → ℤ := fun i => a.getD (i + X).toNat 0
  let mut src : List Point := []
  for i in rng (-X) Y do
    s := next s
    let v := vertex V i
    if rnd s 3 == 0 && src.all fun p => decide (v.1 < p.1 ∧ p.2 < v.2) then src := src ++ [v]
  let (ys, s') := shuffle tall (rng 1 Y) s; s := s'
  let mut Z : Grid := []
  for z in (rng 1 X).zip ys do
    s := next s
    if rnd s 8 != 0 && decide (Past V z) && src.all fun p => p.1 != z.1 && p.2 != z.2 then Z := Z ++ [z]
  let (n, XZ, YZ) := (X + Y, (X : ℤ), (Y : ℤ))
  let mut L := (O.build n T XZ YZ (fun i => pure (V i)) src Z).val
  t := { t with stages := t.stages + L.rest.length }
  for _ in [0:edits + 1] do
    for (p, i) in src.zipIdx do
      for j in rng p.2 Y do
        t := { t with reads := t.reads + 1 }
        unless (O.read L i j).val == sc Z p (XZ, j) do t := { t with bad := t.bad + 1 }
    s := next s; let u : ℤ := rnd s X + 1; s := next s; let w : ℤ := rnd s Y + 1; s := next s
    let z : Point := if rnd s 2 == 0 then Z.getD (rnd (next s) (Z.length + 1)) (u, w) else (u, w)
    if Past V z && (Z.contains z || Z.all fun p => p.1 != z.1 && p.2 != z.2) then
      let up := !Z.contains z
      let Z' := if up then (z :: Z).mergeSort fun a b => decide (a.1 ≤ b.1) else Z.erase z
      let r := (O.toggle L z).val
      let (lo, hi) := if up then (Z, Z') else (Z', Z)
      if r.2.length != src.length then t := { t with bad := t.bad + 1 }
      for ((p, i), o) in src.zipIdx.zip r.2 do
        if o.isSome then t := { t with spans := t.spans + 1 }
        for j in rng p.2 Y do
          let g : ℤ := match o with | none => 0 | some I => if I.1 ≤ j ∧ j ≤ I.2 then 1 else 0
          unless sc hi p (XZ, j) == sc lo p (XZ, j) + g && i < src.length do t := { t with bad := t.bad + 1 }
      if (cutS XZ YZ L.hi (z.2 - z.1)).val < z.1 then t := { t with late := t.late + 1 }
      L := r.1; Z := Z'; t := { t with ops := t.ops + 1, ins := t.ins + if up then 1 else 0 }
  return (t, s)

def run (O : SideOps (Leg (List Point × Grid) StripB SelB (List (ℤ × ℤ × ℤ)))) (X Y T edits cases seed : ℕ) : Tally := Id.run do
  let mut t : Tally := {}; let mut s := seed
  for _ in [0:cases] do
    let (t', s') := one O X Y T edits s t
    t := t'; s := s'
  return t

/-- Print the line; fail if it is not as expected. -/
def say (line : String) (ok : Bool) : IO Unit := do
  IO.println line
  unless ok do throw <| IO.userError s!"NOT AS EXPECTED: {line}"

#eval show IO Unit from do
  for (x, y, t, e, k, s) in [(5, 5, 1, 6, 60, 1), (8, 7, 1, 8, 15, 7), (7, 9, 2, 8, 15, 5)] do
    let c := run (legsOps domB snapB (selB false) (stripB false) waveOps) x y t e k s
    say s!"{(repr c).pretty (width := 1000)}" (c.bad == 0 && c.ops > 50 && c.ins > 20 && c.spans > 40 && c.stages > 4 && c.late > 4)
  let b := (run (legsOps domB snapB (selB false) (stripB true) waveOps) 5 5 1 6 60 1).bad
  say s!"planted, moves in the wrong direction: {b} errors" (b > 0)
  let b := (run (legsOps domB snapB (selB false) (stripB false) deaf) 5 5 1 6 60 1).bad
  say s!"planted, the wave does not pass: {b} errors" (b > 0)
  let b := (run (legsOps domB snapB (selB true) (stripB false) waveOps) 5 5 1 6 60 1).bad
  say s!"planted, sources not repaired: {b} errors" (b > 0)
  IO.println "CUBE LEGS OK"

end DynLIS.CubeBlock.K8.Test
