import RangeLIS.Curve.RIndexDefs

/-!
 Runs of the programs of R1 on random signed rectangles, against direct scans (not a proof).  Planted errors: (1) equal corners are not cancelled; (2) the count of mixed differences is not tested; (3) (4) the first column, the first row is not tested; (5) a comparison with `D = 0` that flags every box which is not a point.

**Paper:** `lem:signed`, `lem:history`.
-/
set_option autoImplicit false
namespace RangeLIS.Curve.Try
open Steps

def rnd' (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

/-- random rectangles; every third one is taken away again by the next, or continued by a neighbour, so that sums cancel -/
def rects (seed R C u : Nat) : List Rect × Nat := Id.run do
  let mut s := seed; let mut L : List Rect := []
  for i in [0:u] do
    s := rnd' s; let a := (s/65536) % R; s := rnd' s; let b := a + (s/65536) % (R - a)
    s := rnd' s; let c := (s/65536) % C; s := rnd' s; let d := c + (s/65536) % (C - c)
    s := rnd' s; let v : Int := ((s/65536) % 3 : Nat) - 1
    L := L ++ [(⟨a, b, c, d⟩, v)]
    if i % 3 = 0 then L := L ++ [(⟨a, b, c, d⟩, -v)]
    if i % 3 = 1 ∧ b + 1 < R then L := L ++ [(⟨b + 1, R - 1, c, d⟩, v)]
  return (L, s)

def scan (D : Int → Int → Int) (b : Box) : Option Int := Id.run do
  let v := D b.r₁ b.c₁
  for i in [0:(b.r₂ + 1 - b.r₁).toNat] do
    for j in [0:(b.c₂ + 1 - b.c₁).toNat] do
      if D (b.r₁ + i) (b.c₁ + j) ≠ v then return none
  return some v

def val (rs : List Rect) (p j : Int) : Int := (rs.map fun x => if (x.1.r₁ ≤ p ∧ p ≤ x.1.r₂) ∧ x.1.c₁ ≤ j ∧ j ≤ x.1.c₂ then x.2 else 0).sum

/-- the program with a planted error; `0`: without -/
def build (e : Nat) (R C : Int) (rs : List Rect) : RectIndex :=
  let A := (rectsT 0 (R - 1) 0 (C - 1) rs).val
  if e = 1 then { A with cnt := (rSweepT 0 (R - 1) 0 (C - 1) ((cornersT rs).val.map fun x => (x.1, x.2.1, C - 1, 1))).val } else A

def tst (e : Nat) (A : RectIndex) (b : Box) : Steps (Option Int) := do
  let W ← A.rows.atT b.r₁
  let U ← A.cols.atT b.c₁
  let X ← A.cnt.atT b.r₁
  let Y ← A.cnt.atT b.r₂
  match W, U, X, Y with
  | some W, some U, some X, some Y => do
    let f ← W.flatT b.c₁ b.c₂
    let g ← U.flatT b.r₁ b.r₂
    let y₂ ← Y.getT b.c₂
    let y₁ ← Y.getT b.c₁
    let x₂ ← X.getT b.c₂
    let x₁ ← X.getT b.c₁
    if (f = true ∨ e = 4) ∧ (g = true ∨ e = 3) ∧ (y₂ - y₁ - x₂ + x₁ = 0 ∨ e = 2) then
      let v ← W.getT b.c₁
      return some v
    else return none
  | _, _, _, _ => return none

def test (e : Nat) (A : RectIndex) : BoxTest := if e = 0 then A.testT else tst e A

def zeroFlag : BoxTest := fun b => return if b.r₁ = b.r₂ ∧ b.c₁ = b.c₂ then some 0 else none

/-- (wrong, boxes, constant boxes, list boxes, flagged) -/
def one (e : Nat) (seed R C u : Nat) : Nat × Nat × Nat × Nat × Nat := Id.run do
  let (rs, s₀) := rects seed R C u
  let A := build e R C rs
  let mut bad := 0; let mut n := 0; let mut c := 0
  for a in [0:R] do for b in [a:R] do for x in [0:C] do for y in [x:C] do
    let want := scan (val rs) ⟨a, b, x, y⟩
    n := n + 1
    if want.isSome then c := c + 1
    if (test e A ⟨a, b, x, y⟩).val ≠ want then bad := bad + 1
    if (A.readT a x).val ≠ val rs a x then bad := bad + 1
  -- a sum of three comparisons on ordered boxes, some repeated
  let (rs', s₁) := rects s₀ R C (u % 2)
  let (rs'', s₂) := rects s₁ R C (u % 3)
  let As := ([rs, rs', rs''].map fun r => test e (build e R C r)) ++ (if e = 5 then [zeroFlag] else [])
  let D := fun p j => val rs p j + val rs' p j + val rs'' p j
  let mut s := s₂; let mut p := 0; let mut j := 0; let mut L : List Box := []; let mut pts : List (Int × Int) := []
  for _ in [0:9] do
    s := rnd' s; let h := (s/65536) % 3; s := rnd' s; let w := (s/65536) % 3
    if p + h < R ∧ j + w < C then L := L ++ [⟨p, p+h, j, j+w⟩]; pts := pts ++ [((p:Int),(j:Int))]
    if s % 4 = 0 then L := L ++ ((L.drop (L.length - 1)).filter fun b => b.r₁ = b.r₂ ∧ b.c₁ = b.c₂) -- in an ordered list only points repeat
    s := rnd' s; p := p + h + (s/65536) % 2; s := rnd' s; j := j + w + (s/65536) % 2
    if p ≥ R then p := R - 1
    if j ≥ C then j := C - 1
  let r := ((sumScreen As).test L).val
  let mut fl := 0
  if r.length ≠ L.length then bad := bad + 1
  for (b, o) in L.zip r do
    match o with
    | some v => if scan D b ≠ some v then bad := bad + 1
    | none =>
      fl := fl + 1
      if ([rs, rs', rs''].all fun q => (scan (val q) b).isSome) then bad := bad + 1
  -- the bound of the statement; every rectangle with a value `1`, `-1` is one mask.
  let k := ((rs ++ rs' ++ rs'').filter fun x => x.2 ≠ 0).length
  if fl > 2 * k then bad := bad + 1
  if ((sumScreen As).points pts).val ≠ pts.map fun x => D x.1 x.2 then bad := bad + 1
  return (bad, n, c, L.length, fl)

def runs (e : Nat) : Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut t := (0,0,0,0,0)
  for s in [1:120] do
    let (a,b,c,d,f) := one e (s*7919+3) (1 + s % 5) (1 + s/5 % 6) (s % 6)
    t := (t.1 + a, t.2.1 + b, t.2.2.1 + c, t.2.2.2.1 + d, t.2.2.2.2 + f)
  return t

#eval (List.range 6).map runs
end RangeLIS.Curve.Try
