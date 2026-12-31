import RangeLIS.Short.CellsDefs

/-!
# Short proof: `crossOf` and `cellsWith` run on small cases, against brute force

The parts are replaced by toys that recompute their matrix from their own points (`toy`); so this tests the cells, the layers, what `crossOf` gives to its parts (points, turned grid, order of the sources, divider), the way of the commands, and `Side.mirror`.
`one seed` runs one unit through events and saves and compares after each command: each pair in exactly one term; reads of ordinary terms with `transfer`; legs of each layer with `legFirst`, `legSecond`; the screens (points and boxes); rows; marked terms; `ends`, `sites`; "low" and eq:loss at the birth.
-/

set_option autoImplicit false

namespace RangeLIS.Short.CrossTest

open RangeLIS.PaperText.Below (Ev)
abbrev P2 := PaperText.Below.Pt
open RangeLIS.Curve (legFirst legSecond Screen Entry)
open RangeLIS.Curve.Ind (Place Seed)
open RangeLIS.BelowHalf.Meet (Mat)

def rnd (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

def ins (c : P2) : List P2 → List P2
  | [] => [c]
  | d :: l => if c.1 < d.1 then c :: d :: l else d :: ins c l
def app (v : Ev) (Z : List P2) : List P2 := if v.ins then ins v.c Z else Z.filter fun d => decide (d ≠ v.c)

/-- A screen by brute force. -/
def exact (D : Mat) : Screen where
  points l := return l.map fun x => D x.1 x.2
  test l := return l.map fun b =>
    let c := D b.r₁ b.c₁
    if (List.range (b.r₂ - b.r₁ + 1).toNat).all fun i => (List.range (b.c₂ - b.c₁ + 1).toNat).all fun j => decide (D (b.r₁ + i) (b.c₁ + j) = c) then some c else none

/-- A part that computes everything again; `low`: the transfer, else the legs. -/
def toy (low : Bool) : SMaker where
  State := Given × List P2 × List P2
  birth G := return (G, G.Z, G.Z)
  act s _ c := match c with
    | .event v => return (s.1, s.2.1, app v s.2.2)
    | .finish => return s
    | .renew => return (s.1, s.2.2, s.2.2)
  side s :=
    let G := s.1
    let M : List P2 → Mat := fun Z => if low then transfer Z G.I.a G.I.b (Om G.sd.n) else legSecond Z G.I.b (source' G.src G.i₀) (Om G.sd.n)
    let D : Mat := fun p z => M s.2.2 p z - M s.2.1 p z
    ⟨fun p z => return M s.2.1 p z, fun p z => return M s.2.2 p z, exact D, fun b => do let r ← (exact D).test [b]; return r.headD none⟩

/-- A side against two matrices on `r₀ … r₁ × c₀ … c₁`: reads, all points of a staircase, the boxes between them. -/
def sideOk (s : Side) (r₀ r₁ c₀ c₁ : ℤ) (A B : Mat) : Bool := Id.run do
  let mut ok := true
  let R := (List.range (r₁ - r₀ + 1).toNat).map fun i => r₀ + (i : ℤ)
  let C := (List.range (c₁ - c₀ + 1).toNat).map fun i => c₀ + (i : ℤ)
  for p in R do
    for z in C do
      ok := ok && (s.old p z).val == A p z && (s.new p z).val == B p z
  if R ≠ [] ∧ C ≠ [] then
    -- a staircase
    let l : List (ℤ × ℤ) := (List.range (max R.length C.length)).map fun i => (min r₁ (r₀ + i), min c₁ (c₀ + i))
    ok := ok && (s.diff.points l).val == l.map fun x => B x.1 x.2 - A x.1 x.2
    let bs : List Curve.Box := (l.zip l.tail).map fun x => ⟨x.1.1, x.2.1, x.1.2, x.2.2⟩
    let t := (s.diff.test bs).val
    let t' := ((exact fun p z => B p z - A p z).test bs).val
    -- a still side may say more, never less
    ok := ok && t.length == bs.length && (t.zip t').all fun x => x.1 == x.2
  return ok

/-- One run; `(right, commands, layers with a pivot, low terms, marked terms, pairs that some layer misses, terms)`. -/
def one (seed M S' : ℕ) (g : Bool) (X n : ℕ) : Bool × List ℕ := Id.run do
  let mut s := rnd seed
  let mut Z : List P2 := []
  -- the slab `(a,b]`, the heights `(d,e]`; heights `1 … n` different; the points that are left out are free
  let a : ℤ := 1; let b : ℤ := X - 1; let d : ℤ := s / 65536 % 3; s := rnd s; let e : ℤ := n - s / 65536 % 3
  let mut hs := (List.range n).map fun i => ((i : ℤ) + 1)
  let up := s / 65536 % 3  -- how sorted
  for i in List.range X do
    s := rnd s
    let k := if up = 0 then s / 65536 % (max 1 hs.length) else s / 65536 % (min 3 (max 1 hs.length))
    let h := hs.getD k 0
    s := rnd s
    if h ≠ 0 ∧ s / 65536 % 5 ≠ 0 then
      hs := hs.filter fun y => decide (y ≠ h)
      if a < (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ b ∧ d < h ∧ h ≤ e then Z := Z ++ [((i : ℤ) + 1, h)]
  s := rnd s
  let mid : ℤ := d + 1 + s / 65536 % (e - d).toNat
  let mut χ : List ℕ := []
  for _ in List.range 3 do
    s := rnd s; χ := χ ++ [s / 65536]
  let G : Given := ⟨⟨S', 1, 1⟩, ⟨X, n, χ.toArray⟩, ⟨g, a, b, d, e, 0⟩, Z, [], 0, 1, mid⟩
  let A := crossOf (cellsWith M S') (toy false) (toy true)
  let mut st := (A.birth G).val
  let mut old := Z
  let mut cur := Z
  let mut D := 0
  let mut ok := true
  let mut cnt := [0, 0, 0, 0, 0, 0]
  let xs := (List.range (mid - d).toNat).map fun i => d + (i : ℤ)
  let zs := (List.range (e - mid + 1).toNat).map fun i => mid + (i : ℤ)
  for step in List.range 12 do
    -- the view
    let V := A.view st
    let T (Y : List P2) := transfer Y a b (Om n)
    let js := V.all.val
    let mut touched : List P2 := []
    touched := (old.filter fun c => decide (c ∉ cur)) ++ cur.filter fun c => decide (c ∉ old)
    for x in xs do
      for z in zs do
        let hit := js.filter fun j => match (V.term j).val with
          | some τ => decide (τ.box.X₀ ≤ x ∧ x ≤ τ.box.X₁ ∧ τ.box.C₀ ≤ z ∧ z ≤ τ.box.C₁)
          | none => false
        ok := ok && hit.length == 1 && ((V.sites x).val.filter fun j => decide (j ∈ (V.ends z).val)) == hit
    for j in js do
      match (V.term j).val with
      | none => ok := false
      | some τ =>
        let t := τ.box
        ok := ok && decide (d ≤ t.X₀ ∧ t.X₀ ≤ t.X₁ ∧ t.X₁ < mid ∧ mid ≤ t.C₀ ∧ t.C₀ ≤ t.C₁ ∧ t.C₁ ≤ e)
        let near := touched.any fun c => decide (t.X₀ < c.2 ∧ c.2 ≤ t.C₁)
        if near then ok := ok && decide (j ∈ V.marked.val)
        if j ∈ V.marked.val then cnt := cnt.set 3 (cnt.getD 3 0 + 1)
        cnt := cnt.set 5 (cnt.getD 5 0 + 1)
        if step = 0 then
          let rows := ((List.range n).map fun i => (i : ℤ)).filter fun x => decide (t.X₀ ≤ x ∧ x ≤ t.X₁ ∧ (x = t.X₁ ∨ ∃ c ∈ Z, c.2 = x + 1))
          ok := ok && rows == τ.rows && decide (τ.points = (Z.filter fun c => decide (t.X₀ < c.2 ∧ c.2 ≤ t.C₁)).length)
        match τ.body with
        | .ord q =>
          cnt := cnt.set 2 (cnt.getD 2 0 + 1)
          ok := ok && sideOk q t.X₀ t.X₁ t.C₀ t.C₁ (T old) (T cur)
          if step = 0 then ok := ok && decide (T Z t.X₀ t.C₁ < 2 * (M * S' : ℕ))
        | .high ls =>
          if step = 0 then ok := ok && decide ((M * S' : ℕ) ≤ T Z t.X₀ t.C₁ ∧ M * (T Z t.X₀ t.C₁ - T Z t.X₁ t.C₀) ≤ 2 * T Z t.X₀ t.C₁)
          for l in ls do
            if 0 < l.ps.size then cnt := cnt.set 1 (cnt.getD 1 0 + 1)
            let w : ℤ := l.ps.size
            ok := ok && sideOk l.fst t.X₀ t.X₁ 1 w (legFirst old a l.mk' (Om n)) (legFirst cur a l.mk' (Om n))
            ok := ok && sideOk l.snd 1 w t.C₀ t.C₁ (legSecond old b l.mk' (Om n)) (legSecond cur b l.mk' (Om n))
            ok := ok && (List.range (l.ps.size - 1)).all fun i => decide ((l.mk' (i + 1)).2 < (l.mk' (i + 2)).2 ∧ (l.mk' (i + 2)).1 ≤ (l.mk' (i + 1)).1)
            let hits := (List.range l.ps.size).any fun i => decide (legFirst cur a l.mk' (Om n) t.X₀ (i + 1) + legSecond cur b l.mk' (Om n) (i + 1) t.C₁ = T cur t.X₀ t.C₁)
            if !hits then cnt := cnt.set 4 (cnt.getD 4 0 + 1)
    -- the next command
    s := rnd s
    D := D + 1
    if s / 65536 % 4 = 0 ∧ touched ≠ [] then
      st := (A.act st D .finish).val.1
      st := (A.act st D .renew).val.1
      old := cur
      cnt := cnt.set 0 (cnt.getD 0 0 + 1)
    else
      s := rnd s
      let c := cur.getD (s / 65536 % (max 1 cur.length)) (0, 0)
      let free := (hs ++ (Z.map Prod.snd)).filter fun h => decide (d < h ∧ h ≤ e) && cur.all fun c => decide (c.2 ≠ h)
      let slots := ((List.range X).map fun i => (i : ℤ) + 1).filter fun x => decide (a < x ∧ x ≤ b) && cur.all fun c => decide (c.1 ≠ x)
      s := rnd s
      let h := free.getD (s / 65536 % (max 1 free.length)) 0
      s := rnd s
      let x := slots.getD (s / 65536 % (max 1 slots.length)) 0
      let v : Ev := if (s / 1048576 % 2 = 0 ∨ h = 0 ∨ x = 0) then ⟨c, false⟩ else ⟨(x, h), true⟩
      if v.c ≠ (0, 0) then
        st := (A.act st D (.event v)).val.1
        cur := app v cur
  return (ok, cnt)

/-- Wrong runs, and the sums of the counters: saves, layers with a pivot, low terms, marked terms, corners that a layer misses, terms; the seeds `N₀ … N₀ + N - 1`. -/
def all (N₀ N M S' : ℕ) (g : Bool) (X n : ℕ) : ℕ × List ℕ := Id.run do
  let mut r := (0, [0, 0, 0, 0, 0, 0])
  for i in List.range N do
    let o := one ((N₀ + i) * 7919 + 17 * M + S') M S' g X n
    r := (r.1 + (if o.1 then 0 else 1), (r.2.zip o.2).map fun x => x.1 + x.2)
  return r

#eval all 0 2 2 1 false 7 7

end RangeLIS.Short.CrossTest
