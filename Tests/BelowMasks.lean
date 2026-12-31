module

public import RangeLIS.BelowHalf.StoreContracts
public import RangeLIS.BelowHalf.Grid
public meta import RangeLIS.BelowHalf.StoreContracts
public meta import RangeLIS.BelowHalf.Grid

/-!
# Tests of masks and of the test for a change, part 3, against brute force

1. **All masks in a 3 × 3 box** (`Box`), each given by its cells, by all its maximal rectangles in two orders, and with empty rectangles between
   them: the ends of all rows, that they never increase, next nonempty rows, both axes, and every restriction of rows and columns.
2. **Masks and maxima of the grid**: random points, one of them taken out; random weights on the sources; the ends of the interval of changed
   maxima from the extreme winners of the higher state (`gains`), against brute force; products of strips and their extreme winners.
3. **Wrong variants**, each of which must be noticed: empty rectangles are kept; empty rows get the ends `(U, U)`; the extreme winners of the *lower*
   state in `gains`; only the least winner, or only the two extreme winners, of the lower state are looked at; rectangles that are not a mask;
   nonempty rows of a restriction without the two tests against its columns.
Counters are printed, and a test fails if what it is about did not occur.
-/

@[expose] public section

open RangeLIS RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Ord RangeLIS.Steps
open DynLIS.CubeBlock.K3 (first last)

namespace StoreTestsMask

def rnd (s : ℕ) : ℕ := ((s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64) / 4096

def need (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError msg

def range (l h : ℤ) : List ℤ := (List.range (h + 1 - l).toNat).map fun i => l + (i : ℕ)

/-! ### 1. Masks -/

abbrev Cells := List (ℤ × ℤ)

def isBox (S : Cells) : Bool := S.all fun p => S.all fun q => !(p.1 ≤ q.1 && p.2 ≤ q.2) ||
  (range p.1 q.1).all fun z => (range p.2 q.2).all fun x => S.contains (z, x)

/-- All nonempty rectangles inside `S`, in rows and columns `lo … lo + 2`. -/
def rectsOf (lo : ℤ) (S : Cells) : List Rect := (range lo (lo + 2)).flatMap fun a => (range a (lo + 2)).flatMap fun b => (range lo (lo + 2)).flatMap fun u =>
  (range u (lo + 2)).filterMap fun v => if (range a b).all fun z => (range u v).all fun x => S.contains (z, x) then some ⟨a, b + 1, u, v + 1⟩ else none

/-- `bug`: 1 empty rectangles are kept. -/
def putX (bug n : ℕ) (D : Dir) (r : Rect) : Steps Dir := do
  if bug = 1 then
    let x ← cut n D.lo r.a r.u
    let y ← cut n D.up (1 - r.b) (-r.v)
    let z ← cut n D.past r.a (-r.b)
    let w ← cut n D.next (1 - r.b) r.a
    return ⟨x, y, z, w⟩
  else D.put n r

def buildX (bug n : ℕ) (R L U : ℤ) (rs : List Rect) : Dir × Dir := Id.run do
  let mut D := (Dir.empty n L U).val; let mut E := (Dir.empty n R (R + U - L)).val
  for r in rs do D := (putX bug n D r).val; E := (putX bug n E ⟨r.u, r.v, r.a, r.b⟩).val
  return (D, E)

/-- Is the directory right for the rows `lo … lo + 2` of `S` (first coordinate), also under all restrictions? -/
def dirOk (T : Dir) (n : ℕ) (lo : ℤ) (S : Cells) (clips : Bool) (noRows : Bool := false) : Bool := Id.run do
  let rows := range (-n) n; let cols := range lo (lo + 2)
  let e := fun z => (T.ends z).val
  let mut ok := rows.all fun z => cols.all (fun x => S.contains (z, x) == ((e z).1 ≤ x && x < (e z).2)) && lo ≤ (e z).1 && (e z).1 ≤ (e z).2 && (e z).2 ≤ lo + 3
  ok := ok && (rows.zip rows.tail).all fun (z, w) => (e w).1 ≤ (e z).1 && (e w).2 ≤ (e z).2
  let full := fun (S : Cells) z => S.any fun p => p.1 == z
  let nextOf := fun (S : Cells) l h => (range l h).find? (full S)
  let lastOf := fun (S : Cells) l h => (range l h).reverse.find? (full S)
  for z in rows do
    ok := ok && (nextOf S z n).getD ((T.succ z).val + 1) == (T.succ z).val + (if (nextOf S z n).isNone then 1 else 0) && ((nextOf S z n).isSome || n < (T.succ z).val)
    ok := ok && (lastOf S (-n) z).getD ((T.pred z).val) == (T.pred z).val && ((lastOf S (-n) z).isSome || (T.pred z).val < -n)
  if clips then
    for p in cols do for q in range p (lo + 2) do for c in cols do for d in range c (lo + 2) do
      let S' := S.filter fun s => p ≤ s.1 && s.1 ≤ q && c ≤ s.2 && s.2 ≤ d
      let K := (Clip.make T p q c d).val
      let K := if noRows then { K with s := p, e := q } else K
      ok := ok && (range p q).all fun z => cols.all fun x => S'.contains (z, x) == (((K.ends T z).val).1 ≤ x && x < ((K.ends T z).val).2)
      for l in range (lo - 1) (lo + 3) do for h in range (l - 1) (lo + 3) do
        let r := (K.hull T l h).val
        ok := ok && match nextOf S' l h, lastOf S' l h with | some x, some y => r == (x, y) | _, _ => r.2 < r.1
  return ok

#eval show IO Unit from do
  let mut boxes := 0; let mut gaps := 0; let mut bad1 := 0; let mut unordered := 0; let mut naive := 0; let mut noRows := 0
  for k in [0:512] do
    let lo : ℤ := (k % 4 : ℕ) - 3
    let S : Cells := (List.range 9).filterMap fun i => if k.testBit i then some (lo + (i / 3 : ℕ), lo + (i % 3 : ℕ)) else none
    let n := 3 + k % 2
    let R := rectsOf lo S
    let holes := [(⟨lo, lo, lo, lo + 1⟩ : Rect), ⟨lo + 1, lo + 2, lo + 2, lo + 2⟩, ⟨lo + 2, lo + 1, lo, lo + 3⟩]
    if isBox S then
      boxes := boxes + 1
      let rowsUsed := (S.map Prod.fst).eraseDups
      if rowsUsed.length == 2 && rowsUsed.contains lo && rowsUsed.contains (lo + 2) then gaps := gaps + 1
      let M := Mask.build n lo (lo + 2) lo (lo + 2) (holes ++ R ++ holes)
      let flip := S.map Prod.swap
      need (dirOk M.val.rows n lo S (n == 3) && dirOk M.val.cols n lo flip (n == 3)) s!"mask {k}"
      let M := Mask.build n lo (lo + 2) lo (lo + 2) (S.map fun p => ⟨p.1, p.1 + 1, p.2, p.2 + 1⟩)
      need (dirOk M.val.rows n lo S false && dirOk M.val.cols n lo flip false) s!"mask {k}, cells"
      let M := Mask.build n lo (lo + 2) lo (lo + 2) R.reverse
      need (dirOk M.val.rows n lo S false && dirOk M.val.cols n lo flip false) s!"mask {k}, reversed"
      need (M.cost ≤ (R.length + 1) * 8 * (DynLIS.CubeOuter.lg n + 2) * (DynLIS.CubeOuter.lg n + 4)) "mask cost"
      let X := buildX 1 n lo lo (lo + 3) (holes ++ R)
      if !(dirOk X.1 n lo S false && dirOk X.2 n lo flip false) then bad1 := bad1 + 1
      if n == 3 && !dirOk M.val.rows n lo S true true then noRows := noRows + 1
      let slice := fun z => (range lo (lo + 2)).filter fun x => S.contains (z, x)
      let e := fun z => match (slice z).head?, (slice z).getLast? with | some x, some y => (x, y + 1) | _, _ => (lo + 3, lo + 3)
      if !((range lo (lo + 1)).all fun z => (e (z + 1)).1 ≤ (e z).1 && (e (z + 1)).2 ≤ (e z).2) then naive := naive + 1
    else
      let M := Mask.build n lo (lo + 2) lo (lo + 2) R
      if !dirOk M.val.rows n lo S false then unordered := unordered + 1
  IO.println s!"masks: {boxes} with the box property, {gaps} with an empty row in the middle"
  IO.println s!"wrong variants: empty rectangles kept {bad1}, ends (U, U) on empty rows {naive}, no box property {unordered}, rows not restricted by the columns {noRows}"
  need (100 ≤ boxes && 5 ≤ gaps && 50 ≤ bad1 && 20 ≤ naive && 100 ≤ unordered && 20 ≤ noRows) "not exercised"

/-! ### 2. Maxima on the grid -/

def lisFrom (Z : List (ℤ × ℤ)) (i j : ℤ) : ℤ := Id.run do
  let c := (Z.filter fun p => i < p.2 && p.2 ≤ j).toArray; let mut e : Array ℤ := #[]; let mut top : ℤ := 0
  for x in [0:c.size] do
    let mut m : ℤ := 1
    for y in [0:x] do if (c.getD y (0, 0)).2 < (c.getD x (0, 0)).2 then m := max m (e.getD y 0 + 1)
    e := e.push m; top := max top m
  return top

def best (f : ℤ → ℤ) (S : List ℤ) : ℤ × ℤ × ℤ :=
  let v := (S.map f).foldl max (-1000000)
  let W := S.filter fun z => f z == v
  (v, W.headD 0, W.getLastD 0)

#eval show IO Unit from do
  let mut cases := 0; let mut changed := 0; let mut lower := 0; let mut one := 0; let mut inner := 0; let mut prods := 0
  for s in [1:400] do
    let n : ℕ := 3 + s % 6
    let hs := (List.range n).map fun i => ((i + 1 : ℕ) : ℤ)
    let perm := (hs.mergeSort fun x y => rnd (s * 131 + x.toNat) ≤ rnd (s * 131 + y.toNat))
    let Z := (List.range n).zip perm |>.map fun p => ((p.1 : ℤ), p.2)
    let k := rnd s % n
    let Y := Z.eraseIdx k
    let b := fun z : ℤ => ((rnd (s * 17 + z.toNat) % 3 : ℕ) : ℤ) + (if s % 2 = 0 then z / 2 else 0)
    let tab := fun (W : List (ℤ × ℤ)) => (range 0 n).toArray.map fun i => (range 0 n).toArray.map fun j => lisFrom W i j
    let HA := tab Y; let HB := tab Z
    let rd := fun (H : Array (Array ℤ)) (i j : ℤ) => (H.getD i.toNat #[]).getD j.toNat 0
    let D := fun z j => z ≤ j && rd HA z j != rd HB z j
    let cells := (range 0 n).flatMap fun z => (range z n).filterMap fun j => if D z j then some (⟨z, z + 1, j, j + 1⟩ : Rect) else none
    need (isBox (cells.map fun r => (r.a, r.u))) "box"
    let M := (Mask.build n 0 n 0 n cells).val
    let A := fun j => best (fun z => b z + rd HA z j) (range 0 j)
    let B := fun j => best (fun z => b z + rd HB z j) (range 0 j)
    let ext := fun (E : ℤ → ℤ × ℤ × ℤ) j => (do tick; return (E j).2 : Steps (ℤ × ℤ))
    let g := (gains 0 n (ext B) M.cols.ends).val
    let truth := (range 0 n).filter fun j => (A j).1 != (B j).1
    cases := cases + 1
    if truth ≠ [] then changed := changed + 1
    need (range g.1 g.2 == truth) s!"gains {s}"
    let g' := (gains 0 n (ext A) M.cols.ends).val
    if range g'.1 g'.2 ≠ truth then lower := lower + 1
    if ((range 0 n).filter fun j => D (A j).2.1 j) ≠ truth then one := one + 1
    if ((range 0 n).filter fun j => D (A j).2.1 j || D (A j).2.2 j) ≠ truth then inner := inner + 1
    need ((range 0 (n - 1 : ℕ)).all fun j => (B j).2.1 ≤ (B (j + 1)).2.1 && (B j).2.2 ≤ (B (j + 1)).2.2) "winners"
    -- products: the grid cut at a column
    let c := rnd (s + 3) % n
    let P := tab (Z.take c); let Q := tab (Z.drop c)
    for i in range 0 n do for j in range i n do
      need ((best (fun z => rd P i z + rd Q z j) (range i j)).1 == rd HB i j) "product"
      prods := prods + 1
  IO.println s!"grid: {cases} cases, {changed} with a change, {prods} products"
  IO.println s!"wrong variants: lower state's extremes {lower}, only the least lower winner {one}, only the two extreme lower winners {inner}"
  need (100 ≤ changed && 20 ≤ lower && 20 ≤ one && 1 ≤ inner) "not exercised"

#eval IO.println "BELOW Masks OK"

end StoreTestsMask
