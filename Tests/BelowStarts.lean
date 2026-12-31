module

public import RangeLIS.BelowHalf.SnapStart
public import Tests.Lib.BelowRouteToy
public meta import RangeLIS.BelowHalf.SnapStart
public meta import Tests.Lib.BelowRouteToy

/-!
# Tests of `SnapStartDefs.lean` against brute force

1. **Vectors**: random points and sources, every source, column and several last heights: all first values and, after random changes (also empty ones and ones that stick out), all values of
   the new and of the old vector, against a dynamic program that shares nothing with `score`. All sources and points with coordinates `0 … 3`, first values.
2. **Wrong variants**, each of which must be noticed: the last column instead of the given one; the changes without sign; the sources counted from the other end.
3. **Steps**: one reading, one change, one start, against bounds from the procedure; a start that reads all first values must break its bound.
4. **In a route**: outer high terms with the pieces of `BelowRouteToy.lean` and these vectors, all answers after every edit.
5. The programs of `snapStart_good` on an example.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route.SnapTests

open Steps WaveLIS
open DynLIS.CubeOuter (lg)
open Toy (Tab Ver Tkt Name)

def need (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError msg

def rnd (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
def pick (s k : ℕ) : ℕ := s / 2 ^ 24 % k

def ints (l h : ℤ) : List ℤ := (List.range (h + 1 - l).toNat).map fun i => l + (i : ℕ)

/-- The longest chain in the box, points by increasing column. -/
def chain (Z : List Point) (p q : Point) : ℤ :=
  let r := Z.foldl (init := ([] : List (ℤ × ℤ))) fun acc z =>
    if p.1 < z.1 ∧ z.1 ≤ q.1 ∧ p.2 < z.2 ∧ z.2 ≤ q.2 then (z.2, 1 + (acc.map fun a => if a.1 < z.2 then a.2 else 0).foldl max 0) :: acc else acc
  (r.map Prod.snd).foldl max 0

def shuffle (l : List ℤ) (s : ℕ) : List ℤ × ℕ := Id.run do
  let mut a := l.toArray
  let mut s := s
  for i in (List.range a.size).reverse do
    s := rnd s
    let j := pick s (i + 1)
    let x := a[i]!
    a := (a.set! i a[j]!).set! j x
  return (a.toList, s)

/-- `k` sources and `m` points with coordinates `0 … n`, `k + m ≤ n + 1`. -/
def world (n k m s : ℕ) : List Point × List Point × ℕ :=
  let c := shuffle (ints 0 n) s
  let r := shuffle (ints 0 n) c.2
  let up (l : List ℤ) := l.mergeSort
  ((up (c.1.take k)).reverse.zip (up (r.1.take k)), (up ((c.1.drop k).take m)).zip ((r.1.drop k).take m), r.2)

structure Count where
  roots : ℕ := 0
  reads : ℕ := 0
  positive : ℕ := 0
  changed : ℕ := 0
  void : ℕ := 0
  bad : ℕ := 0
deriving Repr

/-- The program (`k' = 0`) or a wrong variant. -/
def mk (k' n : ℕ) (S : DynLIS.CubeBlock.K4.Snap) (len i : ℕ) (p : Point) (x hi : ℤ) : Root :=
  ((snapFrom n).root hi S (if k' = 3 then len - 1 - i else i) p (if k' = 1 then n else x)).val

def fixed (k' : ℕ) (r : Root) (e : Wave) : Root := (r.fix (if k' = 2 then { e with up := true } else e)).val

def wrong (r : Root) (l h : ℤ) (f : ℤ → ℤ) : ℕ := ((ints l h).filter fun t => (r.rd t).val ≠ f t).length

def vectors (k' n k m edits s : ℕ) (C : Count) : Count := Id.run do
  let (ps, Z, s') := world n k m s
  let S := ((snapFrom n).build ps Z).val
  let mut s := s'
  let mut C := C
  for (p, i) in ps.zipIdx do
    for x in ints p.1 n do
      s := rnd s
      for hi in [p.2, p.2 + pick s (n - p.2.toNat + 1), (n : ℤ)] do
        let f := Tab.of p.2 hi fun t => chain Z p (x, t)
        let mut F := f
        let mut r := mk k' n S ps.length i p x hi
        C := { C with roots := C.roots + 1, reads := C.reads + f.v.size, positive := C.positive + (f.v.toList.filter (0 < ·)).length, bad := C.bad + wrong r p.2 hi f.get }
        for _ in List.range edits do
          s := rnd s
          let a : ℤ := pick s (n + 5) - 2
          let up := pick (rnd (s + 1)) 2 = 0
          s := rnd s
          let e : Wave := ⟨up, a, a + pick s (n / 2 + 3) - 2⟩
          let F' := F.fix e
          let r' := fixed k' r e
          C := { C with changed := C.changed + (if F' == F then 0 else 1), void := C.void + (if e.hi < e.lo then 1 else 0),
                        bad := C.bad + wrong r' p.2 hi F'.get + wrong r p.2 hi F.get }
          F := F'
          r := r'
  return C

def rep (N : ℕ) (f : ℕ → Count → Count) : Count := (List.range N).foldl (fun C j => f (rnd (7919 * j + 13)) C) {}

def suite (k' : ℕ) : Count := rep 12 fun s C => vectors k' 9 4 6 5 s (vectors k' 12 1 12 4 s (vectors k' 7 0 8 4 s (vectors k' 6 7 0 4 s (vectors k' 14 5 7 4 s C))))

#eval show IO Unit from do
  let C := suite 0
  need (C.bad = 0) s!"wrong values: {repr C}"
  need (1000 < C.positive ∧ 1000 < C.changed ∧ 100 < C.void) s!"blind: {repr C}"
  IO.println s!"vectors: {repr C}"
  for k' in [1, 2, 3] do
    let C := suite k'
    need (0 < C.bad) s!"variant {k'} was not noticed"
    IO.println s!"wrong variant {k'}: {C.bad} wrong values"

/-! ### All small cases -/

/-- All `Z` by increasing column in `x … 3`, and all antichains in the order northwest. -/
def grids : List (List Point) := (ints 0 3).reverse.foldl (init := [[]]) fun acc x => acc ++ (ints 0 3).flatMap fun y => (acc.filter fun Z => Z.all (·.2 ≠ y)).map ((x, y) :: ·)
def antis : List (List Point) := (ints 0 3).foldl (init := [[]]) fun acc x => acc ++ (ints 0 3).flatMap fun y => (acc.filter fun Z => Z.all (y < ·.2)).map ((x, y) :: ·)

def small (k' : ℕ) : ℕ × ℕ × ℕ := Id.run do
  let mut worlds := 0
  let mut reads := 0
  let mut bad := 0
  for ps in antis do
    for Z in grids do
      if Z.all fun z => ps.all fun p => z.1 ≠ p.1 ∧ z.2 ≠ p.2 then
        worlds := worlds + 1
        let S := ((snapFrom 3).build ps Z).val
        for (p, i) in ps.zipIdx do
          for x in ints p.1 3 do
            for hi in ints p.2 3 do
              reads := reads + (hi + 1 - p.2).toNat
              bad := bad + wrong (mk k' 3 S ps.length i p x hi) p.2 hi fun t => chain Z p (x, t)
  return (worlds, reads, bad)

#eval show IO Unit from do
  let r := small 0
  need (r.2.2 = 0 ∧ 1000 < r.2.1) s!"small cases: {r}"
  let v := small 1
  need (0 < v.2.2) "small cases are blind"
  IO.println s!"all small cases: {r.1} worlds, {r.2.1} values, {r.2.2} wrong; the wrong column: {v.2.2} wrong"

/-! ### Steps -/

/-- A start that reads all first values. -/
def eager (r : Root) : Steps Root := do
  let _ ← traverseL (fun t => r.rd t) (ints r.v.lo r.v.hi)
  return r

#eval show IO Unit from do
  for n in [16, 64, 256, 1024] do
    let (ps, Z, s) := world n (n / 8) (n / 2) (rnd n)
    let o := (snapFrom n).build ps Z
    let L := lg n
    let l' := (lg 24 + 3) * L
    let κ := (L + 1) * (L + 3) + 2 + (L + 1) * (L + 1 + l' + 3)
    let mut s := s
    let mut top := (0, 0, 0)
    let mut greedy := 0
    for (p, i) in ps.zipIdx do
      let x := n - (n - p.1) / 3
      let q := (snapFrom n).root n o.val i p x
      need (q.cost ≤ L + 1) s!"start: {q.cost}, n = {n}"
      greedy := max greedy (q.cost + (eager q.val).cost)
      let mut r := q.val
      for _ in List.range 12 do
        s := rnd s
        let a := pick s (n + 1)
        let u := r.fix ⟨pick (rnd s) 2 = 0, a, a + pick (rnd (s + 1)) (n + 1 - a)⟩
        r := u.val
        let g := r.rd (p.2 + pick s (n - p.2.toNat + 1))
        need (u.cost ≤ 4 * L + 5) s!"change: {u.cost}, n = {n}"
        need (g.cost ≤ L + 3 + κ) s!"reading: {g.cost}, n = {n}"
        top := (max top.1 q.cost, max top.2.1 u.cost, max top.2.2 g.cost)
    need (L + 1 < greedy) "the start that reads everything was not noticed"
    IO.println s!"n = {n}: build {o.cost}, start {top.1} ≤ {L + 1}, change {top.2.1} ≤ {4 * L + 5}, reading {top.2.2} ≤ {L + 3 + κ}; start with readings {greedy}"

/-! ### In a route -/

/-- The pieces of `BelowRouteToy.lean` with these vectors. -/
def kit : Kit Root Ver Tkt Name where
  rd := Root.rd
  fix := Root.fix
  build F ins Z := Toy.kit.build F (ins.map fun i => (i.1, Tab.of i.1 F.b fun t => (i.2.rd t).val)) Z
  edit := Toy.kit.edit
  apply := Toy.kit.apply
  shift := Toy.kit.shift
  raw := Toy.kit.raw

/-- One layer for each rank in the grid with even points, vertices `0 … 2 k`, a main cut at every mark (`k` even) or every fourth one; all heights. Returned: answers, answers above 1, wrong ones. -/
def route (k T : ℕ) (d : ℤ) (edits seed : ℕ) (C : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := Id.run do
  let X : ℤ := 2 * k
  let h := shuffle (ints 1 k) seed
  let mut Z : List Point := ((ints 1 k).zip h.1).filterMap fun z => if z.1 % 3 = 0 then none else some (2 * z.1, 2 * z.2)
  let mut s := h.2
  let mut C := C
  let rank (z : Point) := chain Z (0, 0) z
  let marks := (ints 1 (chain Z (0, 0) (X, X))).map fun q => (Z.filter fun z => rank z = q).reverse
  let mut Q := (High.build kit (snapFrom (2 * k)) (1 + k % 2) d X X 0 X Z marks).val
  for _ in List.range edits do
    s := rnd s
    let x : ℤ := 2 * pick s k + 2
    let old := Z.find? (·.1 = x)
    let y := ((ints 1 k).map (2 * ·)).find? fun y => Z.all (·.2 ≠ y) ∧ pick (rnd (s + y.toNat)) 2 = 0
    let z : Point := old.getD (x, y.getD 0)
    if z.2 ≠ 0 then
      Z := if old.isSome then Z.erase z else (Z.filter fun p => decide (p.1 < x)) ++ z :: Z.filter fun p => decide (x < p.1)
      Q := (High.push kit T Q z old.isNone).val
      for i in ints 0 X do
        for j in ints i X do
          let best := (marks.flatten.map fun p => if i ≤ p.2 ∧ p.2 ≤ j then chain Z (0, i) p + chain Z p (X, j) else 0).foldl max 0
          C := (C.1 + 1, C.2.1 + (if 1 < best then 1 else 0), C.2.2 + if (High.ask kit Q i j).val = best then 0 else 1)
  return C

#eval show IO Unit from do
  let C := (List.range 6).foldl (fun C j => route 6 2 3 10 (rnd (31 * j + 5)) (route 5 3 4 10 (rnd (77 * j + 1)) C)) (0, 0, 0)
  need (C.2.2 = 0 ∧ 500 < C.2.1) s!"route: {C}"
  IO.println s!"in outer high terms: {C.1} answers, {C.2.1} above 1, {C.2.2} wrong"

/-! ### The statement -/

#eval show IO Unit from do
  let S := ((snapFrom 9).build [(5, 2), (1, 4)] [(2, 6), (3, 5), (4, 8), (7, 7)])
  let r := (snapFrom 9).root 9 S.val 1 (1, 4) 8
  let r' := rootVecs.fix r.val ⟨false, 6, 7⟩
  let f (r : Root) := (ints 4 9).map fun t => (rootVecs.rd r t).val
  need (f r.val = [0, 1, 1, 2, 2, 2] ∧ f r'.val = [0, 1, 0, 1, 2, 2]) s!"{f r.val} {f r'.val}"
  IO.println s!"snapFrom, rootVecs: {f r.val}, then {f r'.val}"

#eval IO.println "BELOW Starts OK"

end RangeLIS.BelowHalf.Route.SnapTests
