module

public import Tests.Lib.CorridorContracts
public meta import Tests.Lib.CorridorContracts

/-!
# Whole queries of the corridor algorithm against brute force, and the command line of the native test program

`queriesAll`: every array of `len` cells with contents in `{absent, 0, 1, 2}`, every set of at most two changed cells with every
contents, every `l ≤ r` (and one pair with `l > r` or `r ≥ n`), share `part` of `parts`. `queriesRnd`: random arrays of 5 to 12 cells with up
to 4 changed cells. `main` runs the same functions as a native program.
-/

@[expose] public section

namespace Smoke.Corridor

open RangeLIS RangeLIS.Corridor RangeLIS.Corridor.Alg

structure QTally where
  arrays : ℕ := 0
  trees : ℕ := 0
  queries : ℕ := 0
  wrong : ℕ := 0
  changed : ℕ := 0
  height : ℕ := 0
  steps : ℕ := 0
  wrongOf : Array ℕ := Array.replicate 4 0

def QTally.str (t : QTally) : String :=
  s!"{t.arrays} arrays, {t.trees} trees with edits (height up to {t.height}), {t.queries} queries, {t.changed} with another answer than " ++
  s!"before the change, most steps {t.steps}; WRONG {t.wrong}; wrong answers of the variants: " ++
  ", ".intercalate ((muts.zip t.wrongOf.toList).map fun ((_, s), c) => s!"{s} {c}")

def contents : List (Option ℤ) := [none, some 0, some 1, some 2]

def arrs : ℕ → List Arr
  | 0 => [[]]
  | n + 1 => (arrs n).flatMap fun a => contents.map (· :: a)

/-- At most two changed cells out of `n`, with contents. -/
def changes (n : ℕ) : List (List (ℕ × Option ℤ)) :=
  [[]] ++ ((List.range n).flatMap fun p => contents.map fun v => [(p, v)]) ++
  (List.range n).flatMap fun p => (List.range p).flatMap fun q => contents.flatMap fun v => contents.map fun w => [(p, v), (q, w)]

/-- All windows of the array `a` with the changes `ch`; `ms`: also the variants. -/
def askAll (a : Arr) (S : Snap) (ch : List (ℕ × Option ℤ)) (windows : List (ℕ × ℕ)) (ms : Bool) (t : QTally) : QTally := Id.run do
  let now := opsApply a ch
  let e := edited S ch
  let mut t := { t with trees := t.trees + 1, height := max t.height (S.j + 1) }
  for (l, r) in windows do
    let q := ask S ch l r
    let v := rangeP now l r
    t := { t with queries := t.queries + 1, steps := max t.steps q.cost }
    if q.val ≠ v then t := { t with wrong := t.wrong + 1 }
    if v ≠ rangeP a l r then t := { t with changed := t.changed + 1 }
    if ms then
      for ((m, _), i) in muts.zipIdx do
        if askM m S e.val l r ≠ v then t := { t with wrongOf := t.wrongOf.modify i (· + 1) }
  return t

def windowsOf (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range n).flatMap fun r => (List.range (r + 1)).map fun l => (l, r)) ++ [(n, 0), (0, n + 1), (1, 0)]

def queriesAll (len K part parts : ℕ) (ms : Bool) : QTally := Id.run do
  let mut t : QTally := {}
  for (a, i) in (arrs len).zipIdx do
    if i % parts = part then
      let S := (if K = 0 then build a else buildK K a).val
      t := { t with arrays := t.arrays + 1 }
      for ch in changes len do t := askAll a S ch (windowsOf len) ms t
  return t

def queriesRnd (seed rounds lo hi K : ℕ) (ms : Bool) : QTally := Id.run do
  let mut t : QTally := {}
  let mut s := seed
  for _ in [0:rounds] do
    s := rng s; let n := draw s lo hi
    s := rng s; let V := draw s 1 (n + 1)
    let (a, s1) := rndArr s n V
    let (ch, s2) := rndChg s1 n V (1 + s1 / 65536 % 4)
    let (us, s3) := draws s2 4 0 (n - 1)
    s := s3
    let S := (if K = 0 then build a else buildK K a).val
    let w := match us with
      | [a, b, c, d] => [(0, n - 1), (min a b, max a b), (min c d, max c d)]
      | _ => []
    t := askAll a S ch w ms { t with arrays := t.arrays + 1 }
  return t

end Smoke.Corridor

open Smoke.Corridor in
/-- `all LEN K PART PARTS MUTANTS`, `rnd SEED ROUNDS LO HI K MUTANTS`, `parts SEED ROUNDS LO HI K MUTANT`,
`contracts SEED ROUNDS LO HI K DEEP`, `boxes SEED ROUNDS N`. -/
def main (args : List String) : IO UInt32 := do
  let xs := args.tail.map fun s => s.toNat!
  match args.headD "", xs with
  | "all", [len, K, p, q, m] =>
    let t := queriesAll len K p q (m != 0)
    IO.println s!"all n={len} K={K} part {p}/{q}: {t.str}"
    return if t.wrong = 0 then 0 else 1
  | "rnd", [seed, rounds, lo, hi, K, m] =>
    let t := queriesRnd seed rounds lo hi K (m != 0)
    IO.println s!"rnd seed={seed} n={lo}..{hi} K={K}: {t.str}"
    return if t.wrong = 0 then 0 else 1
  | "parts", [seed, rounds, lo, hi, K, m] =>
    let mu := if m = 0 then Mut.none else (muts.getD (m - 1) (Mut.none, "")).1
    let T := partRun mu seed rounds lo hi K
    let mut bad := 0
    for (t, h) in T.toList.zipIdx do
      if t.blocks ≠ 0 then
        IO.println s!"parts variant={m} seed={seed} n={lo}..{hi} K={K} height {h}: {t.str}"
        bad := bad + t.bad + t.overD
    return if bad = 0 then 0 else 1
  | "contracts", [seed, rounds, lo, hi, K, deep] =>
    let L := contractRun seed rounds lo hi K (deep != 0)
    IO.println s!"contracts seed={seed} rounds={rounds} n={lo}..{hi} K={K}"
    for l in L.report do IO.println l
    return if L.bad = 0 then 0 else 1
  | "boxes", [seed, rounds, n] =>
    let (c, w) := boxRun seed rounds n
    IO.println s!"boxes seed={seed} n={n}: nodes, boxes, not constant, undecided {c}; wrong certificates: algorithm {w.getD 0 0}, diagonal \
      corners {w.getD 1 0}, least predecessor {w.getD 2 0}, no old certificate {w.getD 3 0}, no corner stage {w.getD 4 0}"
    return if w.getD 0 0 = 0 then 0 else 1
  | _, _ => IO.eprintln "arguments?"; return 2
