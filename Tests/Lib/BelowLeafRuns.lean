module

public import RangeLIS.BelowHalf.LeafTermDefs
public import Tests.Lib.BelowPieceCases
public meta import RangeLIS.BelowHalf.LeafTermDefs
public meta import Tests.Lib.BelowPieceCases

/-!
# The leaves with a base and a log, against brute force (used by `Tests/BelowLeaf.lean`, `Tests/BelowLeafLong.lean`)

The programs of `LeafTermDefs.lean` with a small `T` and the indices `Piece.Cases.naive`, against brute force for all pairs of heights after every phase. The words are fixed before the
phases. A date counts only if the certificate of the last installation holds (decided by enumeration); all variants run on the same phases, and a wrong answer of a variant counts only
at such dates (at most one in a run). The merged points are compared with the true ones at every restart, with or without a certificate.

Phases: a random column is filled at a random free height or cleared; often the same point goes and comes again, so the log has repetitions. The new points
are near a diagonal that moves up, so the first marks become useless. Some phases clear a mark of variant 3; the certificates of the right leaf must hold all the same.

Controls that must be noticed: 1 no restart; 2 the restart forgets the log; 3 the restart comes after `4 T` phases; 4 the log is kept after a restart; 5 a log without repetitions.
-/

@[expose] public section

open RangeLIS RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame Steps WaveLIS
open RangeLIS.BelowHalf.Piece (Spot)
open RangeLIS.BelowHalf.Piece.Cases (naive NS NL rng dist flip partOf covered next die)

namespace RangeLIS.BelowHalf.LeafTests

def need (b : Bool) (what : String) : IO Unit := if b then pure () else throw (IO.userError s!"FAILED: {what}")

abbrev St := LeafSt NS NL

/-- The wrong variants; 0 is the right one. -/
def pushV (v : ℕ) (x : St) (z : Point) (up : Bool) : Steps St := do
  let ins := if up then z :: x.ins else x.ins
  let outs := if up then x.outs else z :: x.outs
  let late := if v = 1 then 1000000 else if v = 3 then 4 * x.q.T else x.q.T
  if v = 0 then x.push naive z up
  else if x.age + 1 < late then
    let r ← Piece.edit naive x.q x.s x.g z up
    return ⟨x.q, x.s, r.1, x.base, ins, outs, x.age + 1⟩
  else
    let Z ← if v = 2 then pure x.base else if v = 5 then mergeS x.base ins.dedup outs.dedup else mergeS x.base ins outs
    let y ← install naive x.q Z
    return if v = 4 then { y with ins := ins, outs := outs } else y

/-- One phase for the points `Z`, from three random numbers. Heights above the diagonal by `drift` are preferred. Of the marks `aim` one is cleared now and then. -/
def phase (q : Spot) (Z : List Point) (last : Option (Point × Bool)) (drift : ℕ) (aim : List Point) (s : ℕ) : Option (Point × Bool) :=
  let s₁ := next s; let s₂ := next s₁; let s₃ := next s₂
  match last with
  | some (z, up) =>
    if die s 3 = 0 then some (z, !up) else
    let ms := aim.filter Z.contains
    if h : die s 3 = 1 ∧ die s₁ ms.length < ms.length then some (ms[die s₁ ms.length]'h.2, false) else
    let x : ℤ := 1 + die s₁ q.x₁.toNat
    let r := die s₂ (q.b - q.a).toNat
    let y : ℤ := q.a + 1 + if die s₃ 4 = 0 then (r : ℤ) else (x - 1 + drift) % (q.b - q.a)
    match Z.find? fun z => z.1 == x with
    | some z => some (z, false)
    | none => if Z.any (fun p => p.2 == y) then none else some ((x, y), true)
  | none =>
    let x : ℤ := 1 + die s₃ q.x₁.toNat
    (Z.find? fun z => z.1 == x).map fun z => (z, false)

/-- `cols` columns; heights `3 … cols + 3`; `d` words. -/
def start (cols T B d seed : ℕ) : Spot × List Point := Id.run do
  let mut s := next (seed * 7919 + 17)
  let mut Z : List Point := []
  for x in [1:cols + 1] do
    s := next s
    if die s 7 ≠ 0 then
      s := next s
      let y : ℤ := 3 + (x : ℤ) + (die s 5 : ℕ) - 2
      if 4 ≤ y ∧ y ≤ cols + 3 ∧ !(Z.any fun z => z.2 == y) then Z := Z ++ [((x : ℤ), y)]
  let mut ws := []
  for _ in [0:d] do s := next s; ws := die s 1000 :: ws
  return (⟨200, T, B, ws, 0, cols, 3, cols + 3, 0, 0⟩, Z)

structure Seen where
  dates : ℕ := 0
  sure : ℕ := 0
  high : ℕ := 0
  restarts : ℕ := 0
  twice : ℕ := 0
  pairs : ℕ := 0
  wrong : List ℕ := [0, 0, 0, 0, 0, 0]
  runs : List ℕ := [0, 0, 0, 0, 0, 0]
  badBase : ℕ := 0
  badLog : ℕ := 0
  dear : ℕ := 0
deriving Repr

def look (cols T B d len seed : ℕ) (r : Seen) : Seen := Id.run do
  let (q, Z₀) := start cols T B d seed
  let mut r := r
  let mut Z := Z₀
  let mut xs : List St := (List.range 6).map fun _ => (install naive q Z₀).val
  let mut P := partOf q Z₀
  let mut last : Option (Point × Bool) := none
  let mut s := next (seed * 31 + 5)
  let mut bad := [false, false, false, false, false, false]
  let mut k := 0
  for _ in [0:len] do
    s := next (next (next (next s)))
    match phase q Z last (k / 8) ((partOf q (xs.getD 3 (install naive q []).val).base).flatMap fun t => t.2.flatten) s with
    | none => pure ()
    | some (z, up) =>
      last := some (z, up)
      Z := flip Z z up
      k := k + 1
      let old := xs.headD (install naive q []).val
      xs := (List.range 6).zipWith (fun v x => (pushV v x z up).val) xs
      let x := xs.headD old
      r := { r with dates := r.dates + 1 }
      if k % T = 0 then
        P := partOf q Z
        if (z :: (if up then old.ins else old.outs)).dedup.length < 1 + (if up then old.ins else old.outs).length then r := { r with twice := r.twice + 1 }
        r := { r with restarts := r.restarts + 1, badBase := r.badBase + if x.base == Z ∧ x.age = 0 then 0 else 1 }
        let m := mergeS old.base (if up then z :: old.ins else old.ins) (if up then old.outs else z :: old.outs)
        let L := Nat.log 2 202 + 1
        if m.cost > 7 + 3 * (old.base.length + 2 * T) + 4 * L * (old.base.length + T) then r := { r with dear := r.dear + 1 }
      if x.age ≠ k % T ∨ x.ins.length + x.outs.length ≠ x.age ∨ msort lexLe 500 (Z ++ x.outs) ≠ msort lexLe 500 (x.ins ++ x.base) then r := { r with badLog := r.badLog + 1 }
      if covered q P Z then
        r := { r with sure := r.sure + 1, high := r.high + if P.any fun t => t.1.kind = .high then 1 else 0 }
        for i in rng q.a q.b do
          for j in rng i q.b do
            r := { r with pairs := r.pairs + 1 }
            let h := dist Z (q.x₀, i) (q.x₁, j)
            let hs := (xs.zip bad).map fun x => !x.2 && decide ((x.1.ask naive i j).val ≠ h)
            r := { r with wrong := r.wrong.zipWith (fun k b => if b then k + 1 else k) hs }
            bad := bad.zipWith (· || ·) hs
  return { r with runs := r.runs.zipWith (fun k b => if b then k + 1 else k) bad }

/-- Runs of the settings `(cols, T, B, d, len, runs)`. Fails if a leaf is wrong, if one of the five planted errors is in no run noticed, or if there were fewer than `high` dates with a high term
or `twice` restarts with repetitions. -/
def checkAll (settings : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (high twice : ℕ) : IO Unit := do
  let mut all : Seen := {}
  for (cols, T, B, d, len, runs) in settings do
    let mut r : Seen := {}
    for k in List.range runs do
      r := look cols T B d len k r
    IO.println s!"{cols} columns, T = {T}, B = {B}, {d} words, {runs} runs: {r.dates} dates, {r.sure} with the certificate ({r.high} with a high term), {r.restarts} restarts ({r.twice} with repetitions), {r.pairs} pairs; runs with a wrong answer {r.runs}"
    need (r.wrong.headD 1 == 0 && r.badBase == 0 && r.badLog == 0 && r.dear == 0) "a leaf"
    all := { r with wrong := all.wrong.zipWith (· + ·) r.wrong, high := all.high + r.high, twice := all.twice + r.twice }
  IO.println s!"controls, all runs together: {all.wrong}"
  need (all.wrong.tail.all fun k => decide (0 < k)) "controls"
  need (decide (high ≤ all.high) && decide (twice ≤ all.twice)) "not vacuous"

end RangeLIS.BelowHalf.LeafTests
