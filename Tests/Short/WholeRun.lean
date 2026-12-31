import Tests.Short.WholeDefs

/-!
# The whole program against brute force, part 3: histories and the comparison of the answers

A history is made on a permutation-like set of points (one for each slot and for each height).  *Assign* the height `h` to the slot `p`: up to two deletions and one insertion.  After every event questions `(x, z)`: the full range, `z = x`, `z = x + 1`, and random ones.  Epochs of `E` events: the outermost group is born again after each.

**Results of 30 December 2026** (native, `scripts/check_short.sh full`; the real leaf unit or its table, see `WholeToy`, `WholeOracle`):
* outer layers (group, crossing, cells, fixed dates, questions; legs and low rectangles from tables), up to 5 levels, `n = 60 … 300`: 153 histories, 511 768 questions, one wrong, a layer that misses;
* every part real and audited after its commands on the levels 1 to 3, `n = 12, 32`: 69 finished histories, no error of a part, 4 wrong answers, all layers that miss;
* nine planted errors (`Cfg.bug`): eight are seen in the final answers, number 7 by the audit of the group.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Whole

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Seed)

/-- The points as two tables, `0`: none. -/
structure Pos where
  hs : Array ℕ
  ss : Array ℕ

def Pos.del (P : Pos) (p : ℕ) : Pos × List Ev := match P.hs.getD p 0 with
  | 0 => (P, [])
  | h => (⟨P.hs.set! p 0, P.ss.set! h 0⟩, [⟨((p : ℤ), (h : ℤ)), false⟩])
def Pos.ins (P : Pos) (p h : ℕ) : Pos × List Ev := (⟨P.hs.set! p h, P.ss.set! h p⟩, [⟨((p : ℤ), (h : ℤ)), true⟩])
/-- *Assign*; `h = 0`: only delete. -/
def Pos.assign (P : Pos) (p h : ℕ) : Pos × List Ev :=
  if h ≠ 0 ∧ P.hs.getD p 0 = h then (P, []) else
  let a := P.del p
  if h = 0 then a else
  let o := P.ss.getD h 0
  let b := if o = 0 then (a.1, []) else a.1.del o
  let d := b.1.ins p h
  (d.1, a.2 ++ b.2 ++ d.2)

def modeName (k : ℕ) : String := ["random", "one-place", "sorted", "decreasing", "blocks", "few-values", "restore", "near-sorted", "wide"].getD k "?"

/-- The first height of the slot `p` of `n`. -/
def shape (mode n s p : ℕ) : ℕ := match mode with
  | 2 | 7 | 6 => p
  | 3 => n + 1 - p
  | 4 => let b := 7; let q := (p - 1) / b; min n (q * b + (b - (p - 1) % b))
  | 8 => let b := max 2 (n / 12); let q := (p - 1) / b; min n (q * b + (b - (p - 1) % b))
  | 5 => let q := draw (s + 977 * p) 5; let k := n / 5; min n (q * k + (k - (p - 1) * k / n))
  | _ => 1 + draw (s + 7919 * p) n

/-- The history: the points at the beginning, and `m` events or a few more. -/
def history (mode n m seed : ℕ) : List P2 × List Ev := Id.run do
  let mut P : Pos := ⟨Array.replicate (n + 1) 0, Array.replicate (n + 1) 0⟩
  let mut s := next (next (seed * 1000 + 13 * mode + 7))
  for p in [1:n + 1] do
    s := next s
    let h := shape mode n seed p
    let h := if mode = 7 ∨ mode = 4 then min n (max 1 (h + draw s 7 - 3)) else h
    if P.ss.getD h 0 = 0 ∧ draw (next s) 8 ≠ 0 then P := (P.ins p h).1
  let mut Z : List P2 := []
  for p in [1:n + 1] do
    if P.hs.getD p 0 ≠ 0 then Z := ((p : ℤ), (P.hs.getD p 0 : ℤ)) :: Z
  let mut es : Array Ev := #[]
  let hot := 1 + draw (next s) n
  for t in [0:m] do
    if es.size < m then
      s := next s
      let p := 1 + draw s n
      s := next s
      let r := draw s 100
      s := next s
      let near := min n (max 1 (shape mode n seed p + draw s 9 - 4))
      let (p, h) := match mode with
        | 1 => (hot, if r < 20 then 0 else 1 + draw s n)
        | 2 | 3 | 7 => (p, if r < 25 then 0 else near)
        | 4 | 8 => (p, if r < 25 then 0 else near)
        | 5 => (p, if r < 25 then 0 else shape 5 n (s % 1000) p)
        | 6 => (1 + (hot + t / 6) % n, if t % 3 = 0 then 0 else if t % 3 = 1 then 1 + draw s n else shape 6 n seed (1 + (hot + t / 6) % n))
        | _ => (p, if r < 35 then 0 else 1 + draw s n)
      let a := P.assign p h
      P := a.1
      es := es ++ a.2.toArray
  return (Z.reverse, es.toList)

/-- Why is the answer `v` for `(x, z)` wrong?  `miss`: the term is high and `v` is the best true offer of its layers, so the sample is not dense here (allowed for tiny numbers); everything else is a `FAULT`. **Too weak alone:** a program whose layers are wrong from
their birth on, or a crossing that is never suspended, gives a `miss` here, too. -/
def verdict (V : GView) (n : ℕ) (now : List P2) (x z v : ℤ) : String :=
  let ts := (V.ends z).val.filterMap fun j => (V.term j).val
  match ts.filter fun τ => decide (τ.box.X₀ ≤ x ∧ x ≤ τ.box.X₁) with
  | [τ] => match τ.body with
    | .ord _ => "FAULT ord"
    | .high ls =>
      let best := ls.foldl (fun b l => l.ps.foldl (fun b p => if x ≤ p.2 ∧ p.2 ≤ z then
          max b ((lower (tails now 0 x p.1) (p.2 + 1) : ℤ) + (lower (tails now p.1 p.2 n) (z + 1) : ℤ)) else b) b) 0
      if best = v then "miss" else s!"FAULT high, offer {best}"
  | l => s!"FAULT {l.length} terms"

/-- One run; prints one line for each wrong answer; returns (wrong, questions). -/
def play (c : Cfg) (n E asks : ℕ) (Z : List P2) (es : List Ev) (seed : ℕ) : IO (ℕ × ℕ) := do
  let G := tower c c.h
  let A := rootOf G (asker c G) ⟨c.S, c.g, c.h⟩
  let mut s := next (seed + 99)
  let mut χ : Array ℕ := #[]
  for _ in [0:c.layers] do
    s := next s
    χ := χ.push (draw s 100000)
  let sd : Seed := ⟨n, n, χ⟩
  let mut now := Z
  let mut st := (A.birth sd ⟨false, 0, n, 0, n, 0⟩ Z).val
  let mut bad := 0
  let mut all := 0
  let mut D := 0
  for v in es do
    if D ≠ 0 ∧ D % E = 0 then st := (A.birth sd ⟨false, 0, n, 0, n, D⟩ now).val
    D := D + 1
    st := (A.event st D v).val
    now := Toy.put now v
    for q in [0:asks] do
      s := next s
      let a : ℤ := (draw s (n + 1) : ℕ)
      s := next s
      let b : ℤ := (draw s (n + 1) : ℕ)
      let (x, z) : ℤ × ℤ := if q = 0 then (0, n) else if q = 1 then (a, a) else if q = 2 then (min a (n - 1), min a (n - 1) + 1) else (min a b, max a b)
      let r := A.ask st x z
      let t : ℤ := lower (tails now 0 x n) (z + 1)
      all := all + 1
      if c.meter then
        IO.println s!"Q {r.cost} {D} {x} {z} {(← IO.monoMsNow) % 1000000}"
        (← IO.getStdout).flush
      if r.val ≠ t then
        bad := bad + 1
        IO.println s!"W date {D} question {x} {z}: {r.val}, right {t}, {verdict (G.view st.1.1) n now x z r.val}"
  return (bad, all)

/-- `S g h M V u bug audit meter rate n E m mode seed count asks toy layers cut flags w cutLeg ghost qS` -/
def main' (args : List String) : IO Unit := do
  let a := args.map fun s => s.toNat?.getD 0
  let f := fun i => a.getD i 0
  let c : Cfg := { S := f 0, g := f 1, h := f 2, M := f 3, V := f 4, u := f 5, bug := f 6, audit := f 7 == 1, meter := f 8 == 1, rate := f 9, toy := f 17 == 1, layers := if f 18 = 0 then 4 else f 18, cut := f 19, cutLeg := if f 22 = 0 then f 19 else f 22, ghost := f 23 == 1, qS := f 24, flags := f 20, w := if f 21 = 0 then 10 else f 21 }
  let mut bad := 0
  let mut all := 0
  for i in [0:f 15] do
    let seed := f 14 + i
    let (Z, es) := history (f 13) (f 10) (f 12) seed
    IO.eprintln s!"RUN {modeName (f 13)} {seed}"
    let t₀ ← IO.monoMsNow
    let r ← play c (f 10) (f 11) (f 16) Z es seed
    IO.println s!"R {modeName (f 13)} seed {seed}: points {Z.length} events {es.length} wrong {r.1} of {r.2}, {(← IO.monoMsNow) - t₀} ms"
    (← IO.getStdout).flush
    bad := bad + r.1
    all := all + r.2
  IO.println s!"T {bad} {all}"

end RangeLIS.Short.Whole
