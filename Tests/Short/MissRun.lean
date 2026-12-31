import Tests.Short.MissDefs
import Tests.Short.WholeRun

/-!
# Is a `miss` a miss?  Histories with their data for an independent check

`samp`: another sample for the same history and questions; `hand`: layers that are dense by construction.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Miss

open RangeLIS.Short.Whole
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Seed)

/-- One run; prints one line for each wrong answer; returns (wrong, questions). -/
def play (c : Cfg) (n E asks : ℕ) (Z : List P2) (es : List Ev) (seed samp : ℕ) (hand : Bool) : IO (ℕ × ℕ) := do
  let c := if hand then { c with hand := true, evs := es } else c
  let G := tower c c.h
  let A := rootOf G (asker c G) ⟨c.S, c.g, c.h⟩
  let mut s := next (seed + 99)
  let mut χ : Array ℕ := #[]
  for _ in [0:c.layers] do
    s := next s
    χ := χ.push (draw s 100000)
  if samp ≠ 0 then
    let mut s₂ := next (samp * 1000003 + seed)
    χ := #[]
    for _ in [0:c.layers] do
      s₂ := next s₂
      χ := χ.push (draw s₂ 100000)
  IO.println s!"N {n} {E} {c.M} {c.V} {c.u} {seed} {samp} {if hand then 1 else 0} | {χ.toList}"
  IO.println s!"Z {showPts Z}"
  for v in es do IO.println s!"V {if v.ins then 1 else 0} {v.c.1} {v.c.2}"
  let sd : Seed := ⟨n, n, χ⟩
  let mut now := Z
  let mut st := (A.birth sd ⟨false, 0, n, 0, n, 0⟩ Z).val
  let mut bad := 0
  let mut all := 0
  let mut D := 0
  for v in es do
    if D ≠ 0 ∧ D % E = 0 then
      IO.eprintln s!"P {D}"
      st := (A.birth sd ⟨false, 0, n, 0, n, D⟩ now).val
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
      IO.println s!"A {D} {x} {z} {r.val}"
      if c.meter then (← IO.getStdout).flush
      if r.val ≠ t then
        bad := bad + 1
        IO.println s!"W date {D} question {x} {z}: {r.val}, right {t}, {verdict (G.view st.1.1) n now x z r.val}"
  return (bad, all)

/-- `S g h M V u bug audit meter rate n E m mode seed count asks toy layers cut flags w cutLeg ghost qS samp hand` -/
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
    (← IO.getStderr).flush
    let t₀ ← IO.monoMsNow
    let r ← play c (f 10) (f 11) (f 16) Z es seed (f 25) (f 26 == 1)
    IO.println s!"R {modeName (f 13)} seed {seed}: points {Z.length} events {es.length} wrong {r.1} of {r.2}, {(← IO.monoMsNow) - t₀} ms"
    (← IO.getStdout).flush
    bad := bad + r.1
    all := all + r.2
  IO.println s!"T {bad} {all}"

end RangeLIS.Short.Miss
