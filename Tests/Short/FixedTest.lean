import RangeLIS.Short.FixedDefs
import Tests.Short.LegRun

/-!
# lem:fixed, tests: the programs against brute force

`fixS V h leg` with the toy solver (it finds the present profiles from the old ones and the helpers of the parts alone).  Events with random slots and heights; after each one the change, every box from the first corner, and at the end `finish`.
Counters: wrong, checks, checks after `finish`, entries that have changed, runs with many points, with a third level, with `k > S` for few points.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed.Test

open RangeLIS.Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Short.Toy

def one (V : Solvers) (leg : Bool) (seed : ℕ) : List ℕ := Id.run do
  let mut s := next (next (seed * 7919 + 1))
  let n := 4 + draw s 5
  s := next s
  let S := 1 + draw s 3
  s := next s
  let g := 2 + draw s 2
  let X := n + 2
  let a : ℤ := draw (next s) 2
  let b : ℤ := X - (draw (next (next s)) 2 : ℕ)
  let d : ℤ := draw (next (next (next s))) 2
  let e : ℤ := n
  let mut Z : List PaperText.Below.Pt := []
  for i in List.range X do
    s := next s
    let h : ℤ := d + 1 + (draw s (e - d).toNat : ℕ)
    s := next s
    if a < 1 + i ∧ 1 + (i : ℤ) ≤ b ∧ draw s 4 ≠ 0 ∧ Z.all (fun c => c.2 ≠ h) then Z := Z ++ [(((1 + i : ℕ) : ℤ), h)]
  let mut src : List PaperText.Below.Pt := []
  let mut sl := b
  if leg then
    for h in List.range (e - d + 1).toNat do
      s := next s
      if draw s 2 = 0 then src := src ++ [(sl, d + (h : ℤ))]; sl := max a (sl - draw (next s) 4)
  let i₀ : ℤ := draw (next s) 3
  let G : Given := ⟨⟨S, g, 3⟩, ⟨X, n, #[]⟩, ⟨false, a, b, d, e, 0⟩, Z, src, i₀, 1, 0⟩
  let A := fixS V 3 leg
  let true' := fun (Z : List PaperText.Below.Pt) (p z : ℤ) => if leg then Toy.leg n Z b (src.getD (p - i₀).toNat (0, 0)) z else tr n Z a b p z
  let rows := if leg then ints i₀ (i₀ + src.length - 1) else ints d e
  let cols := ints d e
  let mut st := (A.birth G).val
  let mut now := Z
  let mut wrong := 0
  let mut checks := 0
  let mut moved := 0
  let mut k := 0
  for D in List.range 7 do
    s := next s
    let slot : ℤ := a + 1 + (draw s (b - a).toNat : ℕ)
    s := next s
    let h : ℤ := d + 1 + (draw s (e - d).toNat : ℕ)
    let v : Option Ev := match now.find? fun c => c.1 = slot with
      | some c => some ⟨c, false⟩
      | none => if now.all fun c => c.2 ≠ h then some ⟨(slot, h), true⟩ else none
    match v with
    | none => pure ()
    | some v =>
      now := put now v
      k := k + 1
      st := (A.act st (D + 1) (.event v)).val
      let r := check (A.side st) rows cols (true' Z) (true' now) false
      checks := checks + 1
      wrong := wrong + if r.1 then 0 else 1
      moved := moved + r.2
  let mut fin := 0
  if 0 < k then
    st := (A.act st 8 .finish).val
    let r := check (A.side st) rows cols (true' Z) (true' now) true
    fin := 1
    wrong := wrong + if r.1 then 0 else 1
  let m := Z.length
  return [wrong, checks, fin, moved, if m > S then 1 else 0, if (m + g - 1) / g > S then 1 else 0, if m ≤ S ∧ k > S then 1 else 0]

/-- The sum over the seeds `s, …`. -/
def all (V : Solvers) (leg : Bool) (s c : ℕ) : List ℕ := (List.range c).foldl (fun l i => l.zipWith (· + ·) (one V leg (s + i))) [0, 0, 0, 0, 0, 0, 0]

/-- A solver that takes the group 2 as if nothing had changed there. -/
def mutant : Solvers := { toySolvers with screen := fun n C d e K X k => toySolvers.screen n C d e K { X with group := fun f => if f = 2 then (X.group f).still else X.group f } k }

end RangeLIS.Short.Fixed.Test
