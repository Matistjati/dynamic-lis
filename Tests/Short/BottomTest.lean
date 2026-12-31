import RangeLIS.Short.BottomDefs
import Tests.Short.LegRun

/-!
# Bottom units: the program against brute force

Random lives with sources (also two in the same slot).  The checker is that of `LegRun.lean`: old and present reads, points and boxes of the screen, and the exact test.  Printed: wrong, checks, in the middle of a period, finished, entries that moved, (not used), saves; then the same for a mutant that forgets the new rectangles after a save; then the most flags minus `2k`, steps, and `S·events`-like size.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Bottom.Test

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Short.Toy

/-- `stale`: a mutant whose `renew` keeps the saved legs. -/
def run (stale : Bool) (seed : ℕ) : Tally := Id.run do
  let mut s := next (next seed)
  let n := 3 + draw s 4
  let X := n + 2
  s := next s
  let a : ℤ := draw s 2
  let b : ℤ := X
  let mut Z : List PaperText.Below.Pt := []
  for i in List.range X do
    s := next s
    let h : ℤ := 1 + (draw s n : ℕ)
    s := next s
    if a < 1 + i ∧ draw s 3 ≠ 0 ∧ Z.all (fun c => c.2 ≠ h) then Z := Z ++ [(((1 + i : ℕ) : ℤ), h)]
  let mut src : List PaperText.Below.Pt := []
  let mut sl := b
  for h in List.range (n + 1) do
    s := next s
    if draw s 2 = 0 then
      src := src ++ [(sl, (h : ℤ))]
      s := next s
      sl := max a (sl - draw s 4)
  let G : Given := ⟨⟨100, 16, 1⟩, ⟨X, n, #[]⟩, ⟨false, a, b, 0, n, 0⟩, Z, src, 5, 1, 0⟩
  let A := fun (Z : List PaperText.Below.Pt) (p z : ℤ) => leg n Z b (src.getD (p - 5).toNat (0, 0)) z
  let rows := ints 5 (5 + src.length - 1)
  let cols := ints 0 n
  let mut st := (bottom.birth G).val
  let mut old := Z
  let mut now := Z
  let r := check (bottom.side st) rows cols (A old) (A now) false
  let mut T : Tally := ⟨if r.1 then 0 else 1, 1, 0, 0, r.2, 0, 0⟩
  for D in List.range 9 do
    s := next s
    let slot : ℤ := a + 1 + (draw s (b - a).toNat : ℕ)
    s := next s
    let h : ℤ := 1 + (draw s n : ℕ)
    let v : Option Ev := match now.find? fun c => c.1 = slot with
      | some c => some ⟨c, false⟩
      | none => if now.all fun c => c.2 ≠ h then some ⟨(slot, h), true⟩ else none
    match v with
    | none => pure ()
    | some v =>
      now := put now v
      st := (bottom.act st (D + 1) (.event v)).val
      let r := check (bottom.side st) rows cols (A old) (A now) false
      T := T.add ⟨if r.1 then 0 else 1, 1, 1, 0, r.2, 0, 0⟩
      s := next s
      if draw s 3 = 0 then
        st := (bottom.act st (D + 1) .finish).val
        let r := check (bottom.side st) rows cols (A old) (A now) true
        T := T.add ⟨if r.1 then 0 else 1, 1, 0, 1, 0, 0, 0⟩
        let before := st
        st := (bottom.act st (D + 1) .renew).val
        if stale then st := st.map fun t => { t with old := (before.map BSt.old).getD t.old }
        old := now
        let r := check (bottom.side st) rows cols (A old) (A now) false
        T := { T.add ⟨if r.1 then 0 else 1, 1, 0, 0, 0, 0, 0⟩ with saves := T.saves + 1 }
  return T

def runs (stale : Bool) (N from_ : ℕ) : Tally := (List.range N).foldl (fun t i => t.add (run stale ((from_ + i) * 7919 + 13))) ⟨0, 0, 0, 0, 0, 0, 0⟩

def shows (t : Tally) : List ℕ := [t.wrong, t.checks, t.mid, t.fin, t.moved, t.saves]
#eval shows (runs false 150 1)
#eval shows (runs true 60 1)

end RangeLIS.Short.Bottom.Test
