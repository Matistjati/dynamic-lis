import Tests.Short.LegRun

/-!
# Short proof, test: `lowOf` on lives with the special cases, counted

As `LegRun`, but only low rectangles, and it is counted how often each special case occurs together with a right answer:
suspensions in the middle of a period; groups without an event in a period that ends; groups without points; a group all of whose terms end at the divider or begin there; equal neighbouring cuts; rectangles without points at birth; the divider at the top; periods without an event of the divider calculation.
-/

set_option autoImplicit false

namespace RangeLIS.Short.LowT

open Steps Toy
open RangeLIS.PaperText.Below (Ev)

structure Seen where
  (wrong checks susp quiet empty onCut eqCut bare top still : ℕ)
  deriving Repr

def Seen.add (a b : Seen) : Seen := ⟨a.wrong + b.wrong, a.checks + b.checks, a.susp + b.susp, a.quiet + b.quiet, a.empty + b.empty, a.onCut + b.onCut, a.eqCut + b.eqCut, a.bare + b.bare, a.top + b.top, a.still + b.still⟩

/-- One life; `few`: most slots stay free at birth, `last`: the last slot gets a point. -/
def lowLife (few last : Bool) (seed : ℕ) : Seen := Id.run do
  let mut s := next (next seed)
  let n := 3 + draw s 3
  s := next s
  let g := 2 + draw s 2
  let X := n + 2
  let a : ℤ := draw (next s) 2
  let b : ℤ := X
  let e : ℤ := n
  let mut Z : List PaperText.Below.Pt := []
  for i in List.range X do
    s := next s
    let h : ℤ := 1 + (draw s n : ℕ)
    s := next s
    let take := if last && i + 1 == X then true else if few then draw s 5 == 0 else draw s 3 != 0
    if a < 1 + i ∧ take ∧ Z.all (fun c => c.2 ≠ h) then Z := Z ++ [(((1 + i : ℕ) : ℤ), h)]
  s := next s
  let μ : ℤ := if draw s 4 = 0 then e else 1 + (draw (next s) n : ℕ)
  let G : Given := ⟨⟨100, g, 1⟩, ⟨X, n, #[]⟩, ⟨false, a, b, 0, e, 0⟩, Z, [], 0, 1, μ⟩
  let low := lowWith toySolvers toyLowKit toyGroup (legWith toySolvers toyLegKit toyGroup)
  let true' := fun (Z : List PaperText.Below.Pt) (p z : ℤ) => tr n Z a b p z
  let rows := ints 0 (μ - 1)
  let cols := ints μ e
  let mut st := (low.birth G).val
  let (C, Zs) := (cutT g G.I Z false [] 0 μ).val
  let cs := (List.range (C.t + 1)).map C.cut
  let r := check (low.side st) rows cols (true' Z) (true' Z) false
  let mut T : Seen := ⟨if r.1 then 0 else 1, 1, 0, 0, (Zs.filter List.isEmpty).length, if (e + 1) / 2 = μ then 1 else 0, ((cs.zip cs.tail).filter fun p => p.1 == p.2).length, if Z.isEmpty then 1 else 0, if μ = e then 1 else 0, 0⟩
  let mut now := Z
  let mut old := Z
  let mut evs : List Ev := []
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
      evs := v :: evs
      let before := st.seats.toList.map fun x => ((toyGroup.view x.s).all.val.length, (toyGroup.view x.s).all.val.headD 0)
      st := (low.act st (D + 1) (.event v)).val
      let after := st.seats.toList.map fun x => ((toyGroup.view x.s).all.val.length, (toyGroup.view x.s).all.val.headD 0)
      let r := check (low.side st) rows cols (true' old) (true' now) false
      T := T.add ⟨if r.1 then 0 else 1, 1, ((before.zip after).filter fun p => p.1 != p.2).length, 0, 0, 0, 0, 0, 0, 0⟩
      s := next s
      if draw s 3 = 0 then
        st := (low.act st (D + 1) .finish).val
        let r := check (low.side st) rows cols (true' old) (true' now) true
        let q := ((cs.zip cs.tail).filter fun p => evs.all fun v => ¬ (p.1 < v.c.1 ∧ v.c.1 ≤ p.2)).length
        T := T.add ⟨if r.1 then 0 else 1, 1, 0, q, 0, 0, 0, 0, 0, if evs.all fun v => μ < v.c.2 then 1 else 0⟩
        st := (low.act st (D + 1) .renew).val
        old := now
        evs := []
        let r := check (low.side st) rows cols (true' old) (true' now) false
        T := T.add ⟨if r.1 then 0 else 1, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
  return T

def lows (few last : Bool) (N from_ : ℕ) : Seen := (List.range N).foldl (fun t i => t.add (lowLife few last ((from_ + i) * 7919 + 13))) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

end RangeLIS.Short.LowT

open RangeLIS.Short.LowT

#eval! lows false false 60 0
#eval! lows false true 60 1000
#eval! lows true true 60 2000
#eval! lows true false 60 3000
