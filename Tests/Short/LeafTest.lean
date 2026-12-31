import RangeLIS.Short.LeafDefs
import Tests.Short.LegRun

/-!
# Leaf units: the program against brute force

Small numbers (`S = 4 … 8`, `M = 2`), almost increasing points, so that crossings, low rectangles and high terms occur.  After each command every entry of every term and of every leg, old and present, points and boxes of the screens, and the exact tests are compared with brute force; so are `ends`, `sites`, `marked`, the partition of the pairs, and the rows.
Printed: wrong, checks, high terms, marked high terms, marked ordinary terms, entries that moved, finished checks with a moved entry; then for a mutant that forgets the changes of second legs.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf.Test

open RangeLIS.PaperText.Below (Ev innerT)
open RangeLIS.Short.Toy
open RangeLIS.Curve (Box)

def site (S : ℕ) (G : Given) : Curve.Little.Site := { siteOf G with S := S, M := 2, η := 100 }

/-- One matrix. -/
def one (s : Side) (rows cols : List ℤ) (A B : ℤ → ℤ → ℤ) (fin : Bool) : Bool × ℕ := check s rows cols A B fin

structure Sum where
  wrong : ℕ := 0
  checks : ℕ := 0
  high : ℕ := 0
  highOn : ℕ := 0
  ordOn : ℕ := 0
  moved : ℕ := 0
  finMoved : ℕ := 0

def Sum.show (t : Sum) : List ℕ := [t.wrong, t.checks, t.high, t.highOn, t.ordOn, t.moved, t.finMoved]

def viewCheck (n : ℕ) (a b e : ℤ) (V : GView) (Y Y' : List PaperText.Below.Pt) (evs : List ℤ) (fin : Bool) (t : Sum) : Sum := Id.run do
  let mut t := t
  let all := V.all.val
  let T := fun (Y : List PaperText.Below.Pt) => tr n Y a b
  let boxes := all.filterMap fun j => (V.term j).val.map fun τ => (j, τ)
  if boxes.length ≠ all.length then t := { t with wrong := t.wrong + 1 }
  for x in ints 0 e do
    if ((V.sites x).val.mergeSort (· ≤ ·)) ≠ ((boxes.filter fun p => decide (p.2.box.X₀ ≤ x ∧ x ≤ p.2.box.X₁)).map Prod.fst).mergeSort (· ≤ ·) then t := { t with wrong := t.wrong + 1 }
    if ((V.ends x).val.mergeSort (· ≤ ·)) ≠ ((boxes.filter fun p => decide (p.2.box.C₀ ≤ x ∧ x ≤ p.2.box.C₁)).map Prod.fst).mergeSort (· ≤ ·) then t := { t with wrong := t.wrong + 1 }
    for z in ints x e do
      if (boxes.countP fun p => decide ((p.2.box.X₀ ≤ x ∧ x ≤ p.2.box.X₁) ∧ p.2.box.C₀ ≤ z ∧ z ≤ p.2.box.C₁)) ≠ 1 then t := { t with wrong := t.wrong + 1 }
  if (V.marked.val.mergeSort (· ≤ ·)) ≠ ((boxes.filter fun p => evs.any fun h => decide (p.2.box.X₀ < h ∧ h ≤ p.2.box.C₁)).map Prod.fst).mergeSort (· ≤ ·) then t := { t with wrong := t.wrong + 1 }
  for (_, τ) in boxes do
    let on := evs.any fun h => decide (τ.box.X₀ < h ∧ h ≤ τ.box.C₁)
    let X := ints τ.box.X₀ τ.box.X₁
    let C := ints τ.box.C₀ τ.box.C₁
    match τ.body with
    | .ord s =>
      let r := one s X C (T Y) (T Y') fin
      t := { t with wrong := t.wrong + (if r.1 then 0 else 1), checks := t.checks + 1, moved := t.moved + r.2, finMoved := t.finMoved + (if fin && decide (0 < r.2) then 1 else 0), ordOn := t.ordOn + if on then 1 else 0 }
    | .high ls =>
      t := { t with high := t.high + 1, highOn := t.highOn + if on then 1 else 0 }
      for l in ls do
        let P := ints 1 l.ps.size
        let f := fun (Y : List PaperText.Below.Pt) (x p : ℤ) => let v := l.mk' p; if x ≤ v.2 then Toy.lis Y a x v.1 v.2 else -Om n * (x - v.2)
        let g := fun (Y : List PaperText.Below.Pt) (p z : ℤ) => Toy.leg n Y b (l.mk' p) z
        let r := one l.fst X P (f Y) (f Y') fin
        let r' := one l.snd P C (g Y) (g Y') fin
        t := { t with wrong := t.wrong + (if r.1 then 0 else 1) + (if r'.1 then 0 else 1), checks := t.checks + 2, moved := t.moved + r.2 + r'.2, finMoved := t.finMoved + (if fin && decide (0 < r.2 + r'.2) then 1 else 0) }
  return t

def run (n S seed : ℕ) (len : ℕ) (mutant : Bool) (t : Sum) : Sum := Id.run do
  let mut t := t
  let mut s := next (next seed)
  let X : ℕ := n + 3
  -- almost increasing points
  let mut hs : List ℕ := (List.range n).map fun i => i + 1
  for i in List.range (n / 2) do
    s := next s
    let p := draw s n
    s := next s
    let q := min (n - 1) (p + draw s 5)
    let x := hs.getD p 0
    hs := (hs.set p (hs.getD q 0)).set q x
    if i = 0 then s := next s
  let mut Z : List PaperText.Below.Pt := []
  let mut i := 0
  for h in hs do
    i := i + 1
    s := next s
    if draw s 6 ≠ 0 then Z := Z ++ [((i : ℤ), (h : ℤ))]
  let mut χ : Array ℕ := #[]
  for _ in List.range 4 do
    s := next s
    χ := χ.push (draw s 1000)
  let G : Given := ⟨⟨S, 16, 1⟩, ⟨X, n, χ⟩, ⟨false, 0, X, 0, n, 0⟩, Z, [], 0, 1, 0⟩
  let A := leafOf innerT (site S)
  let mut st := (A.birth G).val
  let mut old := Z
  let mut now := Z
  let mut E : List ℤ := []
  t := viewCheck n 0 X n (A.view st) old now E false t
  let mut D := 0
  for _ in List.range len do
    s := next s
    let slot : ℤ := 1 + (draw s X : ℕ)
    s := next s
    let h : ℤ := max 1 (min n (slot - 2 + (draw s 5 : ℕ)))
    let v : Option Ev := match now.find? fun c => c.1 = slot with
      | some c => some ⟨c, false⟩
      | none => if now.all fun c => c.2 ≠ h then some ⟨(slot, h), true⟩ else none
    D := D + 1 + draw (next s) 2
    match v with
    | none => pure ()
    | some v =>
      now := put now v
      E := v.c.2 :: E
      let r := (A.act st D (.event v)).val
      if r.2 ≠ [] then t := { t with wrong := t.wrong + 1 }
      st := r.1
      t := viewCheck n 0 X n (A.view st) old now (if mutant then E.tail else E) false t
      s := next s
      if draw s 2 = 0 then
        st := (A.act st D .finish).val.1
        t := viewCheck n 0 X n (A.view st) old now E true t
        st := (A.act st D .renew).val.1
        old := now
        E := []
        t := viewCheck n 0 X n (A.view st) old now E false t
  return t

#eval (run 14 6 202 3 false {}).show

end RangeLIS.Short.Leaf.Test
