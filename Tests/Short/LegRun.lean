import Tests.Short.LegRunToys

/-!
# Short proof, test: `legOf` and `lowOf` on small lives

Random points, events and saves.  After each command the side of the program is compared with brute force: the old scores at the date of the last save, the present ones (old plus helper, and after `finish` direct reads), and the exact test.
Printed: wrong answers; checks; checks in a period; checks after `finish`; entries that have changed; groups; largest number of saves in a life.
Planted errors (`Bug`): no cold start; `advance` after `renew`; the divider without `renew`.  Each must be noticed.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Toy

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve (Box)
open RangeLIS.Curve.Ind (Place Seed)

inductive Bug
  | none | cold | early | divider
  deriving DecidableEq

def next (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648
def draw (s m : ℕ) : ℕ := s / 65536 % m

/-- A kit whose cold start does nothing. -/
def noCold : LegKit := { toyLegKit with cold := fun _ s _ _ _ _ _ => return s }
def noColdLow : LowKit := { toyLowKit with cold := fun _ s _ _ _ _ _ => return s }
/-- `finish` that does nothing: a part that is asked for its new reads too early. -/
def lazyGroup : GMaker := { toyGroup with act := fun s D c => match c with
  | .finish => return (s, [])
  | c => toyGroup.act s D c }
/-- A divider that is never saved. -/
def lazyDivider : SMaker := { legWith toySolvers toyLegKit toyGroup with act := fun s D c => match c with
  | .renew => return s
  | c => (legWith toySolvers toyLegKit toyGroup).act s D c }

structure Tally where
  (wrong checks mid fin moved groups saves : ℕ)

def Tally.add (a b : Tally) : Tally := ⟨a.wrong + b.wrong, a.checks + b.checks, a.mid + b.mid, a.fin + b.fin, a.moved + b.moved, a.groups + b.groups, max a.saves b.saves⟩
instance : Repr Tally := ⟨fun t _ => repr (t.wrong, t.checks, t.mid, t.fin, t.moved, t.groups, t.saves)⟩

/-- Compare a side with the true matrices. -/
def check (s : Side) (rows cols : List ℤ) (A B : ℤ → ℤ → ℤ) (fin : Bool) : Bool × ℕ := Id.run do
  let mut ok := true
  let mut moved := 0
  for p in rows do
    for z in cols do
      if (s.old p z).val ≠ A p z then ok := false
      if (s.old p z).val + (s.diff.points [(p, z)]).val.headD bad ≠ B p z then ok := false
      if fin && (s.new p z).val ≠ B p z then ok := false
      if A p z ≠ B p z then moved := moved + 1
  let r₁ := rows.headD 0
  let c₁ := cols.headD 0
  for r₂ in rows do
    for c₂ in cols do
      let b : Box := ⟨r₁, r₂, c₁, c₂⟩
      let e := exactTest (fun p z => B p z - A p z) b
      match (s.diff.test [b]).val.headD none with
      | some c => if e ≠ some c then ok := false
      | none => pure ()
      if fin && (s.flat b).val ≠ e then ok := false
  return (ok, moved)

/-- One life.  `low`: a low rectangle with the divider `μ`, otherwise legs. -/
def life (low : Bool) (bug : Bug) (seed : ℕ) : Tally := Id.run do
  let mut s := next (next seed)
  let n := 3 + draw s 3
  s := next s
  let g := 2 + draw s 2
  let X := n + 2
  let a : ℤ := draw (next s) 2
  let b : ℤ := X
  let d : ℤ := 0
  let e : ℤ := n
  let mut Z : List PaperText.Below.Pt := []
  for i in List.range X do
    s := next s
    let h : ℤ := 1 + (draw s n : ℕ)
    s := next s
    if a < 1 + i ∧ draw s 3 ≠ 0 ∧ Z.all (fun c => c.2 ≠ h) then Z := Z ++ [(((1 + i : ℕ) : ℤ), h)]
  s := next s
  let μ : ℤ := 1 + (draw s n : ℕ)
  let mut src : List PaperText.Below.Pt := []
  let mut sl := b
  if !low then
    for h in List.range (n + 1) do
      s := next s
      if draw s 2 = 0 then src := src ++ [(sl, (h : ℤ))]; sl := max a (sl - draw (next s) 4)
  let i₀ : ℤ := if low then 0 else 1
  let G : Given := ⟨⟨100, g, 1⟩, ⟨X, n, #[]⟩, ⟨false, a, b, d, e, 0⟩, Z, src, i₀, 1, μ⟩
  let grp := if bug = .early then lazyGroup else toyGroup
  let leg' := legWith toySolvers (if bug = .cold then noCold else toyLegKit) grp
  let low' := lowWith toySolvers (if bug = .cold then noColdLow else toyLowKit) grp (if bug = .divider then lazyDivider else leg')
  let true' := fun (Z : List PaperText.Below.Pt) (p z : ℤ) => if low then tr n Z a b p z else leg n Z b (src.getD (p - i₀).toNat (0, 0)) z
  let rows := if low then ints d (μ - 1) else ints i₀ (i₀ + src.length - 1)
  let cols := if low then ints μ e else ints d e
  let mut st : leg'.State ⊕ low'.State := if low then .inr (low'.birth G).val else .inl (leg'.birth G).val
  let side := fun (st : leg'.State ⊕ low'.State) => match st with
    | .inl s => leg'.side s
    | .inr s => low'.side s
  let act := fun (st : leg'.State ⊕ low'.State) (D : ℕ) (c : Cmd) => match st with
    | .inl s => (Sum.inl (leg'.act s D c).val : leg'.State ⊕ low'.State)
    | .inr s => .inr (low'.act s D c).val
  let mut old := Z
  let mut now := Z
  let r := check (side st) rows cols (true' old) (true' now) false
  let mut T : Tally := ⟨if r.1 then 0 else 1, 1, 0, 0, r.2, (cutT g G.I Z (!low) src i₀ i₀).val.2.length, 0⟩
  let mut k := 0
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
      k := k + 1
      st := act st (D + 1) (.event v)
      let r := check (side st) rows cols (true' old) (true' now) false
      T := T.add ⟨if r.1 then 0 else 1, 1, 1, 0, r.2, 0, 0⟩
      s := next s
      if draw s 3 = 0 then
        st := act st (D + 1) .finish
        let r := check (side st) rows cols (true' old) (true' now) true
        T := T.add ⟨if r.1 then 0 else 1, 1, 0, 1, 0, 0, 0⟩
        st := act st (D + 1) .renew
        old := now
        k := 0
        let r := check (side st) rows cols (true' old) (true' now) false
        T := { T.add ⟨if r.1 then 0 else 1, 1, 0, 0, 0, 0, 0⟩ with saves := T.saves + 1 }
  return T

def many (low : Bool) (bug : Bug) (N from_ : ℕ) : Tally := (List.range N).foldl (fun t i => t.add (life low bug ((from_ + i) * 7919 + 13))) ⟨0, 0, 0, 0, 0, 0, 0⟩

end RangeLIS.Short.Toy

open RangeLIS.Short.Toy

#eval! many false .none 400 0
#eval! many true .none 250 0
#eval! many false .cold 15 0
#eval! many false .early 15 0
#eval! many true .cold 8 0
#eval! many true .early 8 0
#eval! many true .divider 250 0
