import Tests.Short.WholeCheck

/-!
# The whole program against brute force: a cheap leaf unit

The real leaf unit takes `10⁵ … 10⁷` steps for a birth with 2 … 16 points (its polylogarithms are large).  For long histories a table takes its place: terms of a small tree of heights, all ordinary; reads from tails, exact screens on the classes of heights between the points.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Whole

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve (Box)
open RangeLIS.Curve.Ind (Place)
open Pass (Term)

structure TLeaf where
  G : Given
  old : List P2
  now : List P2
  /-- the classes of sites at the two dates: heights, and the tails for each class -/
  A : Array ℤ × Array (Array ℤ)
  B : Array ℤ × Array (Array ℤ)
  ts : List (ℕ × Term × Bool)
  vs : List ℤ
  fin : Bool

def tabOf (I : Place) (Z : List P2) : Array ℤ × Array (Array ℤ) :=
  let H := (Z.map Prod.snd).mergeSort (· ≤ ·)
  (H.toArray, ((I.d :: H).map fun x => tails Z I.a x I.b).toArray)

/-- The score; the site `x` has the class of the last point height `≤ x`. -/
def readTab (Ω : ℤ) (T : Array ℤ × Array (Array ℤ)) (x z : ℤ) : ℤ := if z < x then -Ω * (x - z) else lower (T.2.getD (lower T.1 (x + 1)) #[]) (z + 1)

def TLeaf.exact (s : TLeaf) (b : Box) : Option ℤ :=
  let Ω := Om s.G.sd.n
  let D := fun x z => readTab Ω s.B x z - readTab Ω s.A x z
  let hs := (s.old ++ s.now).map Prod.snd
  let cut := fun (l r : ℤ) => l :: hs.filter fun h => decide (l < h ∧ h ≤ r)
  -- entries with `z < x` do not change; so one of them is a class of its own
  let c := D b.r₁ b.c₁
  let low := decide (b.c₁ < b.r₂) && c != 0
  if low then none else
  if (cut b.r₁ b.r₂).all fun x => ((cut b.c₁ b.c₂) ++ (if b.c₁ ≤ x ∧ x ≤ b.c₂ then [x] else [])).all fun z => D x z = c then some c else none

def TLeaf.side (s : TLeaf) : Side :=
  let Ω := Om s.G.sd.n
  let D := fun x z => readTab Ω s.B x z - readTab Ω s.A x z
  ⟨fun x z => do tick; return readTab Ω s.A x z, fun x z => do tick; return if s.fin then readTab Ω s.B x z else Toy.bad, ⟨mapL fun x => D x.1 x.2, mapL s.exact⟩, fun b => do tick; return if s.fin then s.exact b else none⟩

def toyLeaf : GMaker where
  State := TLeaf
  birth G := do
    let m ← lenL G.Z
    tick
    let T := tabOf G.I G.Z
    return ⟨G, G.Z, G.Z, T, T, Toy.cutTerms 0 G.I.d G.I.e (if m ≤ 2 then 0 else 2), [], false⟩
  act s _ c := do
    tick
    return (match c with
    | .event v => let Z := Toy.put s.now v; { s with now := Z, B := tabOf s.G.I Z, vs := v.c.2 :: s.vs, fin := false }
    | .finish => { s with fin := true }
    | .renew => { s with old := s.now, A := s.B, vs := [], fin := false }, [])
  view s :=
    let rows := fun (t : Term) => ((s.G.Z.map Prod.snd).mergeSort (· ≤ ·)).filterMap fun h => if t.X₀ < h ∧ h ≤ t.X₁ then some (h - 1) else none
    { all := return s.ts.map Prod.fst
      term := fun j => return (s.ts.find? fun t => t.1 = j).map fun t => ⟨t.2.1, t.2.2, .ord s.side, rows t.2.1 ++ [t.2.1.X₁], 1, s.old.length + s.now.length + s.G.Z.length⟩
      ends := fun z => return (s.ts.filter fun t => decide (t.2.1.C₀ ≤ z ∧ z ≤ t.2.1.C₁)).map Prod.fst
      sites := fun x => return (s.ts.filter fun t => decide (t.2.1.X₀ ≤ x ∧ x ≤ t.2.1.X₁)).map Prod.fst
      marked := return (s.ts.filter fun t => s.vs.any fun v => decide (t.2.1.X₀ < v ∧ v ≤ t.2.1.C₁)).map Prod.fst
      legs := idleSide }

end RangeLIS.Short.Whole
