import Tests.Short.WholeToy

/-!
# The whole program against brute force: the true side in the place of a real one

In full depth a question multiplies the logarithms of all levels.  So there are two kinds of runs: *deep* ones (everything real, tiny sizes), and *cut* ones: on the levels `≤ cut` each part with one matrix works and is compared with brute force after each command, but its parent is given `truth`, the same matrix from tables.  By induction on the level a cut run tests the same thing, part by part, on the lives that really occur.
Before `finish` some boxes on which the change is constant are flagged too, as the contract allows.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Whole

open Steps
open RangeLIS.Curve (Box)

/-- Rows of a matrix: for the sources (`src`), or for all sites. -/
structure Truth2 where
  G : Given
  legs : Bool
  A : Array ℤ × Array (Array ℤ)
  B : Array ℤ × Array (Array ℤ)
  cuts : List ℤ

def rowsTab (legs : Bool) (G : Given) (Z : List P2) : Array ℤ × Array (Array ℤ) :=
  if legs then (#[], (G.src.map fun v => tails Z v.1 v.2 G.I.b).toArray) else tabOf G.I Z

def truthOf (legs : Bool) (G : Given) (old now : List P2) : Truth2 :=
  ⟨G, legs, rowsTab legs G old, rowsTab legs G now, ((old ++ now).map Prod.snd ++ if legs then G.src.map Prod.snd else []).mergeSort (· ≤ ·)⟩

def Truth2.read (s : Truth2) (T : Array ℤ × Array (Array ℤ)) (srcs : Array P2) (x z : ℤ) : ℤ :=
  let Ω := Om s.G.sd.n
  if s.legs then
    let i := (x - s.G.i₀).toNat
    let v := srcs.getD i (0, 0)
    if z < v.2 then -Ω * (v.2 - z) else lower (T.2.getD i #[]) (z + 1)
  else readTab Ω T x z

def Truth2.exact (s : Truth2) (srcs : Array P2) (b : Box) : Option ℤ :=
  let D := fun x z => s.read s.B srcs x z - s.read s.A srcs x z
  let cut := fun (l r : ℤ) => l :: s.cuts.filter fun h => decide (l < h ∧ h ≤ r)
  let c := D b.r₁ b.c₁
  let rs := if s.legs then Toy.ints b.r₁ b.r₂ else cut b.r₁ b.r₂
  if ¬ s.legs ∧ b.c₁ < b.r₂ ∧ c ≠ 0 then none else
  if rs.all fun x => ((cut b.c₁ b.c₂) ++ (if ¬ s.legs ∧ b.c₁ ≤ x ∧ x ≤ b.c₂ then [x] else [])).all fun z => D x z = c then some c else none

/-- `fin`: finished; `flags`: how often a constant box is flagged, one of so many (`0`: never). -/
def Truth2.side (s : Truth2) (fin : Bool) (flags : ℕ) : Side :=
  let srcs := s.G.src.toArray
  let D := fun x z => s.read s.B srcs x z - s.read s.A srcs x z
  ⟨fun x z => do tick; return s.read s.A srcs x z, fun x z => do tick; return if fin then s.read s.B srcs x z else Toy.bad,
   ⟨mapL fun x => D x.1 x.2, mapL fun b => if ¬ fin ∧ flags ≠ 0 ∧ (3 * b.r₁ + 5 * b.r₂ + 7 * b.c₁ + b.c₂) % flags = 0 then none else s.exact srcs b⟩,
   fun b => do tick; return if fin then s.exact srcs b else none⟩

end RangeLIS.Short.Whole
