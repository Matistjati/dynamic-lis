import RangeLIS.PaperText.FDefs

/-!
# The terms of a partition (a section of an earlier version of the text, "Leaves and rectangles"), and what a small piece computes

A slab `(a,b]`, a range `[x₋,x₊]` of heights, the points `P₀` at the birth, and two numbers `Pm ≥ 1` (limit of a
leaf) and `V ≥ 1` (scale).  In a small piece `Pm = V = S`.
-/

namespace RangeLIS.PaperText.Below

/-- `μ = ⌊(α+β+1)/2⌋`. -/
def mid (α β : ℤ) : ℤ := (α + β + 1) / 2

/-- The class of a value: "The values below `256V` are cut into intervals of `V` values, and for each `e ≥ 0`
the values from `256·2^e V` up to `512·2^e V` are cut into `256` intervals of `2^e V` values."  The classes are
numbered in the order of the values. -/
def cls (V v : ℕ) : ℕ :=
  if v < 256 * V then v / V
  else 256 * Nat.log 2 (v / (256 * V)) + v / (2 ^ Nat.log 2 (v / (256 * V)) * V)

/-- A term: a leaf, or a rectangle of the node `[α,β]`: the low one, or the one with the classes `i`, `j`. -/
inductive Term where
  | leaf (α β : ℤ)
  | low (α β : ℤ)
  | high (α β : ℤ) (i j : ℕ)
deriving DecidableEq

/-- Is the term a high rectangle? -/
def Term.isHigh : Term → Bool
  | .high .. => true
  | _ => false

variable (P₀ : Finset Pt) (a b : ℤ) (Pm V : ℕ)

/-- The starts of a term. -/
def Term.rows : Term → Finset ℤ
  | .leaf α β => Finset.Icc α β
  | .low α β => (Finset.Ico α (mid α β)).filter fun x => tr P₀ a b x (mid α β) < 256 * V
  | .high α β i _ => (Finset.Ico α (mid α β)).filter fun x => cls V (tr P₀ a b x (mid α β)) = i

/-- The ends of a term. -/
def Term.ends : Term → Finset ℤ
  | .leaf α β => Finset.Icc α β
  | .low α β => (Finset.Icc (mid α β) β).filter fun z => tr P₀ a b (mid α β) z < 256 * V
  | .high α β _ j => (Finset.Icc (mid α β) β).filter fun z => cls V (tr P₀ a b (mid α β) z) = j

/-- The least element of a finite set (`0` for the empty set, which does not occur). -/
def lo (A : Finset ℤ) : ℤ := if h : A.Nonempty then A.min' h else 0
/-- The greatest element. -/
def hi (A : Finset ℤ) : ℤ := if h : A.Nonempty then A.max' h else 0

/-- The span of a term consists of the points with heights in `(x₁, z₂]`: its first start and its last end. -/
def Term.x₁ (η : Term) : ℤ := lo (η.rows P₀ a b V)
@[inherit_doc Term.x₁] def Term.z₂ (η : Term) : ℤ := hi (η.ends P₀ a b V)

/-- The high rectangles of a node: one for each pair of classes that occurs, but not if both values are below
`256V`. -/
def highs (α β : ℤ) : Finset Term :=
  (((Finset.Ico α (mid α β)) ×ˢ (Finset.Icc (mid α β) β)).filter fun p =>
      ¬ (tr P₀ a b p.1 (mid α β) < 256 * V ∧ tr P₀ a b (mid α β) p.2 < 256 * V)).image fun p =>
    .high α β (cls V (tr P₀ a b p.1 (mid α β))) (cls V (tr P₀ a b (mid α β) p.2))

/-- The terms below the node `[α,β]`.  The first argument only makes the recursion end; every number that is at
least `β - α` gives the same set. -/
def termsAux : ℕ → ℤ → ℤ → Finset Term
  | 0, α, β => {.leaf α β}
  | k + 1, α, β =>
    if (btw P₀ (a, α) (b, β)).card ≤ Pm then {.leaf α β}
    else insert (.low α β) (highs P₀ a b V α β) ∪
      (termsAux k α (mid α β - 1) ∪ termsAux k (mid α β) β)

/-- All terms of the range `[x₋,x₊]`. -/
def terms (xm xp : ℤ) : Finset Term := termsAux P₀ a b Pm V (xp - xm).toNat xm xp

/-- The pair `(x,z)` belongs to the term. -/
def Term.Mem (η : Term) (x z : ℤ) : Prop := x ∈ η.rows P₀ a b V ∧ z ∈ η.ends P₀ a b V ∧ x ≤ z

variable {Q : ℕ} (χ : Fin Q → ℕ)

/-- A term is *good* for the points `P` if it is no high rectangle or each of its pairs is hit by more than
`3Q/4` layers (Definition "good"). -/
def Term.Good (P : Finset Pt) (η : Term) : Prop :=
  η.isHigh → ∀ x z, η.Mem P₀ a b V x z → GoodPair χ P₀ P a b (η.x₁ P₀ a b V) (η.z₂ P₀ a b V) x z

/-! ### A small piece -/

/-- A small piece: slab, range of heights, points at the birth, and the size `S`. -/
structure Piece where
  a : ℤ
  b : ℤ
  xm : ℤ
  xp : ℤ
  P₀ : Finset Pt
  S : ℕ

namespace Piece
variable (pc : Piece)

/-- "We take the partition of §partition with `P = V = S`." -/
def terms : Finset Term := Below.terms pc.P₀ pc.a pc.b pc.S pc.S pc.xm pc.xp

/-- "all high rectangles of the piece are good" at a date with the points `P`. -/
def Good (P : Finset Pt) : Prop := ∀ η ∈ pc.terms, η.Good pc.P₀ pc.a pc.b pc.S χ P

/-- The starts of a term that an input uses at the end `z`. -/
def used (η : Term) (l z : ℤ) : Finset ℤ := (η.rows pc.P₀ pc.a pc.b pc.S).filter fun s => l ≤ s ∧ s ≤ z

/-- First live maximum of a layer: `w(p) = max_s (ω(s) + ch((a,s),p))` over the used rows `s ≤ p₂`. -/
def first (P : Finset Pt) (η : Term) (l : ℤ) (ω : ℤ → ℤ) (p : Pt) : WithBot ℤ :=
  maxW (pc.used η l p.2) fun s => ω s + ch P (pc.a, s) p

/-- Second live maximum of a layer `L`: `max_p (w(p) + ch(p,(b,z)))` over the pivots with `p₂ ≤ z`. -/
def second (P : Finset Pt) (η : Term) (L : Finset Pt) (l : ℤ) (ω : ℤ → ℤ) (z : ℤ) : WithBot ℤ :=
  (L.filter fun p => p.2 ≤ z).sup fun p => pc.first P η l ω p + ((ch P p (pc.b, z) : ℤ) : WithBot ℤ)

/-- The layer that the `q`-th random number selects in the term. -/
def lay (η : Term) (q : Fin Q) : Finset Pt :=
  layer pc.P₀ pc.a pc.b (η.x₁ pc.P₀ pc.a pc.b pc.S) (η.z₂ pc.P₀ pc.a pc.b pc.S) (χ q)

/-- The value of a term as the piece computes it: from the short transfer in a leaf or a low rectangle, and "the
largest value over the layers" in a high rectangle. -/
def termVal (P : Finset Pt) (η : Term) (l : ℤ) (ω : ℤ → ℤ) (z : ℤ) : WithBot ℤ :=
  if η.isHigh then Finset.univ.sup fun q => pc.second P η (pc.lay χ η q) l ω z
  else maxW (pc.used η l z) fun s => ω s + tr P pc.a pc.b s z

/-- `V_η(z)`: "the maximum over its rows". -/
def trueVal (P : Finset Pt) (η : Term) (l : ℤ) (ω : ℤ → ℤ) (z : ℤ) : WithBot ℤ :=
  maxW (pc.used η l z) fun s => ω s + tr P pc.a pc.b s z

/-- Operation (e), the value: "`g_i(z)` is the largest maximum of these terms", those with the end `z`. -/
def read (P : Finset Pt) (l : ℤ) (ω : ℤ → ℤ) (z : ℤ) : WithBot ℤ :=
  (pc.terms.filter fun η => z ∈ η.ends pc.P₀ pc.a pc.b pc.S).sup fun η => pc.termVal χ P η l ω z

end Piece

end RangeLIS.PaperText.Below
