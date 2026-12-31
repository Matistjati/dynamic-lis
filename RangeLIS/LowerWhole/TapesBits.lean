module

public import RangeLIS.LowerWhole.TapesCut

/-!
# Exact fair-bit seeds for the resulting OMv algorithms

The three tape-based reductions have explicit bijections from bit strings. In the paid
case these include the masking ranks. The definitions describe how to index a uniform
seed, allowing the uniform word RAM to sample only the entries it uses.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Tapes

structure Draw (α : Type) where
  size : ℕ
  use : Bits size ≃ α

namespace Draw

variable {α β : Type}

def tape (k : ℕ) : Draw (Bits k) := ⟨k, Equiv.refl _⟩

def pair (x : Draw α) (y : Draw β) : Draw (α × β) :=
  ⟨x.size + y.size, (Fin.appendEquiv _ _).symm.trans (Equiv.prodCongr x.use y.use)⟩

def many (n : ℕ) (x : Draw α) : Draw (Fin n → α) :=
  ⟨n * x.size, (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    ((Equiv.curry _ _ _).trans (Equiv.arrowCongr (Equiv.refl _) x.use))⟩

def rank (k : ℕ) : Draw (Fin (2 ^ k)) :=
  ⟨k, (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv⟩

def masks (n : ℕ) : Draw (Masks.Tables n) :=
  many (copiesHalf n) (many n (rank (Masks.bits n)))

/-- Number of bits needed to sample all rank tables versus the matrix input charge.
Before the tile overhead, the bound 540 n² is tight at dimension two. -/
def RankCharge : Prop :=
  ∀ n kb tiles : ℕ, 1 ≤ n → 1 ≤ kb →
    (masks n).size ≤ 540 * (kb * (n * n + tiles + 1))

def triple (k : ℕ) : Draw (Three (Bits k)) :=
  (tape k).pair ((tape k).pair (tape k))

def voters (m W d h : ℕ) := many (2 * m) (triple (fuel W d h))

variable (kb x y H : ℕ) (D : Machine) (W d p : ℕ) (q c a : ℚ)

def auto (n : ℕ) : Draw ((rparityAlg kb x y H (D.auto W d).toRW p q c a).Seed n) :=
  voters (copiesHalf n) W d (horizonW parProg (sizes x y H n) n + 1)

def paid (b : ℚ) (n : ℕ) : Draw ((rmasksAlg kb x y H (D.paid W d) p q c a b).Seed n) :=
  (masks n).pair (voters (Masks.half n) W d (horizonW lenProg (sizes x y H n) n))

def fixed (n : ℕ) : Draw ((rthresholdAlg kb x y H (D.fixed W d) p q c a).Seed n) :=
  voters (copiesHalf n) W d (horizonW thresholdProg (sizes x y H n) n + 1)

end Draw

/-- A change of seed coordinates. Lazy generation and accounting for bit access still
require an implementation argument on the RAM. -/
def fair (A : ROMvAlg) (s : ∀ n, Draw (A.Seed n)) : ROMvAlg where
  Seed n := Bits (s n).size
  seedFin _ := inferInstance
  seedNe _ := inferInstance
  alg n u := A.alg n ((s n).use u)

/-- Exact transfer of error and cost guarantees, with polynomially many bit indices. -/
def FairSeed (A : ROMvAlg) (s : ∀ n, Draw (A.Seed n)) : Prop :=
  (ROMvCorrect (fair A s) ↔ ROMvCorrect A) ∧
  (∀ ε : ℝ, ROMvFast ε (fair A s) ↔ ROMvFast ε A) ∧
  ∃ K e : ℕ, ∀ n : ℕ, 1 ≤ n → (s n).size ≤ K * n ^ e

end Tapes
end RangeLIS.Lower.Whole
