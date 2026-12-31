module

public import RangeLIS.Lower.Chain

/-!
# The randomised lower bound (thm:lower-rand): model and construction (definitions only)

A part of a larger file of the development: only what the theorems and tests of this project use, `pr`, `ex`, `build`,
`coinNe`, `assign`, `coinFin`, `Coin`, `State`, `query`, `mk`, `RRLStruct`, `inst` and 11 more.
-/

@[expose] public section

namespace RangeLIS.Lower.Rand

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer

/-! ### Probability by counting -/

open Classical in
/-- The probability of `p` for a uniform element of the finite type `Ω`. -/
noncomputable def pr {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : ℝ :=
  ((Finset.univ.filter p).card : ℝ) / Fintype.card Ω

/-- The expectation of `f` for a uniform element of the finite type `Ω`. -/
noncomputable def ex {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω, f ω) / Fintype.card Ω

/-! ### Randomised range-LIS structures -/

/-- A randomised range-LIS structure: coins are drawn once, uniformly from the finite type
`Coin h` for the size bound `h`, and given to `build`. -/
structure RRLStruct where
  /-- the states -/
  State : Type
  /-- the coin outcomes for size bound `h` -/
  Coin : ℕ → Type
  /-- finitely many -/
  coinFin : ∀ h, Fintype (Coin h)
  /-- at least one -/
  coinNe : ∀ h, Nonempty (Coin h)
  /-- preprocessing with size bound `h` and coins `ω`: initial state and cost -/
  build : (h : ℕ) → Coin h → List ℤ → State × ℕ
  /-- `A[p] := y`: next state and cost -/
  assign : State → ℕ → ℤ → State × ℕ
  /-- `LIS(A[l..r])`: (answer, next state) and cost -/
  query : State → ℕ → ℕ → (ℕ × State) × ℕ

attribute [instance] RRLStruct.coinFin RRLStruct.coinNe

/-- The deterministic structure for size bound `h` and coins `ω`. -/
def RRLStruct.inst (D : RRLStruct) (h : ℕ) (ω : D.Coin h) : RLStruct :=
  ⟨D.State, D.build h ω, D.assign, D.query⟩

/-- Every query of every fixed valid sequence is answered correctly with probability at least
`2/3` (answer `j` compared with answer `j` of the specification `runOps`). -/
def RRLStruct.RCorrect (D : RRLStruct) : Prop :=
  ∀ (h : ℕ) (a : List ℤ) (ops : List Op), a.length ≤ h → ops.length ≤ h →
    ValidOps a.length ops → ∀ j, j < numQuery ops →
    2 / 3 ≤ pr (fun ω : D.Coin h =>
      ((D.inst h ω).exec ((D.inst h ω).build a).1 ops).2.1[j]? = (runOps (a.map some) ops).2[j]?)

/-! ### Randomised OMv algorithms -/

/-- A randomised online OMv algorithm: at dimension `n`, a uniform seed from a finite type, and
for each seed a deterministic online algorithm (used at dimension `n`). -/
structure ROMvAlg where
  /-- seeds at dimension `n` -/
  Seed : ℕ → Type
  /-- finitely many -/
  seedFin : ∀ n, Fintype (Seed n)
  /-- at least one -/
  seedNe : ∀ n, Nonempty (Seed n)
  /-- the algorithm for seed `ω` -/
  alg : (n : ℕ) → Seed n → OMvAlg

attribute [instance] ROMvAlg.seedFin ROMvAlg.seedNe

/-- Error probability at most `1/3` on every input (`n ≥ 1`, any matrix, `n` vectors). -/
def ROMvCorrect (B : ROMvAlg) : Prop :=
  ∀ n M (vs : List (ℕ → Bool)), 1 ≤ n → vs.length = n →
    2 / 3 ≤ pr (fun ω : B.Seed n =>
      ((B.alg n ω).runFrom ((B.alg n ω).pre n M).1 vs).1 = vs.map (mv n M))

/-- Total cost at most `K·n^{3−ε}` on every input and every seed. -/
def ROMvFast (ε : ℝ) (B : ROMvAlg) : Prop :=
  ∃ K : ℝ, ∀ n M (vs : List (ℕ → Bool)) (ω : B.Seed n), 1 ≤ n → vs.length = n →
    (((B.alg n ω).pre n M).2 : ℝ) + (((B.alg n ω).runFrom ((B.alg n ω).pre n M).1 vs).2 : ℝ) ≤
      K * (n : ℝ) ^ (3 - ε)

/-- The OMv conjecture for randomised algorithms of the class `𝒜'`. -/
def ROMvConj (𝒜' : ROMvAlg → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B, 𝒜' B → ¬ (ROMvCorrect B ∧ ROMvFast ε B)

/-! ### One copy with a budget -/

/-- The value returned by more than half of the copies, `0` if there is none. -/
def majority (xs : List (Option ℕ)) : ℕ :=
  ((xs.filterMap id).find? (fun x => decide (xs.length < 2 * xs.count (some x)))).getD 0

/-! ### The randomised OMv algorithm -/

/-- Half the number of copies at dimension `n`: `36·(⌊log₂(48n⁴)⌋ + 1)`. -/
def copiesHalf (n : ℕ) : ℕ := 36 * (Nat.log 2 (48 * n ^ 4) + 1)

end RangeLIS.Lower.Rand
