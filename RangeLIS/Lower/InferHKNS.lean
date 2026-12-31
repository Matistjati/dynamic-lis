module

public import RangeLIS.Lower.InferMain

/-!
# OMv in the light model, and why no link to `OuMvHard` is proved

**This file proves no step of HKNS15's chain.** This file keeps the model of OMv and the reason why a class
hypothesis is needed. Nothing here is `sorry`ed; see "Why not a sorry'd `OMv → OuMvHard`" below. HKNS15's chain is
adaptive ; that is harmless for the deterministic algorithms modelled here, because `OuMvCorrect` and `OuMvFast`
quantify over all pair sequences, but randomised ones need the coupling.

* `OMvAlg`, `OMvCorrect`, `OMvFast`: online Boolean matrix–vector multiplication (HKNS15
  Conjecture 1.1), deterministic: an `n × n` matrix, then `n` vectors online, each answered
  by the `n` bits of `Mv` before the next arrives; `OMvFast ε`: total time (preprocessing plus
  computation) `≤ K·n^{3−ε}` for every `n ≥ 1`.
* `OMvConj 𝒜'`: no algorithm of the class `𝒜'` is correct and `OMvFast ε` for any `ε > 0`.
  (Deterministic only: randomised algorithms with error 1/3 are not modelled.)
* `ChainClosed 𝒜 𝒜' γ κ`: every correct and fast γ-OuMv algorithm of `𝒜` (threshold `n3 ≥ (n1n2)^κ`) yields a
  correct and fast OMv algorithm of `𝒜'`. **This is the content of HKNS15's proof of Theorem 2.7 in the
  threshold reading** (Lemmas 2.10, 2.11, Theorem 2.2, Lemma 2.3), stated as a property of the pair of
  classes.

## Why not a sorry'd `OMv → OuMvHard`

Costs in this model are declared by the algorithms, so hardness statements are about classes of algorithms
whose declared costs are honest.
-/

@[expose] public section

namespace RangeLIS.Lower.Infer

open RangeLIS RangeLIS.Lower

/-- An online algorithm for OMv: preprocessing of `(n, M)`, one step per vector returning the
`n` output bits; both return their cost. -/
structure OMvAlg where
  /-- the states -/
  State : Type
  /-- preprocessing: initial state and cost -/
  pre : ℕ → (ℕ → ℕ → Bool) → State × ℕ
  /-- one vector: (output bits, next state) and cost -/
  step : State → (ℕ → Bool) → (List Bool × State) × ℕ

/-- Feed the vectors one by one: outputs and total computation cost. -/
def OMvAlg.runFrom (B : OMvAlg) : B.State → List (ℕ → Bool) → List (List Bool) × ℕ
  | _, [] => ([], 0)
  | s, v :: vs =>
    let r := B.step s v
    let t := B.runFrom r.1.2 vs
    (r.1.1 :: t.1, r.2 + t.2)

/-- The `n` bits of `Mv`. -/
def mv (n : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) : List Bool :=
  (List.range n).map (fun i => (List.range n).any (fun j => M i j && v j))

/-- Correct on every instance: `n ≥ 1`, any matrix, exactly `n` vectors. -/
def OMvCorrect (B : OMvAlg) : Prop :=
  ∀ n M (vs : List (ℕ → Bool)), 1 ≤ n → vs.length = n →
    (B.runFrom (B.pre n M).1 vs).1 = vs.map (mv n M)

/-- Total time (preprocessing plus computation) at most `K·n^{3−ε}` on every instance. -/
def OMvFast (ε : ℝ) (B : OMvAlg) : Prop :=
  ∃ K : ℝ, ∀ n M (vs : List (ℕ → Bool)), 1 ≤ n → vs.length = n →
    ((B.pre n M).2 : ℝ) + ((B.runFrom (B.pre n M).1 vs).2 : ℝ) ≤ K * (n : ℝ) ^ (3 - ε)

/-- The OMv conjecture for the class `𝒜'` (deterministic algorithms). -/
def OMvConj (𝒜' : OMvAlg → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B, 𝒜' B → ¬ (OMvCorrect B ∧ OMvFast ε B)

end RangeLIS.Lower.Infer
