module

public import DynLIS.Cube.DirectFrame
public import DynLIS.Cube.WaveGuide

/-!
# Recover a whole column change from sampled probes

A part of a larger file of the development: only what the theorems and tests of this project use, `Pulse`, `All`.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS

open DynLIS WaveLIS

abbrev Pulse := ℤ × ℤ

variable {S : Finset ℤ} {res : Result} {j : ℤ} {n k : ℕ}

namespace Block

variable {κ : Type} {R T c : ℕ} (B : Block κ)

def All (T c : ℕ) (X : Grid) (ω : Tape κ R) (S : Finset ℤ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≤ j → B.Attains T c X ω i j

end Block

end DirectLIS
