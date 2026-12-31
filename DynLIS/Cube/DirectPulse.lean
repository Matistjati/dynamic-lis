module

public import DynLIS.Cube.DirectDelta

/-!
# Propagating a single elementary change through all blocks

A part of a larger file of the development: only what the theorems and tests of this project use, `Storage`.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS

open DynLIS WaveLIS

variable {κ : Type} {R T c : ℕ} {S : Finset ℤ} {ω : Tape κ R} {X : Grid} {p z : Point}
  {x t j : ℤ} {D : Weights} {I : Pulse} {B : Block κ}

abbrev Storage := ℤ → Weights

end DirectLIS
