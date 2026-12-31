module

public import DynLIS.Cube.DirectProduct
public import DynLIS.Cube.DirectArray

/-!
# From simultaneous pair attainment to the repository's global length

A part of a larger file of the development: only what the theorems and tests of this project use, `blocks`, `Frame`,
`mk`, `keys`, `lo`, `hi`.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS

open DynLIS WaveLIS

variable {κ : Type} {R T c : ℕ} {P : κ → ℕ} {ω : Tape κ R} {X : Grid} {a : Arr}
  {S : Finset ℤ} {D : Weights} {p : Point}

structure Frame (κ : Type) where
  lo : ℤ
  hi : ℤ
  keys : Finset ℤ
  blocks : List (Block κ)

end DirectLIS
