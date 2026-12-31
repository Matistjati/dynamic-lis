module

public import DynLIS.Cube.DirectAdaptive

/-!
# Shared rank choices, fixed-width blocks and explicit polynomial counts

A part of a larger file of the development: only what the theorems and tests of this project use, `Scale`, `tag`, `P`.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS.Shared

open DynLIS WaveLIS

abbrev Scale (M : ℕ) := Fin (Nat.log 2 M + 1)

def tag (M k : ℕ) : Scale M :=
  if h : k < Nat.log 2 M + 1 then ⟨k,h⟩ else ⟨0,by omega⟩

def P (T M : ℕ) (k : Scale M) : ℕ := alphabet (T * 2^k.val)

end DirectLIS.Shared
