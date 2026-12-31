module

public import DynLIS.Cube.WaveSearch

/-!
# Linking the wave to strict LIS after an assignment

A part of a larger file of the development: only what the theorems and tests of this project use, `feasible`.
-/

@[expose] public section

set_option autoImplicit false

namespace WaveLIS

open DynLIS

namespace Vertical

def feasible (S : Finset ℤ) (j : ℤ) : Finset ℤ := S.filter (fun i => i ≤ j)

end Vertical

end WaveLIS
