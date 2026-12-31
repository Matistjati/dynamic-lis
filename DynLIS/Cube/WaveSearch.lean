module

public import DynLIS.Cube.Wave

/-!
# Two binary searches for a signed wave

A part of a larger file of the development: only what the theorems and tests of this project use, `instReprResult`,
`mk`, `repr`, `lo`, `hi`, `probes`, `Result`.
-/

@[expose] public section

set_option autoImplicit false

namespace WaveLIS

/-- A half-open interval of ranks in the ordered column list. If the
bounds coincide or cross, the interval is empty. -/
structure Result where
  lo : ℕ
  hi : ℕ
  probes : List ℕ
  deriving Repr

end WaveLIS
