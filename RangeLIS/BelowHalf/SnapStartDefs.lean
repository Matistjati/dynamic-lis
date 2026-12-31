module

public import RangeLIS.BelowHalf.RouteHighDefs
public import RangeLIS.CubeBlock.SnapDefs

/-!
# Parts 8 and 9: the vectors at the cuts of a route and their first values, the program (definitions only)

Statement and proof: `SnapStart.lean`.

A vector (`Root`) is a lazy store over one row of the static oracle of the birth: the scores from the source number `i` to the vertices `(x, t)`. The oracle is immutable and is named
by every vector of the family. Nothing is computed at the start, and a change does not read the oracle.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open DynLIS.CubeBlock (snapOps)

/-- The oracle, the number of the source, the column, and the changes since the birth. -/
structure Root where
  snap : DynLIS.CubeBlock.K4.Snap
  i : ℕ
  x : ℤ
  v : Store.Vec

namespace Root

/-- The first values. No minimum is ever asked. -/
def cold (r : Root) : Store.Cold := .points fun t => snapOps.read r.snap r.i (r.x, t)

def rd (r : Root) (t : ℤ) : Steps ℤ := r.v.get r.cold t

def fix (r : Root) (e : Wave) : Steps Root := do
  let v ← r.v.add r.cold e.lo e.hi (Piece.sign e.up)
  return ⟨r.snap, r.i, r.x, v⟩

end Root

/-- `n` bounds the coordinates. -/
def snapFrom (n : ℕ) : Start DynLIS.CubeBlock.K4.Snap Root where
  build ps Z := snapOps.build n ps Z
  root hi S i p x := do
    let v ← Store.Vec.start p.2 hi
    return ⟨S, i, x, v⟩

end RangeLIS.BelowHalf.Route
