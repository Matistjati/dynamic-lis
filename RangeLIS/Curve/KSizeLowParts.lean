import RangeLIS.Curve.KSizeLowShot

/-!
# The size of the stored numbers, part 2 together: the predicates, and the three statements for them

**Paper:** `sec:formal`, "The size of the numbers".

| here | says |
|---|---|
| `lowFields P` | `P` with the fields `low`, `opens`, `vers`, `block` defined for low crossings; `high` and `find` stay those of `P` |
| **`part_two`** | `LowSized`, `OpenSized`, `CaptureSized` for `lowFields P`, for every `B` |

**Fields covered**: all of `Low.Cross`, of its groups (place, and `Q` for the state), of its openings `Low.Begin` (with the sweeps and their switch trees, the versions, the kept captures' versions), of `GroupSt.opens` (`Took` and `Versions`).
**Not covered**: numbers inside closures: `_a` of `Low.Plain`; `_a`, `_c`, `_h` of `Low.Layered`; and in an opening the block of each captured group is bounded by what its searches produce (`BlockIn`), not by its closures.
The field `index` of `Low.Opening` (`_index` in `OpIn`) is not bounded: the crossing does not store it; what it keeps is the index `diff` of its `Begin`, which is covered.  A private calculation that reads `index` is not part of the state.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open RangeLIS.Curve.Ind

/-- The predicates for low crossings, put into `P`. -/
def lowFields (P : InnerIn) : InnerIn :=
  { P with
    low := fun Q M x => crossIn Q M x
    opens := fun M o => tookIn M o.1 ∧ VersIn M o.2
    vers := VersIn
    block := fun M B => ∀ H ≥ M, BlockIn H B }

theorem low_kind (P : InnerIn) : LowKind (lowFields P) := ⟨fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem open_kind (P : InnerIn) : OpenKind (lowFields P) := ⟨fun _ _ _ h h' => ⟨h, h'⟩, fun _ _ h => h, fun _ _ h _ hH => took_block h hH⟩

/-- **Part 2**: low crossings, openings, direct data. -/
theorem part_two (B : ℕ) (P : InnerIn) : LowSized B (lowFields P) ∧ OpenSized B (lowFields P) ∧ CaptureSized B (lowFields P) :=
  ⟨low_sized B (low_kind P), open_sized B (open_kind P), capture_sized B (open_kind P)⟩

end RangeLIS.Curve.Size
