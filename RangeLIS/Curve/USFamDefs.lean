import RangeLIS.Curve.USSideDefs

/-!
# The incoming family at one term (definitions only)

**Paper:** `lem:joint`, `lem:layer-solvers`.

Source: H (clips `l_i`, "finite steep extension"); B5: "Normalize each term by the first usable site of that name. Updates uniform on the usable part require no action, and only the original interval ends can require a nonuniform repair"; R5, "a new exterior input family".  Theorems: `USFamily.lean`, `USUnits.lean`.

* `steepT`: a reader of the family continued below its clips with the slope `Λ`.
* `termClipT`: the clip of a name inside the sites `r₁ … r₂` of a term.
* `localT`: a change `(i, y, y', δ)` as one interval of the normalized weights of the term, or nothing.
* `unitsByT`: the same changes name by name, each as signed unit intervals (R5 asks for this form).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.BelowHalf.Store (Table)

/-- The family below its clips, continued with the slope `Λ`. -/
def steepT (low : ℤ → Steps ℤ) (Λ : ℤ) (rd : Entry) : Entry := fun i x => do
  let l ← low i
  if x < l then do
    let u ← rd i l
    return u - Λ * (l - x)
  else rd i x

/-- The clip of a term. -/
def termClip (r₁ r₂ l : ℤ) : ℤ := max r₁ (min l r₂)

def termClipT (low : ℤ → Steps ℤ) (r₁ r₂ : ℤ) : ℤ → Steps ℤ := fun i => do
  let l ← low i
  return termClip r₁ r₂ l

/-- One change at a term with the sites `r₁ … r₂`; `l` is the clip of its name.  If it holds at the first site it is uniform up to its end, and the normalized weights lose it after the end. -/
def localize (r₁ r₂ l : ℤ) (u : Shift) : Option Shift :=
  if max r₁ l < u.2.1 then some (u.1, u.2.1, min u.2.2.1 r₂, u.2.2.2)
  else if max r₁ l ≤ u.2.2.1 then some (u.1, u.2.2.1 + 1, r₂, -u.2.2.2)
  else none

/-- The changes of the names `n₀ … n₁` at one term. -/
def localT (low : ℤ → Steps ℤ) (r₁ r₂ n₀ n₁ : ℤ) : List Shift → Steps (List Shift)
  | [] => do tick; return []
  | u :: L => do
    tick
    let r ← localT low r₁ r₂ n₀ n₁ L
    if n₀ ≤ u.1 ∧ u.1 ≤ n₁ then do
      let l ← low u.1
      return match localize r₁ r₂ l u with
        | some v => v :: r
        | none => r
    else return r

/-- The unit intervals of the names: `T` has them for the names of the list. -/
def unitTabT (n₀ n₁ : ℤ) : List Shift → Steps (Table (List (Bool × ℤ × ℤ)) × List ℤ)
  | [] => do
    let T ← Table.start n₀ n₁
    return (T, [])
  | u :: L => do
    let r ← unitTabT n₀ n₁ L
    let w ← r.1.get u.1
    let v ← unitsT.copiesT (decide (0 < u.2.2.2), u.2.1, u.2.2.1) u.2.2.2.natAbs (w.getD [])
    let T ← r.1.put u.1 v
    return (T, match w with | none => u.1 :: r.2 | some _ => r.2)

/-- **Name by name.** -/
def unitsByT (n₀ n₁ : ℤ) (L : List Shift) : Steps (List (ℤ × List (Bool × ℤ × ℤ))) := do
  let r ← unitTabT n₀ n₁ L
  go r.1 r.2
where
  go (T : Table (List (Bool × ℤ × ℤ))) : List ℤ → Steps (List (ℤ × List (Bool × ℤ × ℤ)))
    | [] => do tick; return []
    | i :: N => do
      tick
      let w ← T.get i
      let r ← go T N
      return (i, w.getD []) :: r

end RangeLIS.Curve.Quest
