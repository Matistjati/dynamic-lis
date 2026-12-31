module

public import RangeLIS.Fold
public import Mathlib.Data.Finset.Max

/-!
# M1, M2: step keys exist, and the fold over many pieces

A part of a larger file of the development: only what the theorems and tests of this project use, `CutsOK`, `pieces`.
-/

@[expose] public section

namespace RangeLIS

/-! ### Proof of M1 -/

/-- Cut points `l ≤ m₁`, `m₁ + 1 ≤ m₂`, …, every cut `≤ r`. -/
def CutsOK : ℕ → List ℕ → ℕ → Prop
  | _, [], _ => True
  | l, m :: ms, r => l ≤ m ∧ m ≤ r ∧ CutsOK (m + 1) ms r

/-- The pieces `pts a l m₁, pts a (m₁+1) m₂, …, pts a (m_K + 1) r` of a range. -/
def pieces (a : Arr) : ℕ → List ℕ → ℕ → List (List Pt)
  | l, [], r => [pts a l r]
  | l, m :: ms, r => pts a l m :: pieces a (m + 1) ms r

end RangeLIS
