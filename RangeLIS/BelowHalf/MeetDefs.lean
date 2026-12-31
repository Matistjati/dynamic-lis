module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# One live weighted maximum: the words of the statements (definitions only)

No programs and no costs here.

**Shape.** Rows (sites) are the integers `lo ≤ z < hi`. Row `z` has the entries `adm z ≤ x < stop`. If `adm` does not decrease, the rows
feasible at `x` form a prefix that grows with `x`, and row `z` is feasible on a suffix. `Good` also says that no row is empty.
The arguments with a feasible row are `Col`, the integers `adm lo ≤ x < stop`.

**Weighted maximum.** `Top S b M G`: `G x` is the greatest `b z + M z x` over the rows feasible at `x`. `Wins`: row `z` attains it at `x`.

**Rows.** `f_z(x) = G x - M z x`. `Sits S M G z x`: the argument `x` is a minimizer of `f_z`, in the text `x ∈ I_z`.

**Events.** `Edit S M M' A`: `M'` is `M` plus one on the mask `A` (the higher matrix is always `M'`). The mask contains the rectangle between
any two of its members of which one is `≤` the other in both coordinates, and all its members are feasible.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Meet

/-- A matrix. Entries outside of the shape have no meaning. -/
abbrev Mat := ℤ → ℤ → ℤ

/-- Rows `lo ≤ z < hi`; the row `z` has the entries `adm z ≤ x < stop`. -/
structure Shape where
  lo : ℤ
  hi : ℤ
  stop : ℤ
  adm : ℤ → ℤ

namespace Shape

variable (S : Shape)

/-- `z` is a row. -/
def Row (z : ℤ) : Prop := S.lo ≤ z ∧ z < S.hi

/-- `x` is an argument. -/
def Col (x : ℤ) : Prop := S.adm S.lo ≤ x ∧ x < S.stop

/-- The entry `(z, x)` exists. -/
def Feas (z x : ℤ) : Prop := S.Row z ∧ S.adm z ≤ x ∧ x < S.stop

/-- The feasible rows are growing prefixes, and no row is empty. -/
structure Good : Prop where
  mono : ∀ s t, S.Row s → S.Row t → s ≤ t → S.adm s ≤ S.adm t
  full : ∀ z, S.Row z → S.adm z < S.stop

/-- The same entries, in the rows `s ≤ z < t` only. -/
def cut (s t : ℤ) : Shape := { S with lo := s, hi := t }

end Shape

/-- **Increasing differences** where all four entries exist (it is enough that `(t, j)` does). -/
def Rising (S : Shape) (M : Mat) : Prop :=
  ∀ s t j k, S.Row s → s ≤ t → S.Feas t j → j ≤ k → k < S.stop → M s k + M t j ≤ M s j + M t k

/-- `G` is the maximum of `b + M` over the feasible rows. -/
structure Top (S : Shape) (b : ℤ → ℤ) (M : Mat) (G : ℤ → ℤ) : Prop where
  le : ∀ z x, S.Feas z x → b z + M z x ≤ G x
  hit : ∀ x, S.Col x → ∃ z, S.Feas z x ∧ b z + M z x = G x

/-- The row `z` attains the maximum at `x`. -/
def Wins (S : Shape) (b : ℤ → ℤ) (M : Mat) (G : ℤ → ℤ) (z x : ℤ) : Prop := S.Feas z x ∧ b z + M z x = G x

/-- `x ∈ I_z`: the argument `x` minimizes `G - M z ·` over the row. -/
def Sits (S : Shape) (M : Mat) (G : ℤ → ℤ) (z x : ℤ) : Prop :=
  S.Feas z x ∧ ∀ y, S.Feas z y → G x - M z x ≤ G y - M z y

/-- A set of index pairs with the rectangle between any two comparable members. -/
def Boxed (A : ℤ → ℤ → Prop) : Prop :=
  ∀ s t j k z x, A s j → A t k → s ≤ z → z ≤ t → j ≤ x → x ≤ k → A z x

/-- `M'` is `M` plus one on the mask `A`. -/
structure Edit (S : Shape) (M M' : Mat) (A : ℤ → ℤ → Prop) : Prop where
  sub : ∀ z x, A z x → S.Feas z x
  box : Boxed A
  gain : ∀ z x, A z x → M' z x = M z x + 1
  same : ∀ z x, S.Feas z x → ¬ A z x → M' z x = M z x

/-- `p` does not decrease on the rows. -/
def Up (S : Shape) (p : ℤ → ℤ) : Prop := ∀ s t, S.Row s → S.Row t → s ≤ t → p s ≤ p t

/-- `p` does not increase on the rows. -/
def Down (S : Shape) (p : ℤ → ℤ) : Prop := ∀ s t, S.Row s → S.Row t → s ≤ t → p t ≤ p s

/-- `I_z = [p z, q z)` in every row. -/
def SitEnds (S : Shape) (M : Mat) (G p q : ℤ → ℤ) : Prop :=
  ∀ z, S.Row z → ∀ x, Sits S M G z x ↔ p z ≤ x ∧ x < q z

/-- `A_z = [α z, β z)` in every row, empty rows having `α z = β z`; both ends do not increase. -/
structure MaskEnds (S : Shape) (A : ℤ → ℤ → Prop) (α β : ℤ → ℤ) : Prop where
  mem : ∀ z, S.Row z → ∀ x, A z x ↔ α z ≤ x ∧ x < β z
  le : ∀ z, S.Row z → α z ≤ β z
  low : Down S α
  high : Down S β

end RangeLIS.BelowHalf.Meet
