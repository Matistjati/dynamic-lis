module

public import RangeLIS.BSearch
public import Mathlib.Data.Int.LeastGreatest
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Theorem U, cost: oracle calls of one node update

A part of a larger file of the development: only what the theorems and tests of this project use, `bsearch_probes_le`.
-/

@[expose] public section

namespace RangeLIS

variable {τ N : ℕ} {Cold Cc Cu : ℕ → ℕ → ℕ}

/-! ### Helpers -/

/-- A binary search over a sub-range of `[0, N+1)` makes at most `⌊log₂(N+1)⌋ + 1` probes. -/
theorem bsearch_probes_le (P : ℕ → Bool) {lo hi N : ℕ} (h : hi - lo ≤ N + 1) :
    (bsearch P lo hi).2 ≤ Nat.log 2 (N + 1) + 1 :=
  (bsearch_probes P lo hi).trans (Nat.add_le_add_right (Nat.log_mono_right h) 1)

end RangeLIS
