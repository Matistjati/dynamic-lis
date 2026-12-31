module

public import RangeLIS.BSearch
public import RangeLIS.KernelGrid
public import Mathlib.Data.Int.LeastGreatest
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Theorem U, correctness: one node of the capped kernel tree

A part of a larger file of the development: only what the theorems and tests of this project use, `bsearch_eq_of_iff`.
-/

@[expose] public section

namespace RangeLIS

variable {τ N k : ℕ} {Cold Cnew Cc Cu : ℕ → ℕ → ℕ}

/-! ### Binary search with a threshold predicate -/

/-- If `P x ↔ v ≤ x` on `[lo, hi)` and `lo ≤ v ≤ hi`, `bsearch` returns `v`. -/
theorem bsearch_eq_of_iff (P : ℕ → Bool) {lo hi v : ℕ} (hv1 : lo ≤ v) (hv2 : v ≤ hi)
    (hP : ∀ x, lo ≤ x → x < hi → (P x = true ↔ v ≤ x)) : (bsearch P lo hi).1 = v := by
  obtain ⟨h1, h2, h3, h4⟩ := bsearch_spec P (lo := lo) (hi := hi) (by omega)
    (fun x y hx hxy hy hPx => (hP y (by omega) hy).2 (((hP x hx (by omega)).1 hPx).trans hxy))
  apply le_antisymm
  · by_contra hc
    have hf := h4 v hv1 (by omega)
    have ht := (hP v hv1 (by omega)).2 le_rfl
    rw [hf] at ht
    exact Bool.false_ne_true ht
  · rcases Nat.lt_or_ge (bsearch P lo hi).1 hi with hlt | hge
    · exact (hP _ h1 hlt).1 (h3 hlt)
    · omega

end RangeLIS
