import RangeLIS.Machine.FinalParts
import RangeLIS.Machine.SafeAsk

/-!
# Word-size conditions of a query (13): in the form that the final theorem uses

`querySafe` proves `QuerySafeStmt` of `FinalParts.lean` from `query_safe` (`SafeAsk.lean`), where the exact conditions are. The cost of a query is at most `(n + 1) (Phi 149 n + 2)`
(`Worst.query_good`). The bounds for the values and the positions in the statement are not used, only `r < n`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Top

open RangeLIS.Corridor

theorem Big.query {σ : Setting} {n B E s : ℕ} (h : Big σ n B E s) : 2 * ((n + 1) * (Phi 149 n + 2)) ≤ σ.lim ∧ 6 * n + 8 ≤ σ.lim := by
  have h1 : Phi 149 n ≤ Phi 153 n := phi_mono (by decide) n
  have h2 := one_le_phi 153 n
  have h3 := h.room
  generalize Phi 149 n = P at *
  generalize Phi 153 n = Q at *
  have a1 : n + 2 ≤ (n + 2) ^ 4 := Nat.le_self_pow (by decide) _
  have a2 : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) _
  have a3 : (n + 2) * Q ≤ (n + 2) ^ 4 * Q ^ 2 := Nat.mul_le_mul a1 a2
  have a4 : (n + 2) ^ 4 * Q ^ 2 ≤ (n + 2) ^ 4 * Q ^ 2 * (B + 2) * (s + 2) := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have a7 : (n + 1) * (P + 2) ≤ 3 * ((n + 2) * Q) := by nlinarith
  have a8 : n + 2 ≤ (n + 2) * Q := Nat.le_mul_of_pos_right _ (by omega)
  generalize (n + 2) ^ 4 * Q ^ 2 * (B + 2) * (s + 2) = Y at *
  exact ⟨by omega, by omega⟩

/-- **Part 3 of `FinalParts.lean`.** -/
theorem querySafe : QuerySafeStmt := fun σ n B E s a₀ ops l r h hn _ _ _ _ hr => by
  subst hn
  obtain ⟨h1, h2⟩ := h.query
  have h3 := σ.lim_le
  have I := Worst.run_inv corridor_good a₀ h.pos (per := Wrap.fixed E) rfl (Worst.phiS_val 149 _) ops
  have hq := (Worst.query_good corridor_good I l r).2
  have hq' : (1 + Worst.changed E a₀.length ops) * (Phi 149 a₀.length + 2) ≤ (a₀.length + 1) * (Phi 149 a₀.length + 2) :=
    Nat.mul_le_mul_right _ (by have := Worst.changed_le E a₀.length ops; omega)
  exact _root_.RangeLIS.Machine.query_safe a₀ h.pos (per := Wrap.fixed E) rfl ops l r (by omega) (by omega) (by omega)

end RangeLIS.Machine.Top
