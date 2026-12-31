import RangeLIS.Machine.FinalParts
import RangeLIS.Machine.SafeAssign

/-!
# Word-size conditions (8): preprocessing and assignments, in the form that the final theorem uses

`FinalParts.lean` states what the assembly needs as propositions, with one generous hypothesis `Big` about the word length. `buildSafe` and `assignSafe` prove two of them from
`SafeAssign.lean`, where the exact conditions are. The bounds for values and positions in these statements are not used: whether values fit is asked where they are encoded.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Top

open RangeLIS.Corridor

/-- What `Big` gives: one budget for a job, and the number of periods. -/
theorem Big.budget {σ : Setting} {n B E s : ℕ} (h : Big σ n B E s) : (n + 1) * (Phi 149 n + 2) + 2 * E + 5 ≤ σ.lim ∧ s + 3 ≤ σ.lim := by
  have h1 : Phi 149 n ≤ Phi 153 n := phi_mono (by decide) n
  have h2 := one_le_phi 153 n
  have h3 := h.room
  have h4 := h.le
  generalize Phi 149 n = P at *
  generalize Phi 153 n = Q at *
  have a1 : n + 2 ≤ (n + 2) ^ 4 := Nat.le_self_pow (by decide) _
  have a2 : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) _
  have a3 : (n + 2) * Q ≤ (n + 2) ^ 4 * Q ^ 2 := Nat.mul_le_mul a1 a2
  have a4 : (n + 2) * Q * 1 * (s + 2) ≤ (n + 2) ^ 4 * Q ^ 2 * (B + 2) * (s + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul a3 (by omega))
  have a5 : (n + 2) * Q ≤ (n + 2) * Q * 1 * (s + 2) := by rw [Nat.mul_one]; exact Nat.le_mul_of_pos_right _ (by omega)
  have a6 : s + 2 ≤ (n + 2) * Q * 1 * (s + 2) := by rw [Nat.mul_one]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have a7 : (n + 1) * (P + 2) ≤ 3 * ((n + 2) * Q) := by nlinarith
  have a8 : n + 2 ≤ (n + 2) * Q := Nat.le_mul_of_pos_right _ (by omega)
  generalize (n + 2) * Q * 1 * (s + 2) = X at *
  generalize (n + 2) ^ 4 * Q ^ 2 * (B + 2) * (s + 2) = Y at *
  exact ⟨by omega, by omega⟩

/-- **Part 1 of `FinalParts.lean`.** -/
theorem buildSafe : BuildSafeStmt := fun σ n B E s a₀ h hn _ => by
  subst hn
  have h1 := h.budget.1
  have h2 := σ.lim_le
  exact buildT_safe (by omega) nofun

/-- **Part 2 of `FinalParts.lean`.** -/
theorem assignSafe : AssignSafeStmt := fun σ n B E s a₀ ops x v h hn _ _ hs _ _ => by
  have h1 := h.budget
  have h2 := σ.lim_le
  have h3 := Nat.div_le_self ops.length E
  exact assignT_safe (o := some E) hn h.pos rfl ops h1.1 (by omega) x v

end RangeLIS.Machine.Top
