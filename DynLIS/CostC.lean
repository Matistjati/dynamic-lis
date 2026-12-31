module

public import DynLIS.StepC
public import DynLIS.CostWave

/-!
# The per-phase cost bound

A part of a larger file of the development: only what the theorems and tests of this project use, `hgt_le_of_size`.
-/

@[expose] public section

namespace DynLIS

open _root_.Ordnode

/-! ### Shapes from the invariants -/

theorem hgt_le_of_size {t : Ordnode ℤ} (h : Valid t) {L : ℕ} (hL : size t ≤ L) :
    hgt t ≤ 3 * Nat.log 2 (L + 1) + 8 :=
  (hgt_le_log h).trans (by have := Nat.log_mono_right (b := 2) (show size t + 1 ≤ L + 1 by omega); omega)

end DynLIS
