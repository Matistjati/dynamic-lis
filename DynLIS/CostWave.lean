module

public import DynLIS.AlgorithmC
public import DynLIS.OrdSearch
public import DynLIS.PBSTCost

/-!
# Costs of the counted searches, wave and tails-tree changes

A part of a larger file of the development: only what the theorems and tests of this project use, `hgt_erase_le`,
`changeTreeC_cost`.
-/

@[expose] public section

namespace DynLIS

open _root_.Ordnode

/-- A valid tree has height at most `3 log₂ (size + 1) + 8`; restated for erasures. -/
theorem hgt_erase_le {t : Ordnode ℤ} (h : Valid t) (x : ℤ) :
    hgt (Ordnode.erase x t) ≤ 3 * Nat.log 2 (size t + 1) + 8 := by
  have hv := erase.valid x h
  have h1 := hgt_le_log hv
  have h2 : size (Ordnode.erase x t) ≤ size t := by
    rw [size_eq_card hv, size_eq_card h, tset_erase h]
    exact Finset.card_erase_le
  exact h1.trans (by have := Nat.log_mono_right (b := 2) (show size (Ordnode.erase x t) + 1 ≤
    size t + 1 by omega); omega)

theorem changeTreeC_cost (del : Bool) (α : ℤ) (β : WithTop ℤ) {t : Ordnode ℤ} (h : Valid t) :
    (changeTreeC del α β t).2 ≤ 2 * (3 * Nat.log 2 (size t + 1) + 9) := by
  have ht := hgt_le_log h
  induction β using WithTop.recTopCoe with
  | top =>
    cases del
    · have := insertC_cost α t
      simp only [changeTreeC, Bool.false_eq_true, ↓reduceIte]
      omega
    · have := eraseC_cost α t
      simp only [changeTreeC, ↓reduceIte]
      omega
  | coe u =>
    cases del
    · have h1 := eraseC_cost u t
      have h2 := insertC_cost α (eraseC u t).1
      rw [eraseC_fst] at h2
      have h3 := hgt_erase_le h u
      simp only [changeTreeC, Bool.false_eq_true, ↓reduceIte]
      rw [eraseC_fst] at *
      omega
    · have h1 := eraseC_cost α t
      have h2 := insertC_cost u (eraseC α t).1
      rw [eraseC_fst] at h2
      have h3 := hgt_erase_le h α
      simp only [changeTreeC, ↓reduceIte]
      rw [eraseC_fst] at *
      omega

end DynLIS
