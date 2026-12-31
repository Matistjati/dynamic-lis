module

public import RangeLIS.SqrtIndelDefs
public import RangeLIS.SqrtAlgBal

/-!
# Insertions and deletions, counted: one block of the wave

A part of a larger file of the development: only what the theorems and tests of this project use, `patience_card_le`,
`size_le_of`, `changeE`, `changeS_spec`.
-/

@[expose] public section

namespace RangeLIS.SqrtIndel

open Steps SqrtAlg DynLIS

/-! ### One search -/

theorem patience_card_le (l : List ℤ) : (patience l).card ≤ l.length := by
  rw [← lis_eq_card_patience]; exact lis_le_length l

theorem size_le_of {t : Ordnode ℤ} {l : List ℤ} (hv : Ordnode.Valid t) (h : tset t = patience l) :
    Ordnode.size t ≤ l.length := by
  rw [size_eq_card hv, h]; exact patience_card_le l

/-! ### The probe tree and the tails of the block -/

/-- The steps for the tails after one block. -/
def changeE (N : ℕ) : ℕ := 6 * (3 * Nat.log 2 (N + 1) + 9)

theorem changeS_spec {Th Tl : Finset ℤ} {t : Ordnode ℤ} {α : ℤ} {β : WithTop ℤ} (h : RelPair Th Tl α β) (del : Bool)
    (hv : Ordnode.Valid t) (ht : tset t = if del then Th else Tl) {N : ℕ} (hN : Ordnode.size t ≤ N) :
    Ordnode.Valid (changeS del α β t).val ∧ tset (changeS del α β t).val = (if del then Tl else Th) ∧
      (changeS del α β t).cost ≤ changeE N := by
  obtain ⟨h1, h2⟩ := changeS_sim del α β t
  obtain ⟨g1, g2⟩ := changeTree_spec del α β hv
  have h3 := changeTreeC_cost del α β hv
  have h4 := Nat.log_mono_right (b := 2) (show Ordnode.size t + 1 ≤ N + 1 by omega)
  rw [changeTreeC_fst] at h1
  rw [h1]
  refine ⟨g1, by rw [g2, ht, changeSet_spec del h], ?_⟩
  unfold changeE
  omega

end RangeLIS.SqrtIndel
