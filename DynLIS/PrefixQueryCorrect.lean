module

public import DynLIS.CostC

/-!
# Theorem P, Corollary S and Lemma P.0: statements

A part of a larger file of the development: only what the theorems and tests of this project use, `lis_le_revNeg`,
`lis_revNeg`.
-/

@[expose] public section

namespace DynLIS

open _root_.Ordnode

/-! ### Corollary S -/

theorem lis_le_revNeg (L : List ℤ) : lis L ≤ lis (L.reverse.map Neg.neg) := by
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis L
  rw [← hlen]
  have := le_lis (s := s.reverse.map Neg.neg) (hs.reverse.map _) (by
    rw [List.pairwise_map, List.pairwise_reverse]
    exact hinc.imp fun h => by omega)
  simpa using this

theorem lis_revNeg (L : List ℤ) : lis (L.reverse.map Neg.neg) = lis L := by
  apply le_antisymm
  · have := lis_le_revNeg (L.reverse.map Neg.neg)
    simpa [List.map_reverse, List.map_map] using this
  · exact lis_le_revNeg L

end DynLIS
