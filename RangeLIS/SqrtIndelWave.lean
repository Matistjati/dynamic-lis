module

public import RangeLIS.SqrtIndelStep

/-!
# Insertions and deletions, counted: building a block, the wave, and the change of one block

A part of a larger file of the development: only what the theorems and tests of this project use, `replay_ok`.
-/

@[expose] public section

namespace RangeLIS.SqrtIndel

open Steps SqrtAlg DynLIS

/-! ### Replaying a block -/

theorem replay_ok {L vs : List ℤ} {T : Ordnode ℤ} (hv : Ordnode.Valid T) (hT : tset T = patience L) (ev : List ℤ)
    {b N : ℕ} (hb : vs.length ≤ b) (hN : (L ++ vs).length ≤ N) :
    Ordnode.Valid (replayS vs T ev).val.1 ∧ tset (replayS vs T ev).val.1 = patience (L ++ vs) ∧
      (replayS vs T ev).cost ≤ 3 * (b + b * (3 * (3 * Nat.log 2 (N + 1) + 9))) + 1 := by
  obtain ⟨h1, -, h3⟩ := replayS_spec vs ⟨T, [], 0, 0⟩ ev
  simp only at h1 h3
  change _ = (treeReplay vs T).t at h1
  change _ ≤ 3 * ((treeReplay vs T).succs + (treeReplay vs T).work) + 1 at h3
  obtain ⟨l1, l2, -, -, -, -, -, l3, l4⟩ := lemma81 vs T hv
  rw [h1]
  refine ⟨l1, by rw [l2, phiFold_eq, hT, patience_append], ?_⟩
  have hs := size_le_of hv hT
  rw [List.length_append] at hN
  have h4 : Nat.log 2 (Ordnode.size T + vs.length + 1) ≤ Nat.log 2 (N + 1) := Nat.log_mono_right (by omega)
  have h5 : (treeReplay vs T).work ≤ b * (3 * (3 * Nat.log 2 (N + 1) + 9)) := l4.trans (by gcongr)
  omega

end RangeLIS.SqrtIndel
