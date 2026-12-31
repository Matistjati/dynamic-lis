module

public import RangeLIS.Basic

/-!
# Transposition

Sort a node's points by key. The key-window LIS of the node equals the LIS of the
original positions over the contiguous index range of the sorted sequence that the window
selects. This is what lets a static range-LIS oracle answer value-window queries.
-/

@[expose] public section

namespace RangeLIS

/-- The node's points sorted by key. -/
def keySort (D : List Pt) : List Pt := D.insertionSort (fun p q => key p ≤ key q)

theorem key_lt_iff (p q : Pt) : key p < key q ↔ p.2 < q.2 ∨ (p.2 = q.2 ∧ q.1 < p.1) := by
  unfold key
  rw [Prod.Lex.toLex_lt_toLex]
  constructor <;> rintro (h | ⟨h₁, h₂⟩)
  · exact Or.inl h
  · exact Or.inr ⟨h₁, by simp only at h₂; omega⟩
  · exact Or.inl h
  · exact Or.inr ⟨h₁, by simp only; omega⟩

theorem key_inj {p q : Pt} (h : key p = key q) : p = q := by
  unfold key at h
  have h' := congrArg ofLex h
  simp only [ofLex_toLex, Prod.mk.injEq] at h'
  exact Prod.ext (by omega) h'.1

/-- `keySort` is sorted by key. -/
theorem keySort_sorted (D : List Pt) : (keySort D).Pairwise (fun p q => key p ≤ key q) := by
  have : Std.Total (fun p q : Pt => key p ≤ key q) := ⟨fun p q => le_total _ _⟩
  have : IsTrans Pt (fun p q => key p ≤ key q) := ⟨fun _ _ _ => le_trans⟩
  exact List.pairwise_insertionSort _ D

/-- Window LIS = LIS of positions of the key-sorted points in the window. -/
theorem winD_eq_transpose (D : List Pt) (hD : D.Pairwise (fun x y => x.1 < y.1))
    (a b : WithBot Key) :
    winD D a b = lis (((keySort D).filter (inWin a b)).map (fun p => (p.1 : ℤ))) := by
  have : Std.Antisymm (fun p q : Pt => key p ≤ key q) :=
    ⟨fun _ _ h₁ h₂ => key_inj (le_antisymm h₁ h₂)⟩
  have : Std.Antisymm (fun p q : Pt => toLex p ≤ toLex q) :=
    ⟨fun _ _ h₁ h₂ => toLex_inj.1 (le_antisymm h₁ h₂)⟩
  set F := D.filter (inWin a b)
  set G := (keySort D).filter (inWin a b)
  have hF : F.Pairwise (fun x y => x.1 < y.1) := hD.filter _
  have hG : G.Pairwise (fun p q => key p ≤ key q) := (keySort_sorted D).filter _
  have hGF : G.Perm F := (List.perm_insertionSort _ D).filter _
  have nodup_of {c : List Pt} (h : c.Pairwise (fun x y => x.1 < y.1)) : c.Nodup :=
    h.imp fun h e => by subst e; exact lt_irrefl _ h
  unfold winD
  apply le_antisymm
  · obtain ⟨s, hs, hinc, hlen⟩ := exists_lis (F.map Prod.snd)
    obtain ⟨c, hc, rfl⟩ := List.sublist_map_iff.1 hs
    have hcF := hF.sublist hc
    have hcv : c.Pairwise (fun p q => p.2 < q.2) := List.pairwise_map.1 hinc
    have hck : c.Pairwise (fun p q => key p ≤ key q) :=
      hcv.imp fun h => le_of_lt ((key_lt_iff _ _).2 (Or.inl h))
    have hcG : c.Sublist G := List.sublist_of_subperm_of_pairwise
      (List.subperm_of_subset (nodup_of hcF) fun x hx => hGF.symm.subset (hc.subset hx)) hck hG
    have := le_lis (hcG.map (fun p => (p.1 : ℤ)))
      (List.pairwise_map.2 (hcF.imp fun h => by exact_mod_cast h))
    rw [← hlen]
    simpa using this
  · obtain ⟨s, hs, hinc, hlen⟩ := exists_lis (G.map (fun p => (p.1 : ℤ)))
    obtain ⟨c, hc, rfl⟩ := List.sublist_map_iff.1 hs
    have hcp : c.Pairwise (fun x y => x.1 < y.1) :=
      (List.pairwise_map.1 hinc).imp fun h => by exact_mod_cast h
    have hcv : c.Pairwise (fun p q => p.2 < q.2) := by
      refine ((hG.sublist hc).and hcp).imp fun {p q} h => ?_
      have hne : key p ≠ key q := fun e => by
        have := key_inj e; subst this; exact lt_irrefl _ h.2
      rcases (key_lt_iff p q).1 (lt_of_le_of_ne h.1 hne) with h' | ⟨-, h'⟩
      · exact h'
      · exact absurd h.2 (not_lt.2 h'.le)
    have lex_of {c : List Pt} (h : c.Pairwise (fun x y => x.1 < y.1)) :
        c.Pairwise (fun p q => toLex p ≤ toLex q) :=
      h.imp fun h => le_of_lt (Prod.Lex.toLex_lt_toLex.2 (Or.inl h))
    have hcF : c.Sublist F := List.sublist_of_subperm_of_pairwise
      (List.subperm_of_subset (nodup_of hcp) fun x hx => hGF.subset (hc.subset hx))
      (lex_of hcp) (lex_of hF)
    have := le_lis (hcF.map Prod.snd) (List.pairwise_map.2 hcv)
    rw [← hlen]
    simpa using this

end RangeLIS
