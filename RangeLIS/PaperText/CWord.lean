import RangeLIS.PaperText.CTransfer

/-! # `T` is the transfer of a word

§"Points and staircases": "The transfer of the block is `T(x,z) = ch((0,x),(M,z))` for `0 ≤ x ≤ z ≤ Y`. This is the transfer of `def:transfer` for the word of
the keys of the block, in the order of the positions." -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

/-- `l` lists the points of the block by increasing position, so `l.map Prod.snd` is the word of the keys. `T(x,z)` is the largest length of an increasing
subsequence of this word with all elements in `(x,z]`. -/
theorem T_transfer {M Y : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsPts M Y P) {l : List (ℕ × ℕ)} (hl : l.Pairwise fun a b => a.1 < b.1)
    (hm : ∀ c, c ∈ l ↔ c ∈ P) {x z : ℕ} (hxz : x ≤ z) :
    IsGreatest {t : ℤ | ∃ s : List ℕ, s.Sublist (l.map Prod.snd) ∧ s.Pairwise (· < ·) ∧ (∀ h ∈ s, x < h ∧ h ≤ z) ∧ (s.length : ℤ) = t} (T M P x z) := by
  classical
  rw [T_eq_len hxz]
  constructor
  · obtain ⟨B, hB, hc, hn⟩ := exists_len (box P (0, x) (M, z))
    have hB' : ∀ c ∈ B, c ∈ P ∧ x < c.2 ∧ c.2 ≤ z := fun c hc => by have := mem_box.1 (hB hc); exact ⟨this.1, this.2.1.2, this.2.2.2⟩
    have hs : (l.filter fun c => decide (c ∈ B)).Pairwise fun a b => a.1 < b.1 := List.Pairwise.sublist List.filter_sublist hl
    refine ⟨(l.filter fun c => decide (c ∈ B)).map Prod.snd, List.Sublist.map _ List.filter_sublist, ?_, fun h hh => ?_, ?_⟩
    · rw [List.pairwise_map]
      refine hs.imp_of_mem fun {a b} ha hb hab => ?_
      have ha := of_decide_eq_true (List.mem_filter.1 ha).2; have hb := of_decide_eq_true (List.mem_filter.1 hb).2
      rcases hc a ha b hb (fun e => by rw [e] at hab; omega) with h | h
      · exact h.2
      · have := h.1; omega
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hh
      exact (hB' c (of_decide_eq_true (List.mem_filter.1 hc).2)).2
    · have hnd : (l.filter fun c => decide (c ∈ B)).Nodup := hs.imp fun h e => by rw [e] at h; omega
      rw [List.length_map, ← List.toFinset_card_of_nodup hnd, ← hn]
      congr 2; ext c; rw [List.mem_toFinset, List.mem_filter, hm]
      exact ⟨fun h => of_decide_eq_true h.2, fun h => ⟨(hB' c h).1, decide_eq_true h⟩⟩
  · rintro t ⟨s, h1, h2, h3, rfl⟩
    obtain ⟨l', h4, rfl⟩ := List.sublist_map_iff.1 h1
    have h5 : l'.Pairwise fun a b => a.1 < b.1 := List.Pairwise.sublist h4 hl
    have h6 := h5.and (List.pairwise_map.1 h2)
    have hnd : l'.Nodup := h5.imp fun h e => by rw [e] at h; omega
    rw [List.length_map, ← List.toFinset_card_of_nodup hnd]
    exact_mod_cast card_le_len (fun a ha b hb hab => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 ha); obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hb)
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inl (List.pairwise_iff_getElem.1 h6 i j hi hj h)
      · subst h; exact absurd rfl hab
      · exact Or.inr (List.pairwise_iff_getElem.1 h6 j i hj hi h)) fun c hc => by
        have hc := List.mem_toFinset.1 hc
        have h7 := (hm c).1 (h4.subset hc); have h8 := h3 _ (List.mem_map_of_mem hc)
        exact mem_box.2 ⟨h7, ⟨by have := (hP.pos c h7).1; dsimp; omega, h8.1⟩, (hP.pos c h7).2, h8.2⟩

end RangeLIS.PaperText.Cube
