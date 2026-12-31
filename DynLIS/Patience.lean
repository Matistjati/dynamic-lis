module

public import DynLIS.Basic
public import DynLIS.Tails

/-!
# Patience layer: the profile identity, the Interval Lemma, candidate values

A part of a larger file of the development: only what the theorems and tests of this project use,
`lis_append_singleton`, `profile_append_singleton`, `profile_eq_card_patience`, `lis_eq_card_patience`,
`mem_of_mem_patience`.
-/

@[expose] public section

namespace DynLIS

/-- The specification side of the profile recurrence. -/
theorem lis_append_singleton (L : List ℤ) (z : ℤ) :
    lis (L ++ [z]) = max (lis L) (lis (L.filter (· < z)) + 1) := by
  apply le_antisymm
  · obtain ⟨s, hs, hinc, hlen⟩ := exists_lis (L ++ [z])
    obtain ⟨s1, s2, rfl, hs1, hs2⟩ := List.sublist_append_iff.1 hs
    rw [← hlen, List.length_append]
    rcases List.sublist_singleton.1 hs2 with rfl | rfl
    · simp only [List.length_nil, add_zero, List.append_nil] at hinc ⊢
      exact le_max_of_le_left (le_lis hs1 hinc)
    · rw [List.pairwise_append] at hinc
      apply le_max_of_le_right
      simp only [List.length_singleton, add_le_add_iff_right]
      exact le_lis (sublist_filter_of hs1 (fun x hx => by simpa using hinc.2.2 x hx z (by simp)))
        hinc.1
  · apply max_le (lis_mono (List.sublist_append_left _ _))
    obtain ⟨s, hs, hinc, hlen⟩ := exists_lis (L.filter (· < z))
    rw [← hlen, ← List.length_singleton (a := z), ← List.length_append]
    apply le_lis (List.Sublist.append (hs.trans List.filter_sublist) (List.Sublist.refl _))
    rw [List.pairwise_append]
    refine ⟨hinc, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    simpa using List.of_mem_filter (hs.subset ha)

theorem profile_append_singleton (l : List ℤ) (z v : ℤ) :
    profile (l ++ [z]) v =
      if v < z then profile l v else max (profile l v) (profile l (z - 1) + 1) := by
  unfold profile
  rw [List.filter_append]
  split_ifs with hv
  · rw [List.filter_singleton]
    simp [show ¬ z ≤ v by omega]
  · rw [List.filter_singleton]
    simp only [show z ≤ v by omega, decide_true, Bool.cond_true]
    rw [lis_append_singleton, List.filter_filter]
    congr 3
    apply List.filter_congr
    intro x _
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

/-! ### Profile identity -/

/-- `g(v) = #{t ∈ T : t ≤ v}` where `T` is the patience tails set. -/
theorem profile_eq_card_patience (l : List ℤ) (v : ℤ) :
    profile l v = ((patience l).filter (· ≤ v)).card := by
  induction l using List.reverseRecOn generalizing v with
  | nil => rfl
  | append_singleton l z ih =>
    rw [profile_append_singleton, patience_append_singleton, card_filter_phi, ih v, ih (z - 1)]

/-- `LIS = |T|`. -/
theorem lis_eq_card_patience (l : List ℤ) : lis l = (patience l).card := by
  obtain ⟨H, hH⟩ : ∃ H : ℤ, ∀ x ∈ l.toFinset ∪ patience l, x ≤ H := by
    obtain ⟨H, hH⟩ := (l.toFinset ∪ patience l).bddAbove
    exact ⟨H, fun x hx => hH hx⟩
  have h1 : profile l H = lis l := by
    unfold profile
    rw [List.filter_eq_self.2 (fun x hx => by
      simpa using hH x (Finset.mem_union_left _ (List.mem_toFinset.2 hx)))]
  have h2 : (patience l).filter (· ≤ H) = patience l :=
    Finset.filter_true_of_mem (fun x hx => hH x (Finset.mem_union_right _ hx))
  rw [← h1, profile_eq_card_patience, h2]

/-! ### Prefixes of an array, one position at a time -/

theorem mem_of_mem_patience {l : List ℤ} {t : ℤ} (h : t ∈ patience l) : t ∈ l := by
  induction l using List.reverseRecOn with
  | nil => simp [patience] at h
  | append_singleton l z ih =>
    rw [patience_append_singleton, phi, Finset.mem_insert, Finset.mem_filter] at h
    rcases h with rfl | ⟨h, -⟩
    · simp
    · exact List.mem_append_left _ (ih h)

end DynLIS
