import RangeLIS.Short.ContactsHit

/-!
# Short proof, §12.5: **the vote**

**Paper:** `lem:group-boxes`, "If more than `2ηQ` layers return the same number `ξ'`, we accept it."

At a pair, `v°` and `v` are the maxima over the term at the two dates, `g° γ` and `g γ` those of the layer `γ`.  No layer has more than the maximum, and at each date at most `m = ηQ` layers have less.

* `vote_two`: the text.  More than `2m` layers with the same change: this is the change of the maximum.
* **`vote_one`**: more than `m` layers are enough.  A layer whose change is too small is wrong at the *present* date, and one whose change is too large is wrong at the *old* date; so layers that return the same wrong number are all wrong at the same date.
* `VoteExample.lean`: `m` layers are not enough.  So `m` is the right threshold.
-/

set_option autoImplicit false

namespace RangeLIS.Short

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

/-- **Layers that return the same wrong number are wrong at the same date.** -/
theorem wrong_side {v v' ξ : ℤ} {g g' : Γ → ℤ} (le : ∀ γ, g γ ≤ v) (le' : ∀ γ, g' γ ≤ v') {A : Finset Γ} (hA : ∀ γ ∈ A, g' γ - g γ = ξ) (ne : v' - v ≠ ξ) :
    (∀ γ ∈ A, g' γ ≠ v') ∨ ∀ γ ∈ A, g γ ≠ v := by
  rcases lt_or_gt_of_ne ne with c | c
  · right; intro γ h e
    have := hA γ h; have := le' γ; omega
  · left; intro γ h e
    have := hA γ h; have := le γ; omega

/-- **The vote with the threshold `ηQ`.** -/
theorem vote_one {v v' ξ : ℤ} {g g' : Γ → ℤ} {m : ℕ} (le : ∀ γ, g γ ≤ v) (le' : ∀ γ, g' γ ≤ v') (few : (Finset.univ.filter fun γ => g γ ≠ v).card ≤ m) (few' : (Finset.univ.filter fun γ => g' γ ≠ v').card ≤ m)
    {A : Finset Γ} (hA : ∀ γ ∈ A, g' γ - g γ = ξ) (more : m < A.card) : v' - v = ξ := by
  by_contra ne
  rcases wrong_side le le' hA ne with h | h
  · exact absurd ((Finset.card_le_card fun γ hγ => Finset.mem_filter.2 ⟨Finset.mem_univ _, h γ hγ⟩).trans few') (by omega)
  · exact absurd ((Finset.card_le_card fun γ hγ => Finset.mem_filter.2 ⟨Finset.mem_univ _, h γ hγ⟩).trans few) (by omega)

/-- **The vote of the text**: "So all but `2ηQ` layers are right at both dates, and one of them returned `ξ'`." -/
theorem vote_two {v v' ξ : ℤ} {g g' : Γ → ℤ} {m : ℕ} (le : ∀ γ, g γ ≤ v) (le' : ∀ γ, g' γ ≤ v') (few : (Finset.univ.filter fun γ => g γ ≠ v).card ≤ m) (few' : (Finset.univ.filter fun γ => g' γ ≠ v').card ≤ m)
    {A : Finset Γ} (hA : ∀ γ ∈ A, g' γ - g γ = ξ) (more : 2 * m < A.card) : v' - v = ξ := vote_one le le' few few' hA (by omega)

/-- "All but `2ηQ` of them are right at both dates at the first corner. So they have returned the same number": from `a` layers that return something, at least `a - 2m` return the change of the maximum. -/
theorem vote_agree {v v' : ℤ} {g g' ret : Γ → ℤ} {m : ℕ} (few : (Finset.univ.filter fun γ => g γ ≠ v).card ≤ m) (few' : (Finset.univ.filter fun γ => g' γ ≠ v').card ≤ m) {A : Finset Γ} (hA : ∀ γ ∈ A, g' γ - g γ = ret γ) :
    A.card ≤ (A.filter fun γ => ret γ = v' - v).card + 2 * m := by
  have sub : A ⊆ (A.filter fun γ => ret γ = v' - v) ∪ ((Finset.univ.filter fun γ => g γ ≠ v) ∪ Finset.univ.filter fun γ => g' γ ≠ v') := fun γ h => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases a : g γ = v
    · by_cases b : g' γ = v'
      · exact Or.inl ⟨h, by rw [← hA γ h, a, b]⟩
      · exact Or.inr (Or.inr b)
    · exact Or.inr (Or.inl a)
  have c := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have c' := Finset.card_union_le (Finset.univ.filter fun γ => g γ ≠ v) (Finset.univ.filter fun γ => g' γ ≠ v')
  omega

end RangeLIS.Short
