import RangeLIS.PaperText.FWholeHist

/-!
# Slots in steps of one

The library counts slots in steps of two: slot `k` of the text is `2k`, and after a half turn `2k - 1`.  Here: ranks, layers, offers and hits do not change if every slot `k` is replaced by `2k - σ` with `σ = 0` or `σ = 1`.
So the rectangles of the text can count slots in steps of one (`LHist.lean`), and their divisions are those of `lem:tiling`, with `R` and not `2R`.  Heights stay as they are.
-/

namespace RangeLIS.PaperText.Below.All
open Finset

/-- The slot `k` becomes `2k - σ`; the height stays. -/
def slid (σ : ℤ) (c : Pt) : Pt := (2 * c.1 - σ, c.2)

variable {σ : ℤ} {P P₀ : Finset Pt} {a b x z x₁ z₂ : ℤ}

theorem slid_inj (σ : ℤ) : Function.Injective (slid σ) := fun c d h => by
  unfold slid at h; rw [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2

theorem slid_slt {c d : Pt} : slid σ c ≺ slid σ d ↔ c ≺ d := by
  change 2 * c.1 - σ < 2 * d.1 - σ ∧ c.2 < d.2 ↔ c.1 < d.1 ∧ c.2 < d.2; omega

theorem slid_le {c d : Pt} : slid σ c ≤ slid σ d ↔ c ≤ d := by
  change 2 * c.1 - σ ≤ 2 * d.1 - σ ∧ c.2 ≤ d.2 ↔ c.1 ≤ d.1 ∧ c.2 ≤ d.2; omega

theorem slid_from (hσ : σ = 0 ∨ σ = 1) {c : Pt} : (2 * a, x) ≺ slid σ c ↔ (a, x) ≺ c := by
  change 2 * a < 2 * c.1 - σ ∧ x < c.2 ↔ a < c.1 ∧ x < c.2; omega

theorem slid_to (hσ : σ = 0 ∨ σ = 1) {c : Pt} : slid σ c ≤ (2 * b, z) ↔ c ≤ (b, z) := by
  change 2 * c.1 - σ ≤ 2 * b ∧ c.2 ≤ z ↔ c.1 ≤ b ∧ c.2 ≤ z; omega

theorem isCh_slid {C : Finset Pt} : IsCh (C.image (slid σ)) ↔ IsCh C := by
  constructor
  · intro h c hc d hd ne
    have := h _ (mem_image_of_mem _ hc) _ (mem_image_of_mem _ hd) (fun e => ne (slid_inj σ e))
    rwa [slid_slt, slid_slt] at this
  · intro h c hc d hd ne
    obtain ⟨c, hc', rfl⟩ := mem_image.1 hc
    obtain ⟨d, hd', rfl⟩ := mem_image.1 hd
    rw [slid_slt, slid_slt]
    exact h c hc' d hd' fun e => ne (by rw [e])

/-- A set of moved points comes from a set of points. -/
theorem slid_back {A C : Finset Pt} (h : C ⊆ A.image (slid σ)) : ∃ B ⊆ A, B.image (slid σ) = C ∧ B.card = C.card := by
  refine ⟨A.filter fun c => slid σ c ∈ C, filter_subset _ _, ?_, ?_⟩
  · ext d
    rw [mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact (mem_filter.1 hc).2
    · intro hd
      obtain ⟨c, hc, rfl⟩ := mem_image.1 (h hd)
      exact ⟨c, mem_filter.2 ⟨hc, hd⟩, rfl⟩
  · rw [← card_image_of_injective _ (slid_inj σ)]
    congr 1
    ext d
    rw [mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact (mem_filter.1 hc).2
    · intro hd
      obtain ⟨c, hc, rfl⟩ := mem_image.1 (h hd)
      exact ⟨c, mem_filter.2 ⟨hc, hd⟩, rfl⟩

theorem len_slid (A : Finset Pt) : len (A.image (slid σ)) = len A := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hc, e⟩ := exists_len (A.image (slid σ))
    obtain ⟨B, hB, rfl, e'⟩ := slid_back hC
    rw [← e, ← e']; exact le_len hB (isCh_slid.1 hc)
  · obtain ⟨C, hC, hc, e⟩ := exists_len A
    rw [← e, ← card_image_of_injective C (slid_inj σ)]
    exact le_len (image_subset_image hC) (isCh_slid.2 hc)

/-- The points between two vertices, when both ends mean the same. -/
theorem btw_slid {u v u' v' : Pt} (hu : ∀ c, u' ≺ slid σ c ↔ u ≺ c) (hv : ∀ c, slid σ c ≤ v' ↔ c ≤ v) : btw (P.image (slid σ)) u' v' = (btw P u v).image (slid σ) := by
  ext d
  simp only [mem_btw, mem_image]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, h1, h2⟩; exact ⟨c, ⟨hc, (hu c).1 h1, (hv c).1 h2⟩, rfl⟩
  · rintro ⟨c, ⟨hc, h1, h2⟩, rfl⟩; exact ⟨⟨c, hc, rfl⟩, (hu c).2 h1, (hv c).2 h2⟩

theorem ch_slid {u v u' v' : Pt} (hu : ∀ c, u' ≺ slid σ c ↔ u ≺ c) (hv : ∀ c, slid σ c ≤ v' ↔ c ≤ v) : ch (P.image (slid σ)) u' v' = ch P u v := by
  unfold ch; rw [btw_slid hu hv, len_slid]

/-- **Transfers.** -/
theorem tr_slid (hσ : σ = 0 ∨ σ = 1) : tr (P.image (slid σ)) (2 * a) (2 * b) x z = tr P a b x z :=
  ch_slid (fun _ => slid_from hσ) (fun _ => slid_to hσ)

theorem span_slid (hσ : σ = 0 ∨ σ = 1) : span (P.image (slid σ)) (2 * a) (2 * b) x z = (span P a b x z).image (slid σ) :=
  btw_slid (fun _ => slid_from hσ) (fun _ => slid_to hσ)

/-- **Offers.** -/
theorem offer_slid (hσ : σ = 0 ∨ σ = 1) (p : Pt) : offer (P.image (slid σ)) (2 * a) (2 * b) x z (slid σ p) = offer P a b x z p := by
  unfold offer
  rw [ch_slid (fun _ => slid_from hσ) (fun _ => slid_le), ch_slid (fun _ => slid_slt) (fun _ => slid_to hσ)]

/-- **Ranks.** -/
theorem rank_slid (hσ : σ = 0 ∨ σ = 1) {p : Pt} (hp : p ∈ span P a b x z) : rank (P.image (slid σ)) (2 * a) (2 * b) x z (slid σ p) = rank P a b x z p := by
  have hp' : slid σ p ∈ span (P.image (slid σ)) (2 * a) (2 * b) x z := by rw [span_slid hσ]; exact mem_image_of_mem _ hp
  refine le_antisymm ?_ ?_
  · obtain ⟨C, h1, h2, h3, h4, h5⟩ := exists_rank hp'
    rw [span_slid hσ] at h1
    obtain ⟨B, hB, rfl, e⟩ := slid_back h1
    rw [← h5, ← e]
    refine le_rank hB (isCh_slid.1 h2) ?_ fun c hc => slid_le.1 (h4 _ (mem_image_of_mem _ hc))
    obtain ⟨q, hq, e'⟩ := mem_image.1 h3
    rwa [← slid_inj σ e']
  · obtain ⟨C, h1, h2, h3, h4, h5⟩ := exists_rank hp
    rw [← h5, ← card_image_of_injective C (slid_inj σ)]
    refine le_rank ?_ (isCh_slid.2 h2) (mem_image_of_mem _ h3) fun c hc => ?_
    · rw [span_slid hσ]; exact image_subset_image h1
    · obtain ⟨c, hc', rfl⟩ := mem_image.1 hc
      exact slid_le.2 (h4 c hc')

/-- **Layers.** -/
theorem layerAt_slid (hσ : σ = 0 ∨ σ = 1) (ρ : ℕ) : layerAt (P.image (slid σ)) (2 * a) (2 * b) x z ρ = (layerAt P a b x z ρ).image (slid σ) := by
  have e : (span (P.image (slid σ)) (2 * a) (2 * b) x z).filter (fun p => rank (P.image (slid σ)) (2 * a) (2 * b) x z p = ρ) = ((span P a b x z).filter fun p => rank P a b x z p = ρ).image (slid σ) := by
    ext d
    rw [mem_filter, span_slid hσ, mem_image, mem_image]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, h⟩; rw [rank_slid hσ hc] at h; exact ⟨c, mem_filter.2 ⟨hc, h⟩, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨h1, h2⟩ := mem_filter.1 hc
      exact ⟨⟨c, h1, rfl⟩, by rw [rank_slid hσ h1]; exact h2⟩
  unfold layerAt
  dsimp only
  rw [e, tr_slid hσ, span_slid hσ, card_image_of_injective _ (slid_inj σ), card_image_of_injective _ (slid_inj σ)]
  split_ifs
  · rfl
  · exact (image_empty _).symm

theorem layer_slid (hσ : σ = 0 ∨ σ = 1) (χ : ℕ) : layer (P.image (slid σ)) (2 * a) (2 * b) x z χ = (layer P a b x z χ).image (slid σ) := by
  unfold layer; rw [tr_slid hσ, layerAt_slid hσ]

theorem hits_slid (hσ : σ = 0 ∨ σ = 1) {L : Finset Pt} : Hits (P.image (slid σ)) (2 * a) (2 * b) (L.image (slid σ)) x z ↔ Hits P a b L x z := by
  unfold Hits
  constructor
  · rintro ⟨p, hp, h1, h2, h3⟩
    obtain ⟨p, hp', rfl⟩ := mem_image.1 hp
    rw [offer_slid hσ, tr_slid hσ] at h3
    exact ⟨p, hp', h1, h2, h3⟩
  · rintro ⟨p, hp, h1, h2, h3⟩
    exact ⟨slid σ p, mem_image_of_mem _ hp, h1, h2, by rw [offer_slid hσ, tr_slid hσ]; exact h3⟩

theorem misses_slid (hσ : σ = 0 ∨ σ = 1) {Q : ℕ} (χ : Fin Q → ℕ) : misses χ (P₀.image (slid σ)) (P.image (slid σ)) (2 * a) (2 * b) x₁ z₂ x z = misses χ P₀ P a b x₁ z₂ x z := by
  unfold misses
  refine congrArg card (filter_congr fun q _ => not_congr ?_)
  rw [layer_slid hσ, hits_slid hσ]

end RangeLIS.PaperText.Below.All
