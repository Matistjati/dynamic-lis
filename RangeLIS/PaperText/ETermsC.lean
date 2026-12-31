import RangeLIS.PaperText.ETermsB

/-!
# `E*.lean`, part 23: `lem:terms` (c) (a section of an earlier version of the text): the number of terms, terms of one height, spans

`L ≥ 1` is a number with `x₊ - x₋ < 2^L` and `m < 2^L`, so `Õ(·)` is a power of `L`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

variable {P : Finset Pt} {a b α β : ℤ} {p V : ℕ}

theorem tr_le_card (P : Finset Pt) (a b x z : ℤ) : tr P a b x z ≤ (pts P a b x z).card := by
  obtain ⟨C, h1, -, h3, e⟩ := exists_chain P (a, x) (b, z)
  rw [tr, ← e]
  exact Finset.card_le_card fun c hc => Finset.mem_filter.2 ⟨h1 hc, ⟨(h3 c hc).1.1, (h3 c hc).2.1⟩, (h3 c hc).1.2, (h3 c hc).2.2⟩

theorem pts_mono {x x' z z' : ℤ} (hx : x' ≤ x) (hz : z ≤ z') : (pts P a b x z).card ≤ (pts P a b x' z').card :=
  Finset.card_le_card (Finset.monotone_filter_right P fun _ _ h => ⟨h.1, lt_of_le_of_lt hx h.2.1, h.2.2.trans hz⟩)

/-- "the sets of points of the nodes are disjoint" -/
theorem pts_add (h : α < β) : (pts P a b α (mid α β - 1)).card + (pts P a b (mid α β) β).card ≤ (pts P a b α β).card := by
  classical
  have mb := mid_bounds h
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun c h1 h2 => by have := (Finset.mem_filter.1 h1).2.2; have := (Finset.mem_filter.1 h2).2.2; omega)]
  refine Finset.card_le_card (Finset.union_subset (Finset.monotone_filter_right P fun _ _ h => ⟨h.1, h.2.1, by have := h.2.2; omega⟩) (Finset.monotone_filter_right P fun _ _ h => ⟨h.1, by have := h.2.1; omega, h.2.2⟩))

/-- the intervals of values that begin below `2^E` -/
def classes (V E : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range 256).image (fun j => (j * V, V)) ∪ (Finset.range E ×ˢ Finset.range 256).image fun q => ((256 + q.2) * (2 ^ q.1 * V), 2 ^ q.1 * V)

theorem classes_card (V E : ℕ) : (classes V E).card ≤ 256 * (E + 1) := by
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le (s := Finset.range 256) (f := fun j => (j * V, V))
  have h2 := Finset.card_image_le (s := Finset.range E ×ˢ Finset.range 256) (f := fun q => ((256 + q.2) * (2 ^ q.1 * V), 2 ^ q.1 * V))
  rw [Finset.card_range] at h1
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at h2
  omega

theorem mem_classes (hV : 1 ≤ V) {E f k v : ℕ} (h : Cls V f k v) (hv : v < 2 ^ E) : (f, k) ∈ classes V E := by
  classical
  cases h with
  | low j _ a1 a2 a3 => exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 a1, rfl⟩)
  | high e j _ a1 a2 a3 =>
    refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(e, j), Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 a1⟩, rfl⟩)
    have : 2 ^ e ≤ (256 + j) * (2 ^ e * V) := (Nat.le_mul_of_pos_right _ hV).trans (Nat.le_mul_of_pos_left _ (by omega))
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (this.trans_lt (a2.trans_lt hv))

/-- the terms of a subtree -/
def Terms (P : Finset Pt) (a b : ℤ) (p V : ℕ) (α β : ℤ) : Set (Set (ℤ × ℤ)) := {t | ∃ k, Term P a b p V α β k t}

/-- the possible rectangles of a node -/
noncomputable def hereSet (P : Finset Pt) (a b : ℤ) (V E : ℕ) (α β : ℤ) : Finset (Set (ℤ × ℤ)) := by
  classical exact insert (lowRect P a b V α β) ((classes V E ×ˢ classes V E).image (rect P a b V α β))

/-- "a node has `O(log² n)` rectangles" -/
theorem here_card (P : Finset Pt) (a b : ℤ) (V E : ℕ) (α β : ℤ) : (hereSet P a b V E α β).card ≤ (256 * (E + 1)) ^ 2 + 1 := by
  classical
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans ?_) 1)
  rw [Finset.card_product, sq]
  exact Nat.mul_le_mul (classes_card V E) (classes_card V E)

/-- a subtree: one leaf, or the rectangles of the node and the terms of the children -/
theorem terms_split (hV : 1 ≤ V) {E : ℕ} (hE : (pts P a b α β).card < 2 ^ E) :
    ((pts P a b α β).card ≤ p ∧ Terms P a b p V α β ⊆ {{q | α ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ β}}) ∨
    (p < (pts P a b α β).card ∧ Terms P a b p V α β ⊆ ↑(hereSet P a b V E α β) ∪ (Terms P a b p V α (mid α β - 1) ∪ Terms P a b p V (mid α β) β)) := by
  classical
  rcases le_or_gt (pts P a b α β).card p with s | s
  · refine Or.inl ⟨s, ?_⟩
    rintro t ⟨k, h⟩
    cases h with
    | leaf => rfl
    | low _ _ h => omega
    | high _ _ _ _ h => omega
    | left _ _ _ _ h => omega
    | right _ _ _ _ h => omega
  · refine Or.inr ⟨s, ?_⟩
    rintro t ⟨k, h⟩
    cases h with
    | leaf _ _ h => omega
    | low => exact Or.inl (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
    | high _ _ c q _ hq hn =>
      refine Or.inl (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨mem_classes hV hq.2.1 ?_, mem_classes hV hq.2.2 ?_⟩))))
      · exact ((tr_le_card P a b _ _).trans (pts_mono hq.1.1.1 (hq.1.2.1.trans hq.1.2.2))).trans_lt hE
      · exact ((tr_le_card P a b _ _).trans (pts_mono (hq.1.1.1.trans hq.1.1.2.le) hq.1.2.2)).trans_lt hE
    | left _ _ _ _ _ h => exact Or.inr (Or.inl ⟨k, h⟩)
    | right _ _ _ _ _ h => exact Or.inr (Or.inr ⟨k, h⟩)

private theorem child {k : ℕ} (h : α < β) (hk : β - α < 2 ^ k) : ∃ k', k = k' + 1 ∧ (mid α β - 1) - α < 2 ^ k' ∧ β - mid α β < 2 ^ k' := by
  cases k with
  | zero => rw [pow_zero] at hk; omega
  | succ k => refine ⟨k, rfl, ?_⟩; rw [pow_succ] at hk; unfold mid; omega

/-- the number of terms of a subtree of depth `k`, times `p` -/
theorem terms_count (hV : 1 ≤ V) {E : ℕ} : ∀ (k : ℕ) (α β : ℤ), β - α < 2 ^ k → (pts P a b α β).card < 2 ^ E →
    (Terms P a b p V α β).Finite ∧ p * (Terms P a b p V α β).ncard ≤ p + k * ((256 * (E + 1)) ^ 2 + 3) * (pts P a b α β).card := by
  intro k
  induction k with
  | zero =>
    intro α β hk hE
    rcases terms_split (p := p) hV hE with ⟨-, s⟩ | ⟨s, -⟩
    · refine ⟨(Set.finite_singleton _).subset s, ?_⟩
      have := Set.ncard_le_ncard s (Set.finite_singleton _)
      rw [Set.ncard_singleton] at this
      have := Nat.mul_le_mul_left p this
      omega
    · have := divided s; rw [pow_zero] at hk; omega
  | succ k ih =>
    intro α β hk hE
    rcases terms_split (p := p) hV hE with ⟨-, s⟩ | ⟨s, u⟩
    · refine ⟨(Set.finite_singleton _).subset s, ?_⟩
      have := Set.ncard_le_ncard s (Set.finite_singleton _)
      rw [Set.ncard_singleton] at this
      have := Nat.mul_le_mul_left p this
      omega
    · obtain ⟨k', e, k1, k2⟩ := child (divided s) hk
      obtain rfl : k = k' := by omega
      have add := pts_add (P := P) (a := a) (b := b) (divided s)
      obtain ⟨f1, c1⟩ := ih _ _ k1 (by omega)
      obtain ⟨f2, c2⟩ := ih _ _ k2 (by omega)
      have fin := (hereSet P a b V E α β).finite_toSet.union (f1.union f2)
      refine ⟨fin.subset u, ?_⟩
      have h0 := here_card P a b V E α β
      have h1 := (Set.ncard_le_ncard u fin).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _))
      rw [Set.ncard_coe_finset] at h1
      set Q := (256 * (E + 1)) ^ 2
      set m := (pts P a b α β).card
      set m₁ := (pts P a b α (mid α β - 1)).card
      set m₂ := (pts P a b (mid α β) β).card
      have h2 := Nat.mul_le_mul_left p (h1.trans (Nat.add_le_add_right h0 _))
      calc _ ≤ _ := h2
        _ = p * (Q + 1) + (p * (Terms P a b p V α (mid α β - 1)).ncard + p * (Terms P a b p V (mid α β) β).ncard) := by ring
        _ ≤ p * (Q + 1) + ((p + k * (Q + 3) * m₁) + (p + k * (Q + 3) * m₂)) := by omega
        _ = p * (Q + 3) + k * (Q + 3) * (m₁ + m₂) := by ring
        _ ≤ m * (Q + 3) + k * (Q + 3) * m := Nat.add_le_add (Nat.mul_le_mul_right _ s.le) (Nat.mul_le_mul_left _ add)
        _ = (k + 1) * (Q + 3) * m := by ring
        _ ≤ p + (k + 1) * (Q + 3) * m := Nat.le_add_left _ _

/-- the terms that a height `y` can belong to: from the least start to the greatest end -/
def TermsAt (P : Finset Pt) (a b : ℤ) (p V : ℕ) (α β y : ℤ) : Set (Set (ℤ × ℤ)) := {t | t ∈ Terms P a b p V α β ∧ ∃ q ∈ t, ∃ q' ∈ t, q.1 ≤ y ∧ y ≤ q'.2}

/-- "Every height is in one node of each depth": at most `k (Q + 1) + 1` terms -/
theorem terms_at (hV : 1 ≤ V) {E : ℕ} (y : ℤ) : ∀ (k : ℕ) (α β : ℤ), β - α < 2 ^ k → (pts P a b α β).card < 2 ^ E →
    (TermsAt P a b p V α β y).ncard ≤ k * ((256 * (E + 1)) ^ 2 + 1) + 1 := by
  intro k
  have fine : ∀ α β, TermsAt P a b p V α β y ⊆ Terms P a b p V α β := fun _ _ _ h => h.1
  induction k with
  | zero =>
    intro α β hk hE
    rcases terms_split (p := p) hV hE with ⟨-, s⟩ | ⟨s, -⟩
    · have := Set.ncard_le_ncard ((fine α β).trans s) (Set.finite_singleton _)
      rw [Set.ncard_singleton] at this; omega
    · have := divided s; rw [pow_zero] at hk; omega
  | succ k ih =>
    intro α β hk hE
    rcases terms_split (p := p) hV hE with ⟨-, s⟩ | ⟨s, u⟩
    · have := Set.ncard_le_ncard ((fine α β).trans s) (Set.finite_singleton _)
      rw [Set.ncard_singleton] at this; omega
    · obtain ⟨k', e, k1, k2⟩ := child (divided s) hk
      obtain rfl : k = k' := by omega
      have add := pts_add (P := P) (a := a) (b := b) (divided s)
      have h0 := here_card P a b V E α β
      have inL : ∀ t ∈ Terms P a b p V α (mid α β - 1), (∃ q ∈ t, ∃ q' ∈ t, q.1 ≤ y ∧ y ≤ q'.2) → y < mid α β := by
        rintro t ⟨k, h⟩ ⟨q, -, q', h', -, l⟩
        have := h.inside q' h'; omega
      have inR : ∀ t ∈ Terms P a b p V (mid α β) β, (∃ q ∈ t, ∃ q' ∈ t, q.1 ≤ y ∧ y ≤ q'.2) → mid α β ≤ y := by
        rintro t ⟨k, h⟩ ⟨q, h', q', -, l, -⟩
        have := h.inside q h'; omega
      have go : ∀ γ δ, δ - γ < 2 ^ k → (pts P a b γ δ).card < 2 ^ E → TermsAt P a b p V α β y ⊆ ↑(hereSet P a b V E α β) ∪ TermsAt P a b p V γ δ y →
          (TermsAt P a b p V α β y).ncard ≤ (k + 1) * ((256 * (E + 1)) ^ 2 + 1) + 1 := fun γ δ d1 d2 sub => by
        have fin := (hereSet P a b V E α β).finite_toSet.union ((terms_count (p := p) hV k γ δ d1 d2).1.subset (fine γ δ))
        have h1 := (Set.ncard_le_ncard sub fin).trans (Set.ncard_union_le _ _)
        rw [Set.ncard_coe_finset] at h1
        have := ih γ δ d1 d2
        rw [Nat.add_mul k 1, Nat.one_mul]; omega
      rcases lt_or_ge y (mid α β) with c | c
      · refine go _ _ k1 (by omega) fun t ht => ?_
        rcases u ht.1 with h | h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, ht.2⟩
        · exact absurd (inR t h ht.2) (not_le.2 c)
      · refine go _ _ k2 (by omega) fun t ht => ?_
        rcases u ht.1 with h | h | h
        · exact Or.inl h
        · exact absurd (inL t h ht.2) (not_lt.2 c)
        · exact Or.inr ⟨h, ht.2⟩

end E
end RangeLIS.PaperText
