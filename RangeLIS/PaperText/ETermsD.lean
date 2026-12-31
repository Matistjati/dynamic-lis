import RangeLIS.PaperText.ETermsC

/-!
# `E*.lean`, part 24: `lem:terms` (c) (a section of an earlier version of the text): spans and the statement
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

variable {P : Finset Pt} {a b α β : ℤ} {p V : ℕ}

open Classical in
/-- the *span* of a term: the points of the slab that have a height between the start and the end of one of its pairs -/
noncomputable def span (P : Finset Pt) (a b : ℤ) (t : Set (ℤ × ℤ)) : Finset Pt := P.filter fun c => (a < c.1 ∧ c.1 ≤ b) ∧ ∃ q ∈ t, q.1 < c.2 ∧ c.2 ≤ q.2

/-- "If a rectangle has the starts `[x₁,x₂]` and the ends `[z₁,z₂]`, … let its *span* be the set of the points of the slab with heights in `(x₁,z₂]`." -/
theorem span_rect {x₁ x₂ z₁ z₂ : ℤ} (h1 : x₁ ≤ x₂) (h2 : z₁ ≤ z₂) : span P a b {q | (x₁ ≤ q.1 ∧ q.1 ≤ x₂) ∧ z₁ ≤ q.2 ∧ q.2 ≤ z₂} = pts P a b x₁ z₂ := by
  classical
  refine Finset.filter_congr fun c _ => and_congr_right fun _ => ⟨fun ⟨q, hq, a1, a2⟩ => ⟨hq.1.1.trans_lt a1, a2.trans hq.2.2⟩, fun h => ⟨(x₁, z₂), ⟨⟨le_rfl, h1⟩, h2, le_rfl⟩, h⟩⟩

/-- "The span of a leaf is the set of the points with heights in `(α,β]`." -/
theorem span_leaf (h : α ≤ β) : span P a b {q | α ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ β} = pts P a b α β := by
  classical
  refine Finset.filter_congr fun c _ => and_congr_right fun _ => ⟨fun ⟨q, hq, a1, a2⟩ => ⟨hq.1.trans_lt a1, a2.trans hq.2.2⟩, fun h' => ⟨(α, β), ⟨le_rfl, h, le_rfl⟩, h'⟩⟩

/-- **`lem:terms` (a)**, second sentence: "In a leaf there are at most `P` points at birth." A leaf consists of all pairs `x ≤ z` of an interval of heights, and its span has at most `p` points; `P` is the set
of points at birth. Difference: none. -/
theorem _root_.RangeLIS.PaperText.lem_terms_a_leaf {k : TKind} {t : Set (ℤ × ℤ)} (h : Term P a b p V α β k t) (hk : k = .leaf) :
    (∃ x z, x ≤ z ∧ t = {q | x ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ z}) ∧ (span P a b t).card ≤ p := by
  induction h with
  | leaf α β h1 h2 => exact ⟨⟨α, β, h2, rfl⟩, by rw [span_leaf h2]; exact h1⟩
  | low => cases hk
  | high => cases hk
  | left α β k t _ _ ih => exact ih hk
  | right α β k t _ _ ih => exact ih hk

/-- "No pair of a term can score with a point outside of its span." -/
theorem span_score {t : Set (ℤ × ℤ)} {q : ℤ × ℤ} (hq : q ∈ t) : tr (span P a b t) a b q.1 q.2 = tr P a b q.1 q.2 := by
  classical
  exact ch_congr fun c => ⟨fun h => ⟨(Finset.mem_filter.1 h.1).1, h.2⟩, fun h => ⟨Finset.mem_filter.2 ⟨h.1, ⟨h.2.1.1, h.2.2.1⟩, q, hq, h.2.1.2, h.2.2.2⟩, h.2⟩⟩

/-- **`lem:terms` (c)**: "There are `Õ(1 + m/P)` terms. Every height is a start, an end or the height of a point for `Õ(1)` of them. So the spans have `Õ(m)` points together, and an event concerns `Õ(1)` terms."
`m` is the number of points of the slab with heights in `(x₋,x₊]`, `L ≥ 1` any number with `x₊ - x₋ < 2^L` and `m < 2^L`, and `Õ` means a factor `2^19 L³`. The first bound is multiplied by `p`.
`TermsAt … y` has all terms whose least start is `≤ y` and whose greatest end is `≥ y`. An event at a point `c` concerns the terms with `c` in the span. Difference: none. -/
theorem _root_.RangeLIS.PaperText.lem_terms_c (hV : 1 ≤ V) {xm xp : ℤ} {L : ℕ} (hL : 1 ≤ L) (h1 : xp - xm < 2 ^ L) (h2 : (pts P a b xm xp).card < 2 ^ L) :
    ∃ fin : (Terms P a b p V xm xp).Finite, p * (Terms P a b p V xm xp).ncard ≤ 2 ^ 19 * L ^ 3 * (p + (pts P a b xm xp).card) ∧
      (∀ y, (TermsAt P a b p V xm xp y).ncard ≤ 2 ^ 19 * L ^ 3) ∧
      ∑ t ∈ fin.toFinset, (span P a b t).card ≤ 2 ^ 19 * L ^ 3 * (pts P a b xm xp).card ∧
      ∀ c : Pt, {t | t ∈ Terms P a b p V xm xp ∧ c ∈ span P a b t}.ncard ≤ 2 ^ 19 * L ^ 3 := by
  classical
  obtain ⟨fin, count⟩ := terms_count (p := p) hV L xm xp h1 h2
  have near := fun y => terms_at (p := p) hV y L xm xp h1 h2
  set m := (pts P a b xm xp).card
  have c0 : (256 * (L + 1)) ^ 2 ≤ 262144 * L ^ 2 := by
    calc _ ≤ (256 * (2 * L)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = _ := by ring
  have l2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
  have l3 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ hL
  have c1 : L * ((256 * (L + 1)) ^ 2 + 1) + 1 ≤ 2 ^ 19 * L ^ 3 := by
    have : L * ((256 * (L + 1)) ^ 2 + 1) ≤ L * (262145 * L ^ 2) := Nat.mul_le_mul_left L (by omega)
    have e : L * (262145 * L ^ 2) = 262145 * L ^ 3 := by ring
    omega
  have c2 : L * ((256 * (L + 1)) ^ 2 + 3) ≤ 2 ^ 19 * L ^ 3 := by
    have : L * ((256 * (L + 1)) ^ 2 + 3) ≤ L * (262147 * L ^ 2) := Nat.mul_le_mul_left L (by omega)
    have e : L * (262147 * L ^ 2) = 262147 * L ^ 3 := by ring
    omega
  have one : ∀ c : Pt, {t | t ∈ Terms P a b p V xm xp ∧ c ∈ span P a b t}.ncard ≤ 2 ^ 19 * L ^ 3 := fun c => by
    refine le_trans (Set.ncard_le_ncard ?_ (fin.subset fun t h => h.1)) ((near c.2).trans c1)
    rintro t ⟨h, hc⟩
    obtain ⟨-, -, q, hq, a1, a2⟩ := Finset.mem_filter.1 hc
    exact ⟨h, q, hq, q, hq, a1.le, a2⟩
  refine ⟨fin, ?_, fun y => (near y).trans c1, ?_, one⟩
  · calc _ ≤ _ := count
      _ ≤ 2 ^ 19 * L ^ 3 * p + 2 ^ 19 * L ^ 3 * m := Nat.add_le_add (Nat.le_mul_of_pos_left p (by positivity)) (Nat.mul_le_mul_right m c2)
      _ = _ := by ring
  · -- count the pairs of a term and a point of its span in the other order
    have sub : ∀ t ∈ fin.toFinset, span P a b t = (pts P a b xm xp).filter fun c => c ∈ span P a b t := fun t ht => by
      obtain ⟨k, h⟩ := fin.mem_toFinset.1 ht
      ext c
      refine ⟨fun hc => Finset.mem_filter.2 ⟨?_, hc⟩, fun hc => (Finset.mem_filter.1 hc).2⟩
      obtain ⟨g1, g2, q, hq, a1, a2⟩ := Finset.mem_filter.1 hc
      have := h.inside q hq
      exact Finset.mem_filter.2 ⟨g1, g2, by omega, by omega⟩
    rw [Finset.sum_congr rfl fun t ht => congrArg Finset.card (sub t ht)]
    have swap := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := fin.toFinset) (t := pts P a b xm xp) fun t c => c ∈ span P a b t
    unfold Finset.bipartiteAbove Finset.bipartiteBelow at swap
    rw [swap, mul_comm]
    refine Finset.sum_le_card_nsmul _ _ _ fun c _ => ?_
    refine le_trans (le_of_eq ?_) (one c)
    rw [← Set.ncard_coe_finset]
    exact congrArg Set.ncard (Set.ext fun t => by simp)

end E
end RangeLIS.PaperText
