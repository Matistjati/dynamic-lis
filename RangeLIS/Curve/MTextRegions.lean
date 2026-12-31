import RangeLIS.Curve.ITruth

/-!
# Paper, §13: `lem:regions` (Regions), word for word

**Paper:** `lem:regions`.

> **Lemma (Regions).**
> (a) At every date every pair of the group belongs to exactly one region, and an event concerns `≲ 1` regions. A region that exists at some date is later always a union of regions.
> (b) Let a group have at most `m` records during its life, and let `ρ_G = m/S²` if `m > S²`, and `ρ_G = 0` otherwise. Then the ratios of its large regions at any date have the sum `≲ ρ_G`. If each large region of ratio `ρ` is divided by lem:cells with `V ≥ M S ρ` and the small triangles as in lem:small, then the terms and pivots at any date, counted with repetitions, are `≲ 1 + m/S`.
> (c) With these `V` the high rectangles of all regions are dense while they are in use.

| paper | here |
|---|---|
| a group with its regions, its events by number, and its records | `History`, `G.Good w`; `Ruled G S Qs rec` (def:group) |
| the regions at a date | `G.V s` |
| the ratio of a region, `m/S²`, with the count of its birth | `ratio` |
| "divided by lem:cells" | `Divided`: what lem:cells promises |
| a layer, "or none if there are more than `M m_*/Λ` of them", or a copy | each `A g R γ` is `Sample.drawn` for some random number |

**Difference to the text.** The divider of a node `[l, h]` is `⌊(l+h)/2⌋ + 1` in `History` (`cross`), and `⌊(l+h+1)/2⌋` in §6. For even `l + h` they differ by one. Nothing depends on it: `Divided` is for any box.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.MText

open Finset
open RangeLIS.PaperText.Below (Pt OneEach tr span bits btw mem_btw)
open RangeLIS.Curve.Sample (drawn missing)

variable {G : History} {w S Qs : ℕ} {rec : ℕ → Finset ℤ}

/-! ### (a) -/

/-- **lem:regions (a).** -/
theorem lem_regions_a (h : G.Good w) :
    (∀ s x z, G.d ≤ x → x ≤ z → z ≤ G.e → ∃! g, g ∈ G.V s ∧ g.dom.Owns x z) ∧
    (∀ s y, (G.V s).countP (fun g => decide (g.dom.Sees y)) ≤ G.levels) ∧
    ∀ u t, u ≤ t → ∀ g₀ ∈ G.V u, ∀ g ∈ G.V t, (∀ x z, g.dom.Owns x z → g₀.dom.Owns x z) ∨ ∀ x z, g.dom.Owns x z → ¬ g₀.dom.Owns x z := by
  refine ⟨fun s x z h1 h2 h3 => ?_, fun s y => ?_, fun u t hut g₀ h0 g hg => ?_⟩
  · obtain ⟨g, hg, ho⟩ := h.owner s h1 h2 h3
    exact ⟨g, ⟨hg, ho⟩, fun g' hg' => h.same hg'.1 hg hg'.2 ho⟩
  · have := (h.parts s).path y
    rw [List.countP_map] at this
    exact this.trans (Nat.le_succ _)
  · obtain ⟨g₁, h1, h2⟩ := h.refines hut hg
    have w : g.dom.Within g₁.dom := by
      rcases h2 with rfl | h2
      · exact Box.Within.refl _
      · exact h2.2.2
    have sub : ∀ x z, g.dom.Owns x z → g₁.dom.Owns x z := fun x z k => ⟨w.has k.1, k.2⟩
    by_cases e : g₁ = g₀
    · exact Or.inl (e ▸ sub)
    · exact Or.inr fun x z k k' => e (h.same h1 h0 (sub x z k) k')

/-! ### (b), the ratios -/

/-- `ρ = m/S²`, with the number `m` of records at the birth. -/
noncomputable def ratio (S : ℕ) (rec : ℕ → Finset ℤ) (g : Gen) : ℝ := (held (rec g.birth) g.dom : ℝ) / (S : ℝ) ^ 2

/-- `ρ_G`. -/
noncomputable def ratioG (S m : ℕ) : ℝ := if S ^ 2 < m then (m : ℝ) / (S : ℝ) ^ 2 else 0

theorem rec_mono (r : Ruled G S Qs rec) {u t : ℕ} (h : u ≤ t) : rec u ⊆ rec t := by
  induction t, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ t _ ih => exact ih.trans (r.grow t)

theorem held_mono {R R' : Finset ℤ} (h : R ⊆ R') (b : Box) : held R b ≤ held R' b := card_le_card (filter_subset_filter _ h)

/-- The large regions at the date `s`. -/
def larges (G : History) (s : ℕ) : List Gen := (G.V s).filter fun g => decide (¬ g.dom.Small)
def smalls (G : History) (s : ℕ) : List Gen := (G.V s).filter fun g => decide g.dom.Small

theorem sum_held (h : G.Good w) (r : Ruled G S Qs rec) {s m : ℕ} (hm : held (rec s) (tri G.d G.e) ≤ m) : ((G.V s).map fun g => held (rec g.birth) g.dom).sum ≤ G.levels * m := by
  have h1 := held_sum_le (h.parts s) (rec s)
  rw [List.map_map] at h1
  refine le_trans (List.sum_le_sum fun g hg => ?_) (h1.trans (Nat.mul_le_mul_left _ hm))
  exact held_mono (rec_mono r (h.birth_le hg)) _

theorem sum_filter_le (p : Gen → Bool) (f : Gen → ℕ) : ∀ L : List Gen, ((L.filter p).map f).sum ≤ (L.map f).sum
  | [] => le_rfl
  | g :: L => by
    have ih := sum_filter_le p f L
    by_cases hg : p g = true
    · rw [List.filter_cons_of_pos hg, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]; omega
    · rw [List.filter_cons_of_neg hg, List.map_cons, List.sum_cons]; omega

/-- A large region needs more than `S²` records of the group. -/
theorem no_large (h : G.Good w) (r : Ruled G S Qs rec) {s m : ℕ} (hm : held (rec s) (tri G.d G.e) ≤ m) (hS : m ≤ S ^ 2) : larges G s = [] := by
  unfold larges
  rw [List.filter_eq_nil_iff]
  intro g hg hl
  have h1 := r.large s g hg (of_decide_eq_true hl)
  have h2 := held_mono (rec_mono r (h.birth_le hg)) g.dom
  have h3 : held (rec s) g.dom ≤ held (rec s) (tri G.d G.e) := by
    refine card_le_card fun y hy => ?_
    rw [mem_filter] at hy ⊢
    refine ⟨hy.1, ?_⟩
    have := (h.proper hg).2
    have h4 := hy.2
    unfold Box.Within tri at this
    unfold Box.Sees tri at *
    dsimp only at *
    omega
  omega

theorem cast_sum (f : Gen → ℕ) (c : ℝ) : ∀ L : List Gen, (L.map fun g => (f g : ℝ) / c).sum = ((L.map f).sum : ℕ) / c
  | [] => by simp
  | g :: L => by rw [List.map_cons, List.sum_cons, cast_sum f c L, List.map_cons, List.sum_cons]; push_cast; ring

/-- **lem:regions (b), first claim**: "the ratios of its large regions at any date have the sum `≲ ρ_G`"; the hidden factor is the number of depths. -/
theorem lem_regions_b_ratios (h : G.Good w) (r : Ruled G S Qs rec) {m : ℕ} (hm : ∀ s, held (rec s) (tri G.d G.e) ≤ m) (s : ℕ) :
    ((larges G s).map (ratio S rec)).sum ≤ G.levels * ratioG S m := by
  unfold ratioG
  split_ifs with c
  · have e := cast_sum (fun g => held (rec g.birth) g.dom) ((S : ℝ) ^ 2) (larges G s)
    show ((larges G s).map fun g => ((held (rec g.birth) g.dom : ℕ) : ℝ) / (S : ℝ) ^ 2).sum ≤ _
    rw [e, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (sum_filter_le _ _ _).trans (sum_held h r (hm s))
  · rw [no_large h r (hm s) (not_lt.1 c)]; simp

end RangeLIS.Curve.MText
