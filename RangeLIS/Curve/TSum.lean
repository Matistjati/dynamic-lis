import RangeLIS.Curve.TLives

/-!
# T5, goal (1): the signed sum over the lives between two dates

**Paper:** `lem:dates`.

"For any feasible pair at any event the unique owner at that change contributes its raw change on the pair, zero if the point is outside its span.  Other owners contribute zero.  A change of partition is value preserving.  This proves the sum by telescoping even across an arbitrarily large number of renewals."
-/

set_option autoImplicit false

namespace RangeLIS.Curve.History.Good

open RangeLIS.Curve

variable {G : History} {w : ℕ}

/-- An event changes only pairs `x < y ≤ j`. -/
theorem quiet (h : G.Good w) (s : ℕ) {x j : ℤ} (hn : ¬ (x < G.y (s + 1) ∧ G.y (s + 1) ≤ j)) : G.T (s + 1) x j = G.T s x j := by
  obtain ⟨A, _, h1, e, _, h2⟩ := h.event s
  exact (h2 x j).2 fun ha => hn (h1 x j ha)

theorem mem_lives {u t : ℕ} {g : Gen} : g ∈ G.lives u t ↔ ∃ s ∈ Finset.Ico u t, g ∈ G.V s ∧ g.dom.Sees (G.y (s + 1)) := by
  classical
  unfold History.lives
  simp

open Classical in
/-- What one generation contributes. -/
theorem piece (h : G.Good w) {u t s : ℕ} {g : Gen} (hs : s ∈ Finset.Ico u t) (hg : g ∈ G.V s) (x j : ℤ) :
    (∑ r ∈ Finset.Ico u t, if g ∈ G.V r then G.T (r + 1) x j - G.T r x j else 0) = G.T (G.last g t) x j - G.T (g.first u) x j := by
  rw [← Finset.sum_filter]
  have : (Finset.Ico u t).filter (fun r => g ∈ G.V r) = Finset.Ico (g.first u) (G.last g t) := by
    ext r; rw [Finset.mem_filter]; exact h.active_iff hs hg r
  rw [this]
  exact Finset.sum_Ico_sub (fun r => G.T r x j) (h.first_le_last hs hg).le

/-- **The signed sum over the lives between two dates**, for any `u ≤ t` and any number of renewals and splits in between.  `g.first u … G.last g t` is the piece of `(u, t]` that `g` served. -/
theorem sum_lives (h : G.Good w) {u t : ℕ} (hut : u ≤ t) {x j : ℤ} (hx : G.d ≤ x) (hj : j ≤ G.e) :
    G.T t x j - G.T u x j = ∑ g ∈ G.lives u t, if g.dom.Has x j then G.T (G.last g t) x j - G.T (g.first u) x j else 0 := by
  classical
  have e1 : ∀ g ∈ G.lives u t, (if g.dom.Has x j then G.T (G.last g t) x j - G.T (g.first u) x j else 0)
      = ∑ r ∈ Finset.Ico u t, if g.dom.Has x j ∧ g ∈ G.V r then G.T (r + 1) x j - G.T r x j else 0 := by
    intro g hg
    obtain ⟨s, hs, h1, _⟩ := mem_lives.1 hg
    by_cases hb : g.dom.Has x j
    · simp only [hb, if_true, true_and]; exact (h.piece hs h1 x j).symm
    · simp [hb]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm, ← Finset.sum_Ico_sub (fun r => G.T r x j) hut]
  refine Finset.sum_congr rfl fun r hr => ?_
  by_cases hq : x < G.y (r + 1) ∧ G.y (r + 1) ≤ j
  · obtain ⟨g, hg, ho⟩ := h.owner r hx (by omega) hj
    have hl : g ∈ G.lives u t := mem_lives.2 ⟨r, hr, hg, ho.1.sees hq.1 hq.2⟩
    rw [Finset.sum_eq_single_of_mem g hl]
    · rw [if_pos ⟨ho.1, hg⟩]
    · intro g' _ hne
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hne (h.same h2 hg ⟨h1, ho.2⟩ ho)
  · rw [h.quiet r hq, sub_self]
    exact (Finset.sum_eq_zero fun g _ => by split_ifs <;> rfl).symm

open Classical in
/-- The same for the retired original regions: all lives but those active at both dates. -/
theorem sum_lost (h : G.Good w) {u t : ℕ} (hut : u ≤ t) {x j : ℤ} (hx : G.d ≤ x) (hxj : x ≤ j) (hj : j ≤ G.e) :
    G.lost u t x j = ∑ g ∈ (G.lives u t).filter fun g => ¬ (g ∈ G.V u ∧ g ∈ G.V t),
      if g.dom.Has x j then G.T (G.last g t) x j - G.T (g.first u) x j else 0 := by
  obtain ⟨g₀, hg₀, ho⟩ := h.owner u hx hxj hj
  unfold History.lost
  by_cases ht : g₀ ∈ G.V t
  · rw [if_neg]
    · refine (Finset.sum_eq_zero fun g hg => ?_).symm
      rw [Finset.mem_filter] at hg
      obtain ⟨s, hs, h1, _⟩ := mem_lives.1 hg.1
      rw [if_neg]
      intro hb
      rw [Finset.mem_Ico] at hs
      have := h.same h1 (h.since ht ((h.birth_le hg₀).trans hs.1) hs.2.le) ⟨hb, hxj⟩ ho
      subst this
      exact hg.2 ⟨hg₀, ht⟩
    · rintro ⟨g, hg, h1, h2⟩
      exact h2 (h.same hg hg₀ h1 ho ▸ ht)
  · rw [if_pos ⟨g₀, hg₀, ho, ht⟩, h.sum_lives hut hx hj, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g hg => ?_
    by_cases h1 : g.dom.Has x j
    · by_cases h2 : g ∈ G.V u ∧ g ∈ G.V t
      · have := h.same h2.1 hg₀ ⟨h1, hxj⟩ ho
        subst this
        exact absurd h2.2 ht
      · rw [if_pos h2]
    · rw [if_neg h1, ite_self]

/-- **The four kinds of a touched life**, with the piece that it served: active at both dates; a full life `birth … v`; a first partial life `u … v`, whose change is **minus** the change from the retirement `v` back to `u`; a last partial life `birth … t`. -/
theorem kinds (h : G.Good w) {u t : ℕ} {g : Gen} (hg : g ∈ G.lives u t) :
    (g ∈ G.V u ∧ g ∈ G.V t ∧ g.birth ≤ u ∧ g.first u = u ∧ G.last g t = t) ∨
    (∃ v, G.Ends g v ∧ v ≤ t ∧ u ≤ g.birth ∧ g.first u = g.birth ∧ G.last g t = v) ∨
    (∃ v, G.Ends g v ∧ v ≤ t ∧ u < v ∧ g ∈ G.V u ∧ g.birth < u ∧ g.first u = u ∧ G.last g t = v ∧
      ∀ x j, G.T (G.last g t) x j - G.T (g.first u) x j = -(G.T u x j - G.T v x j)) ∨
    (g ∈ G.V t ∧ u < g.birth ∧ g.first u = g.birth ∧ G.last g t = t) := by
  obtain ⟨s, hs, h1, _⟩ := mem_lives.1 hg
  rw [Finset.mem_Ico] at hs
  by_cases ht : g ∈ G.V t
  · by_cases hb : g.birth ≤ u
    · exact Or.inl ⟨h.since ht hb (hs.1.trans hs.2.le), ht, hb, max_eq_left hb, last_active ht⟩
    · exact Or.inr (Or.inr (Or.inr ⟨ht, by omega, max_eq_right (by omega), last_active ht⟩))
  · obtain ⟨v, he, h2, h3⟩ := h.ends_exists hs.2.le h1 ht
    have hl := h.last_ends he h3
    by_cases hb : u ≤ g.birth
    · exact Or.inr (Or.inl ⟨v, he, h3, hb, max_eq_right hb, hl⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨v, he, h3, by omega, h.since h1 (by omega) hs.1, by omega, max_eq_left (by omega), hl, fun x j => ?_⟩))
      rw [hl, Gen.first, max_eq_left (by omega)]
      ring

/-- A proper box, from the list of `u` or from that of `t`, that is not cut by the region of a touched life, lies in one region of the partition **at `u`** that closes by `t`, or it has no pair in any of these. -/
theorem lost_box (h : G.Good w) {u t : ℕ} (hut : u ≤ t) {b : Box} (hs : ∀ g ∈ G.lives u t, ¬ b.Straddles g.dom) :
    (∃ g ∈ G.V u, g ∉ G.V t ∧ b.Within g.dom) ∨ ∀ x j, b.Has x j → x ≤ j → ¬ G.Lost u t x j := by
  by_cases hc : ∀ x j, b.Has x j → x ≤ j → ¬ G.Lost u t x j
  · exact Or.inr hc
  · push Not at hc
    obtain ⟨x, j, h1, h2, g, hg, h3, h4⟩ := hc
    refine Or.inl ⟨g, hg, h4, ?_⟩
    obtain ⟨v, ⟨r, rfl, h5, h6⟩, h7, h8⟩ := h.ends_exists hut hg h4
    have hl : g ∈ G.lives u t := mem_lives.2 ⟨r, Finset.mem_Ico.2 ⟨by omega, by omega⟩, h5, ((h.turn r).keep h5).resolve_left h6⟩
    by_contra hw
    exact hs g hl ⟨.of_has h1 h3.1, hw⟩

end RangeLIS.Curve.History.Good
