import RangeLIS.PaperText.ADefsPlane

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Chains between two vertices, and paths in a search tree (helper lemmas for `lem:grid`)

* `ch_mono`, `ch_self`, `exists_last`, `ch_point`: the longest chain between two vertices
* `ch_double`: "We replace every coordinate `j` of a point by `2j` and every coordinate `j` of a vertex by `2j+1`."
* `STree.anc_*`, `STree.exists_common`: the nodes on the path from the root to a position
-/

namespace RangeLIS.PaperText

/-! ### `ch` -/

/-- The points `c` with `u < c ≤ v`. -/
def btw (P : Finset Pt) (u v : Pt) : Set Pt := {c | c ∈ P ∧ u ≪ c ∧ c ≤ v}

theorem chain_nodup {S : Set Pt} {s : List Pt} (h : IsChainOf S s) : s.Nodup :=
  h.inc.imp fun {a b} hab he => by subst he; exact lt_irrefl _ hab.1

/-- `lenOf` is a maximum for a set of points of `P`. -/
theorem lenOf_isGreatest (P : Finset Pt) {S : Set Pt} (hS : ∀ c ∈ S, c ∈ P) :
    IsGreatest {m | ∃ s, IsChainOf S s ∧ s.length = m} (lenOf S) := by
  classical
  have hb : BddAbove {m | ∃ s, IsChainOf S s ∧ s.length = m} := ⟨P.card, by
    rintro m ⟨s, hs, rfl⟩
    rw [← List.toFinset_card_of_nodup (chain_nodup hs)]
    exact Finset.card_le_card fun c hc => hS c (hs.mem c (List.mem_toFinset.1 hc))⟩
  exact ⟨Nat.sSup_mem ⟨0, [], ⟨by simp, List.Pairwise.nil⟩, rfl⟩ hb, fun m hm => le_csSup hb hm⟩

theorem ch_eq (P : Finset Pt) {u v : Pt} (h : u ≤ v) : ch P u v = lenOf (btw P u v) := by
  unfold ch btw; rw [ite_eq_left h]

theorem ch_isGreatest (P : Finset Pt) (u v : Pt) :
    IsGreatest {m | ∃ s, IsChainOf (btw P u v) s ∧ s.length = m} (lenOf (btw P u v)) :=
  lenOf_isGreatest P fun _ h => h.1

theorem ch_mono (P : Finset Pt) {p u v : Pt} (h : p ≤ u) (h' : u ≤ v) : ch P p u ≤ ch P p v := by
  rw [ch_eq P h, ch_eq P (h.trans h')]
  obtain ⟨s, hs, hl⟩ := (ch_isGreatest P p u).1
  rw [← hl]
  exact_mod_cast (ch_isGreatest P p v).2 ⟨s, ⟨fun c hc => by
    obtain ⟨h1, h2, h3⟩ := hs.mem c hc
    exact ⟨h1, h2, h3.trans h'⟩, hs.inc⟩, rfl⟩

theorem ch_self (P : Finset Pt) (p : Pt) : ch P p p = 0 := by
  rw [ch_eq P le_rfl]
  obtain ⟨s, hs, hl⟩ := (ch_isGreatest P p p).1
  rw [← hl]
  rcases s with _ | ⟨c, s⟩
  · rfl
  · obtain ⟨-, h2, h3⟩ := hs.mem c (by simp)
    exact absurd h2.1 (not_lt.2 h3.1)

/-- "take a longest chain from `p_i` to `u`, and let `q ≤ u` be its last point, or `q = p_i` if it is empty". Between `q` and `u`
the longest chain from `p_i` does not grow. -/
theorem exists_last (P : Finset Pt) {p u : Pt} (h : p ≤ u) :
    ∃ q, p ≤ q ∧ q ≤ u ∧ (q = p ∨ q ∈ P) ∧ ∀ q', q ≤ q' → q' ≤ u → ch P p q' = ch P p u := by
  obtain ⟨s, hs, hl⟩ := (ch_isGreatest P p u).1
  have main : ∃ q, p ≤ q ∧ q ≤ u ∧ (q = p ∨ q ∈ P) ∧ ch P p u ≤ ch P p q := by
    rcases List.eq_nil_or_concat s with rfl | ⟨s', q, rfl⟩
    · refine ⟨p, le_rfl, h, Or.inl rfl, ?_⟩
      rw [ch_self, ch_eq P h, ← hl]; simp
    · rw [List.concat_eq_append] at hs hl
      obtain ⟨h1, h2, h3⟩ := hs.mem q (by simp)
      have hpq : p ≤ q := ⟨h2.1.le, h2.2.le⟩
      refine ⟨q, hpq, h3, Or.inr h1, ?_⟩
      rw [ch_eq P h, ch_eq P hpq, ← hl]
      have h4 := (List.pairwise_append.1 hs.inc).2.2
      refine Int.ofNat_le.2 ((ch_isGreatest P p q).2 ⟨_, ⟨fun c hc => ?_, hs.inc⟩, rfl⟩)
      obtain ⟨g1, g2, -⟩ := hs.mem c hc
      refine ⟨g1, g2, ?_⟩
      rcases List.mem_append.1 hc with hc | hc
      · have := h4 c hc q (by simp)
        exact ⟨this.1.le, this.2.le⟩
      · rw [List.mem_singleton.1 hc]
  obtain ⟨q, h1, h2, h3, h4⟩ := main
  exact ⟨q, h1, h2, h3, fun q' h5 h6 =>
    le_antisymm (ch_mono P (h1.trans h5) h6) (h4.trans (ch_mono P h1 h5))⟩

/-- "If `u` is a point, no other point has its position or key, and `p_i ≤ u - (1,1)`." So the last step to `u` counts `1`. (That
no other point has its position or key is not needed.) -/
theorem ch_point (P : Finset Pt) {p c : Pt} (hc : c ∈ P) (h : p ≤ c - (1, 1)) :
    ch P p c = ch P p (c - (1, 1)) + 1 := by
  have h' : p.1 ≤ c.1 - 1 ∧ p.2 ≤ c.2 - 1 := h
  have hpc : p ≤ c := ⟨by omega, by omega⟩
  rw [ch_eq P hpc, ch_eq P h]
  apply le_antisymm
  · obtain ⟨s, hs, hl⟩ := (ch_isGreatest P p c).1
    rw [← hl]
    rcases List.eq_nil_or_concat s with rfl | ⟨s', q, rfl⟩
    · simp; omega
    · rw [List.concat_eq_append] at hs ⊢
      obtain ⟨h1, h2, h3⟩ := hs.mem q (by simp)
      obtain ⟨g1, -, g3⟩ := List.pairwise_append.1 hs.inc
      have := (ch_isGreatest P p (c - (1, 1))).2 ⟨s', ⟨fun a ha => ?_, g1⟩, rfl⟩
      · rw [List.length_append, List.length_singleton]; push_cast; omega
      · obtain ⟨e1, e2, -⟩ := hs.mem a (List.mem_append_left _ ha)
        have e3 := g3 a ha q (by simp)
        have e4 : q.1 ≤ c.1 ∧ q.2 ≤ c.2 := h3
        have e5 : a.1 < q.1 ∧ a.2 < q.2 := e3
        exact ⟨e1, e2, show a.1 ≤ c.1 - 1 ∧ a.2 ≤ c.2 - 1 by omega⟩
  · obtain ⟨s, hs, hl⟩ := (ch_isGreatest P p (c - (1, 1))).1
    rw [← hl]
    have := (ch_isGreatest P p c).2 ⟨s ++ [c], ⟨fun a ha => ?_, ?_⟩, rfl⟩
    · rw [List.length_append, List.length_singleton] at this
      exact_mod_cast this
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨e1, e2, e3⟩ := hs.mem a ha
        have e4 : a.1 ≤ c.1 - 1 ∧ a.2 ≤ c.2 - 1 := e3
        exact ⟨e1, e2, show a.1 ≤ c.1 ∧ a.2 ≤ c.2 by omega⟩
      · rw [List.mem_singleton.1 ha]
        exact ⟨hc, show p.1 < c.1 ∧ p.2 < c.2 by omega, le_rfl⟩
    · refine List.pairwise_append.2 ⟨hs.inc, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton.1 hb]
      have e4 : a.1 ≤ c.1 - 1 ∧ a.2 ≤ c.2 - 1 := (hs.mem a ha).2.2
      exact show a.1 < c.1 ∧ a.2 < c.2 by omega

/-! ### Doubled coordinates -/

/-- A point in doubled coordinates. -/
def dblP (c : Pt) : Pt := (2 * c.1, 2 * c.2)
/-- A vertex in doubled coordinates. -/
def dblV (u : Pt) : Pt := (2 * u.1 + 1, 2 * u.2 + 1)

/-- "This does not change any of the relations `u < c`, `c ≤ v` and `u ≤ v` that define the scores, and now a point and a vertex
have no coordinate in common." -/
theorem dbl_rel (u v c : Pt) : (dblV u ≪ dblP c ↔ u ≪ c) ∧ (dblP c ≤ dblV v ↔ c ≤ v) ∧ (dblV u ≤ dblV v ↔ u ≤ v) ∧
    (dblV u).1 ≠ (dblP c).1 ∧ (dblV u).2 ≠ (dblP c).2 := by
  simp only [plane_le_iff, SLt, dblP, dblV]
  omega

/-- So the scores between comparable vertices stay the same. -/
theorem ch_double (P : Finset Pt) {u v : Pt} (h : u ≤ v) : ch (P.image dblP) (dblV u) (dblV v) = ch P u v := by
  rw [ch_eq _ h, ch_eq _ ((dbl_rel u v u).2.2.1.2 h)]
  have hinc : ∀ a b : Pt, dblP a ≪ dblP b ↔ a ≪ b := fun a b => by simp only [SLt, dblP]; omega
  congr 1
  apply le_antisymm
  · obtain ⟨s, hs, hl⟩ := (ch_isGreatest (P.image dblP) (dblV u) (dblV v)).1
    rw [← hl]
    have hex : ∀ s : List Pt, (∀ c ∈ s, c ∈ P.image dblP) → ∃ t : List Pt, (∀ c ∈ t, c ∈ P) ∧ t.map dblP = s := by
      intro s
      induction s with
      | nil => intro _; exact ⟨[], by simp, rfl⟩
      | cons a s ih =>
        intro ha
        obtain ⟨t, h1, h2⟩ := ih fun c hc => ha c (List.mem_cons_of_mem _ hc)
        obtain ⟨b, hb, he⟩ := Finset.mem_image.1 (ha a (by simp))
        exact ⟨b :: t, fun c hc => (List.mem_cons.1 hc).elim (fun e => e ▸ hb) (h1 c), by rw [List.map_cons, he, h2]⟩
    obtain ⟨t, h1, rfl⟩ := hex s fun c hc => (hs.mem c hc).1
    rw [List.length_map]
    refine (ch_isGreatest P u v).2 ⟨t, ⟨fun c hc => ?_, (List.pairwise_map.1 hs.inc).imp fun h => (hinc _ _).1 h⟩, rfl⟩
    obtain ⟨-, h2, h3⟩ := hs.mem _ (List.mem_map_of_mem hc)
    exact ⟨h1 c hc, (dbl_rel u v c).1.1 h2, (dbl_rel u v c).2.1.1 h3⟩
  · obtain ⟨s, hs, hl⟩ := (ch_isGreatest P u v).1
    rw [← hl]
    refine (ch_isGreatest (P.image dblP) (dblV u) (dblV v)).2 ⟨s.map dblP, ⟨fun c hc => ?_,
      List.pairwise_map.2 (hs.inc.imp fun h => (hinc _ _).2 h)⟩, by rw [List.length_map]⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨h1, h2, h3⟩ := hs.mem a ha
    exact ⟨Finset.mem_image_of_mem _ h1, (dbl_rel u v a).1.2 h2, (dbl_rel u v a).2.1.2 h3⟩

/-! ### The search tree -/

namespace STree

theorem mem_of_mem_anc : ∀ (T : STree) {j a : ℤ}, a ∈ T.anc j → T.Mem a
  | .nil, _, _, h => by simp [anc] at h
  | .node l b r, j, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inr (Or.inl rfl)
    · split_ifs at h
      · exact Or.inl (l.mem_of_mem_anc h)
      · exact Or.inr (Or.inr (r.mem_of_mem_anc h))
      · simp at h

/-- `j` itself is in `anc(j)`, if it is a position of the tree. -/
theorem self_mem_anc : ∀ (T : STree), T.IsSearch → ∀ {j : ℤ}, T.Mem j → j ∈ T.anc j
  | .nil, _, _, h => h.elim
  | .node l a r, ⟨h1, h2, h3, h4⟩, j, h => by
    rcases h with h | rfl | h
    · have := h1 j h
      simp only [anc, ite_eq_left this]
      exact List.mem_cons_of_mem _ (l.self_mem_anc h3 h)
    · exact List.mem_cons_self
    · have := h2 j h
      simp only [anc, ite_eq_right (not_lt.2 this.le), ite_eq_left this]
      exact List.mem_cons_of_mem _ (r.self_mem_anc h4 h)

/-- "`anc(u₁) ⊆ anc(j)`" if `u₁ ∈ anc(j)`: the path from the root to `u₁` is a part of the one to `j`. -/
theorem anc_subset : ∀ (T : STree), T.IsSearch → ∀ {j u a : ℤ}, u ∈ T.anc j → a ∈ T.anc u → a ∈ T.anc j
  | .nil, _, _, _, _, h, _ => by simp [anc] at h
  | .node l b r, ⟨h1, h2, h3, h4⟩, j, u, a, hu, ha => by
    rcases List.mem_cons.1 hu with rfl | hu
    · simp only [anc, lt_irrefl, ite_false, List.mem_singleton] at ha
      rw [ha]; exact List.mem_cons_self
    · split_ifs at hu with c1 c2
      · have hb := h1 u (l.mem_of_mem_anc hu)
        simp only [anc, ite_eq_left hb] at ha
        simp only [anc, ite_eq_left c1]
        rcases List.mem_cons.1 ha with rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (l.anc_subset h3 hu ha)
      · have hb := h2 u (r.mem_of_mem_anc hu)
        simp only [anc, ite_eq_right (not_lt.2 hb.le), ite_eq_left hb] at ha
        simp only [anc, ite_eq_right c1, ite_eq_left c2]
        rcases List.mem_cons.1 ha with rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (r.anc_subset h4 hu ha)
      · simp at hu

/-- "Let `j'` be the last common ancestor of `q₁` and `u₁` in the search tree; so `q₁ ≤ j' ≤ u₁`." -/
theorem exists_common : ∀ (T : STree), T.IsSearch → ∀ {q u : ℤ}, T.Mem q → T.Mem u → q ≤ u →
    ∃ a, a ∈ T.anc q ∧ a ∈ T.anc u ∧ q ≤ a ∧ a ≤ u
  | .nil, _, _, _, h, _, _ => h.elim
  | .node l b r, ⟨h1, h2, h3, h4⟩, q, u, hq, hu, hqu => by
    rcases lt_or_ge u b with c | c
    · have hu' : l.Mem u := hu.resolve_right fun h => by
        rcases h with rfl | h
        · exact lt_irrefl _ c
        · exact lt_asymm c (h2 u h)
      have hq' : l.Mem q := hq.resolve_right fun h => by
        rcases h with rfl | h
        · omega
        · have := h2 q h; omega
      obtain ⟨a, e1, e2, e3⟩ := l.exists_common h3 hq' hu' hqu
      have hqb := h1 q hq'
      exact ⟨a, by simp only [anc, ite_eq_left hqb]; exact List.mem_cons_of_mem _ e1,
        by simp only [anc, ite_eq_left c]; exact List.mem_cons_of_mem _ e2, e3⟩
    · rcases lt_or_ge b q with c' | c'
      · have hq' : r.Mem q := by
          rcases hq with h | rfl | h
          · have := h1 q h; omega
          · omega
          · exact h
        have hu' : r.Mem u := by
          rcases hu with h | rfl | h
          · have := h1 u h; omega
          · omega
          · exact h
        obtain ⟨a, e1, e2, e3⟩ := r.exists_common h4 hq' hu' hqu
        have hub := h2 u hu'
        exact ⟨a, by simp only [anc, ite_eq_right (not_lt.2 c'.le), ite_eq_left c']; exact List.mem_cons_of_mem _ e1,
          by simp only [anc, ite_eq_right (not_lt.2 hub.le), ite_eq_left hub]; exact List.mem_cons_of_mem _ e2, e3⟩
      · exact ⟨b, List.mem_cons_self, List.mem_cons_self, c', c⟩

end STree

end RangeLIS.PaperText
