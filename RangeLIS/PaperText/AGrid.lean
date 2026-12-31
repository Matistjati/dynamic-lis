import RangeLIS.PaperText.APlane

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Appendix C of paper 1: `lem:grid`

`P` is the set of points, `piv` the pivots `p_1, …, p_r` and `T` the "balanced binary search tree over all possible positions". The
coordinates are doubled as in the text: those of a point are even, and those of a pivot are odd (`dbl_rel`, `ch_double` in
`APlane.lean`).
-/

namespace RangeLIS.PaperText

section
variable (P piv : Finset Pt) (T : STree)

/-- "The *terminals* are the pivots, the points `c`, and the vertices `c - (1,1)`." -/
def IsTerminal (u : Pt) : Prop := u ∈ piv ∨ u ∈ P ∨ ∃ c ∈ P, u = c - (1, 1)

/-- "Let `V` be the set of all `(j',k)` such that there is a terminal `(j,k)` with `j' ∈ anc(j)`." -/
def V : Set Pt := {u | ∃ j, IsTerminal P piv (j, u.2) ∧ u.1 ∈ T.anc j}

/-- "Let `σ_i(u) = ch(p_i,u)` if `u ≥ p_i`, and `-∞` otherwise." Here for the pivot `p = p_i`; `-∞` is `⊥`. -/
noncomputable def sig (p u : Pt) : WithBot ℤ := open Classical in if p ≤ u then ((ch P p u : ℤ) : WithBot ℤ) else ⊥

/-- `σ_i` of a vertex that may not exist: `-∞` if it does not exist. -/
noncomputable def sigO (p : Pt) : Option Pt → WithBot ℤ
  | some u => sig P p u
  | none => ⊥

/-- "let `W(u)` be the next element of `V` to the west of `u` with the same key, if it exists": `IsWest u (some w)` says that `w`
is this element, and `IsWest u none` that there is none. -/
def IsWest (u : Pt) : Option Pt → Prop
  | some w => w ∈ V P piv T ∧ w.2 = u.2 ∧ w.1 < u.1 ∧ ∀ v ∈ V P piv T, v.2 = u.2 → v.1 < u.1 → v.1 ≤ w.1
  | none => ∀ v ∈ V P piv T, v.2 = u.2 → ¬ v.1 < u.1

/-- "and `Σ(u)` the next one to the south with the same position, if it exists". -/
def IsSouth (u : Pt) : Option Pt → Prop
  | some w => w ∈ V P piv T ∧ w.1 = u.1 ∧ w.2 < u.2 ∧ ∀ v ∈ V P piv T, v.1 = u.1 → v.2 < u.2 → v.2 ≤ w.2
  | none => ∀ v ∈ V P piv T, v.1 = u.1 → ¬ v.2 < u.2

end

variable {P piv : Finset Pt} {T : STree}

theorem sig_mono {p u v : Pt} (h : u ≤ v) : sig P p u ≤ sig P p v := by
  unfold sig
  by_cases h1 : p ≤ u
  · rw [ite_eq_left h1, ite_eq_left (h1.trans h)]
    exact WithBot.coe_le_coe.2 (ch_mono P h1 h)
  · rw [ite_eq_right h1]; exact bot_le

theorem sig_eq {p u : Pt} (h : p ≤ u) : sig P p u = ((ch P p u : ℤ) : WithBot ℤ) := by
  unfold sig; rw [ite_eq_left h]

/-- A terminal is in `V`. -/
theorem terminal_mem_V (hT : T.IsSearch) (hpos : ∀ u, IsTerminal P piv u → T.Mem u.1) {u : Pt}
    (hu : IsTerminal P piv u) : u ∈ V P piv T := ⟨u.1, hu, T.self_mem_anc hT (hpos u hu)⟩

/-- An integer set with an element and an upper bound has a greatest element. -/
theorem exists_isGreatest_int {S : Set ℤ} {b a : ℤ} (ha : a ∈ S) (hb : ∀ x ∈ S, x ≤ b) : ∃ m, IsGreatest S m := by
  obtain ⟨m, h1, h2⟩ := Int.exists_greatest_of_bdd (P := (· ∈ S)) ⟨b, hb⟩ ⟨a, ha⟩
  exact ⟨m, h1, h2⟩

/-- `W(u)` is well defined: there is such an element or not. -/
theorem exists_west (P piv : Finset Pt) (T : STree) (u : Pt) : ∃ w, IsWest P piv T u w := by
  by_cases h : ∃ v ∈ V P piv T, v.2 = u.2 ∧ v.1 < u.1
  · obtain ⟨v, h1, h2, h3⟩ := h
    obtain ⟨m, hm, hm'⟩ := exists_isGreatest_int (S := {a | (a, u.2) ∈ V P piv T ∧ a < u.1}) (a := v.1) (b := u.1)
      ⟨by rw [← h2]; exact h1, h3⟩ fun x hx => hx.2.le
    exact ⟨some (m, u.2), hm.1, rfl, hm.2, fun v h1 h2 h3 => hm' ⟨by rw [← h2]; exact h1, h3⟩⟩
  · exact ⟨none, fun v h1 h2 h3 => h ⟨v, h1, h2, h3⟩⟩

/-- `Σ(u)` is well defined. -/
theorem exists_south (P piv : Finset Pt) (T : STree) (u : Pt) : ∃ w, IsSouth P piv T u w := by
  by_cases h : ∃ v ∈ V P piv T, v.1 = u.1 ∧ v.2 < u.2
  · obtain ⟨v, h1, h2, h3⟩ := h
    obtain ⟨m, hm, hm'⟩ := exists_isGreatest_int (S := {a | (u.1, a) ∈ V P piv T ∧ a < u.2}) (a := v.2) (b := u.2)
      ⟨by rw [← h2]; exact h1, h3⟩ fun x hx => hx.2.le
    exact ⟨some (u.1, m), hm.1, rfl, hm.2, fun v h1 h2 h3 => hm' ⟨by rw [← h2]; exact h1, h3⟩⟩
  · exact ⟨none, fun v h1 h2 h3 => h ⟨v, h1, h2, h3⟩⟩

/-- The middle of the proof: for `u ≥ p_i` in the tree there are a terminal `q ≤ u` and a common ancestor `j'` of the positions of
`q` and `u` with "`q' = (j',q₂) ∈ V` and `q ≤ q' ≤ u`", and every vertex between `q` and `u` has the value of `u`. -/
theorem grid_step (hT : T.IsSearch) (hpos : ∀ u, IsTerminal P piv u → T.Mem u.1) {p : Pt} (hp : p ∈ piv) {u : Pt}
    (h : p ≤ u) (hu : T.Mem u.1) :
    ∃ q j', IsTerminal P piv q ∧ q ≤ u ∧ (q = p ∨ q ∈ P) ∧ j' ∈ T.anc u.1 ∧ q.1 ≤ j' ∧ j' ≤ u.1 ∧
      (j', q.2) ∈ V P piv T ∧ ∀ v, q ≤ v → v ≤ u → sig P p v = sig P p u := by
  obtain ⟨q, h1, h2, h3, h4⟩ := exists_last P h
  have ht : IsTerminal P piv q := h3.elim (fun e => Or.inl (e ▸ hp)) fun e => Or.inr (Or.inl e)
  obtain ⟨j', e1, e2, e3, e4⟩ := T.exists_common hT (hpos q ht) hu h2.1
  exact ⟨q, j', ht, h2, h3, e2, e3, e4, ⟨q.1, ht, e1⟩, fun v h5 h6 => by
    rw [sig_eq (h1.trans h5), sig_eq h, h4 v h5 h6]⟩

/-- **`lem:grid`** (Appendix "Static scores from an antichain"). "Let `u ∈ V` and `u ≥ p_i`. If `u = p_i`, then `σ_i(u) = 0`. If `u`
is a point, then `σ_i(u) = σ_i(u-(1,1)) + 1`. Otherwise `σ_i(u) = max(σ_i(W(u)), σ_i(Σ(u)))`. For any vertex `u ≥ p_i`, `σ_i(u)` is
the largest `σ_i(j',k)` over the positions `j' ≤ u₁` in `anc(u₁)`, where `k` is the largest key `≤ u₂` with `(j',k) ∈ V`."

Difference: none in content. Written out are the conventions of the section: `P` has at most one point per position and per key;
points have even and pivots odd coordinates; the pivots are an antichain; the tree contains the positions of all terminals and that
of `u` ("all possible positions"); `σ` of a vertex that does not exist is `-∞`; positions `j'` without such a `k` are skipped.
The proof does not need that the pivots are an antichain, nor that `P` has one point per position and key. New proof, as in the
text. -/
theorem lem_grid (hP : PointSet P) (hT : T.IsSearch) (heven : ∀ c ∈ P, Even c.1 ∧ Even c.2)
    (hodd : ∀ p ∈ piv, Odd p.1 ∧ Odd p.2) (hanti : ∀ p ∈ piv, ∀ p' ∈ piv, p ≤ p' → p = p')
    (hpos : ∀ u, IsTerminal P piv u → T.Mem u.1) (p : Pt) (hp : p ∈ piv) :
    (∀ u ∈ V P piv T, p ≤ u →
      (u = p → sig P p u = 0) ∧
      (u ∈ P → sig P p u = sig P p (u - (1, 1)) + 1) ∧
      (u ≠ p → u ∉ P → ∀ w s, IsWest P piv T u w → IsSouth P piv T u s →
        sig P p u = max (sigO P p w) (sigO P p s))) ∧
    ∀ u : Pt, p ≤ u → T.Mem u.1 →
      IsGreatest {v | ∃ j' ∈ T.anc u.1, j' ≤ u.1 ∧
        ∃ k, IsGreatest {k | (j', k) ∈ V P piv T ∧ k ≤ u.2} k ∧ sig P p (j', k) = v} (sig P p u) := by
  refine ⟨fun u huV hpu => ⟨?_, fun hu => ?_, fun hne hnP w s hw hs => ?_⟩, fun u hpu hu => ⟨?_, ?_⟩⟩
  · rintro rfl
    rw [sig_eq le_rfl, ch_self]; rfl
  · have h1 := heven u hu
    have h2 := hodd p hp
    have h3 : p.1 ≤ u.1 ∧ p.2 ≤ u.2 := hpu
    have h4 : p ≤ u - (1, 1) := by
      obtain ⟨⟨a, ha⟩, b, hb⟩ := h1
      obtain ⟨⟨a', ha'⟩, b', hb'⟩ := h2
      exact show p.1 ≤ u.1 - 1 ∧ p.2 ≤ u.2 - 1 by omega
    rw [sig_eq hpu, sig_eq h4, ch_point P hu h4]; rfl
  · obtain ⟨j, hj, hj'⟩ := huV
    apply le_antisymm
    · obtain ⟨q, j', e1, e2, e3, e4, e5, e6, e7, e8⟩ := grid_step hT hpos hp hpu (T.mem_of_mem_anc hj')
      have hqu : q ≠ u := by rintro rfl; exact e3.elim hne hnP
      have e2' : q.1 ≤ u.1 ∧ q.2 ≤ u.2 := e2
      -- every vertex of `V` to the west of `u` that is `≥ q` is `≤ W(u)`
      have west : ∀ a, q.1 ≤ a → a < u.1 → (a, u.2) ∈ V P piv T → sig P p u ≤ sigO P p w := by
        intro a h1 h2 h3
        rcases w with _ | w
        · exact absurd h2 (hw _ h3 rfl)
        · have h4 : a ≤ w.1 := hw.2.2.2 _ h3 rfl h2
          have h5 := hw.2.1
          have h6 : w ≤ u := show w.1 ≤ u.1 ∧ w.2 ≤ u.2 by have := hw.2.2.1; omega
          exact (e8 w (show q.1 ≤ w.1 ∧ q.2 ≤ w.2 by omega) h6).ge
      rcases e6.lt_or_eq with c | c
      · exact le_max_of_le_left (west j' e5 c ⟨j, hj, T.anc_subset hT hj' e4⟩)
      · rcases e2'.2.lt_or_eq with c' | c'
        · refine le_max_of_le_right ?_
          subst c
          rcases s with _ | s
          · exact absurd c' (hs (u.1, q.2) e7 rfl)
          · have h4 : q.2 ≤ s.2 := hs.2.2.2 (u.1, q.2) e7 rfl c'
            have h5 := hs.2.1
            have h6 : s ≤ u := show s.1 ≤ u.1 ∧ s.2 ≤ u.2 by have := hs.2.2.1; omega
            exact (e8 s (show q.1 ≤ s.1 ∧ q.2 ≤ s.2 by omega) h6).ge
        · have h1 : q.1 < u.1 := lt_of_le_of_ne e2'.1 fun h => hqu (Prod.ext h c')
          refine le_max_of_le_left (west q.1 le_rfl h1 ?_)
          rw [← c']
          exact terminal_mem_V hT hpos e1
    · refine max_le ?_ ?_
      · rcases w with _ | w
        · exact bot_le
        · exact sig_mono (show w.1 ≤ u.1 ∧ w.2 ≤ u.2 by have := hw.2.1; have := hw.2.2.1; omega)
      · rcases s with _ | s
        · exact bot_le
        · exact sig_mono (show s.1 ≤ u.1 ∧ s.2 ≤ u.2 by have := hs.2.1; have := hs.2.2.1; omega)
  · obtain ⟨q, j', e1, e2, e3, e4, e5, e6, e7, e8⟩ := grid_step hT hpos hp hpu hu
    have e2' : q.1 ≤ u.1 ∧ q.2 ≤ u.2 := e2
    obtain ⟨k, hk, hk'⟩ := exists_isGreatest_int (S := {k | (j', k) ∈ V P piv T ∧ k ≤ u.2}) (a := q.2) (b := u.2)
      ⟨e7, e2'.2⟩ fun x hx => hx.2
    exact ⟨j', e4, e6, k, ⟨hk, hk'⟩, e8 _ (show q.1 ≤ j' ∧ q.2 ≤ k from ⟨e5, hk' ⟨e7, e2'.2⟩⟩)
      (show j' ≤ u.1 ∧ k ≤ u.2 from ⟨e6, hk.2⟩)⟩
  · rintro v ⟨j', -, h2, k, hk, rfl⟩
    exact sig_mono (show j' ≤ u.1 ∧ k ≤ u.2 from ⟨h2, hk.1.2⟩)

/-- The number of nodes on the longest path from the root. -/
def STree.height : STree → ℕ
  | .nil => 0
  | .node l _ r => max l.height r.height + 1

theorem STree.anc_length : ∀ (T : STree) (j : ℤ), (T.anc j).length ≤ T.height
  | .nil, _ => le_rfl
  | .node l a r, j => by
    have h1 := l.anc_length j
    have h2 := r.anc_length j
    simp only [anc, height, List.length_cons]
    split_ifs <;> simp <;> omega

/-- "So `V` has `Õ(m+r)` elements": at most `2m + r` terminals, and each gives at most one element for every node on a path of the
tree, whose height is about the logarithm of the number of positions. -/
theorem V_card (P piv : Finset Pt) (T : STree) : (V P piv T).ncard ≤ (2 * P.card + piv.card) * T.height := by
  classical
  let S : Finset Pt := piv ∪ (P ∪ P.image fun c => c - (1, 1))
  let U : Finset Pt := S.biUnion fun t => (T.anc t.1).toFinset.image fun a => (a, t.2)
  have hsub : V P piv T ⊆ (U : Set Pt) := by
    rintro ⟨a, k⟩ ⟨j, h1, h2⟩
    refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨(j, k), ?_, Finset.mem_image.2 ⟨a, List.mem_toFinset.2 h2, rfl⟩⟩)
    rcases h1 with h1 | h1 | ⟨c, hc, h1⟩
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨c, hc, h1.symm⟩))
  have hS : S.card ≤ 2 * P.card + piv.card := by
    have h1 := Finset.card_union_le piv (P ∪ P.image fun c => c - (1, 1))
    have h2 := Finset.card_union_le P (P.image fun c => c - (1, 1))
    have h3 := Finset.card_image_le (s := P) (f := fun c : Pt => c - (1, 1))
    change (piv ∪ (P ∪ P.image fun c => c - (1, 1))).card ≤ _
    omega
  have hU : U.card ≤ S.card * T.height := Finset.card_biUnion_le_card_mul _ _ _ fun t _ =>
    (Finset.card_image_le.trans (List.toFinset_card_le _)).trans (T.anc_length t.1)
  calc (V P piv T).ncard ≤ (U : Set Pt).ncard := Set.ncard_le_ncard hsub U.finite_toSet
    _ = U.card := Set.ncard_coe_finset U
    _ ≤ S.card * T.height := hU
    _ ≤ _ := Nat.mul_le_mul_right _ hS

/-- The hypotheses are possible: one point `(2,2)`, one pivot `(1,1)`, and a search tree over the positions `1, 2, 3`. -/
example : ∃ (P piv : Finset Pt) (T : STree), PointSet P ∧ T.IsSearch ∧ (∀ c ∈ P, Even c.1 ∧ Even c.2) ∧
    (∀ p ∈ piv, Odd p.1 ∧ Odd p.2) ∧ (∀ u, IsTerminal P piv u → T.Mem u.1) ∧ P.Nonempty ∧ piv.Nonempty := by
  refine ⟨{(2, 2)}, {(1, 1)}, .node (.node .nil 1 .nil) 2 (.node .nil 3 .nil), ⟨by simp, by simp⟩, ?_, by simp, by simp, ?_,
    by simp, by simp⟩
  · simp only [STree.IsSearch, STree.Mem, false_or, or_false, false_implies, implies_true, and_true]
    exact ⟨fun j h => by omega, fun j h => by omega⟩
  · rintro u (h | h | ⟨c, hc, h⟩)
    · rw [Finset.mem_singleton.1 h]; simp [STree.Mem]
    · rw [Finset.mem_singleton.1 h]; simp [STree.Mem]
    · rw [Finset.mem_singleton.1 hc] at h; rw [h]; simp [STree.Mem]

end RangeLIS.PaperText
