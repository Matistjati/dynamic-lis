import RangeLIS.Short.VoteGroup

/-!
# Short proof, §12.5: **lem:group-boxes**, the number of refused boxes, and the lemma

**Paper:** `lem:group-boxes`, "Counting".
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass

open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed)

variable {τ : Type} {Γ : τ → Type} [Fintype τ] [∀ t, Fintype (Γ t)] {H : GroupStep τ Γ} {High : τ → Prop}

/-- Why a box in a marked high term is refused: the corners differ, or a layer refuses in its own tests, or the old hull meets `Ξ` and is not contained in it.  `reporters`: more than `3m` layers have reported at both corners. -/
theorem high_why (K : H.Ok High) {w : Work τ Γ} (g : w.Good H High) {t : τ} (k : w.kind = .high t) (reporters : by classical exact 3 * (H.m t) < (Finset.univ.filter fun γ => (w.job t γ).isSome).card) (h : w.out H = none) :
    w.d₁ ≠ w.d₂ ∨ (∃ γ, (w.job t γ).isSome ∧ w.vote H t γ = none) ∨ Part (fun x _ => (H.P t).toTerm.Site x) ⟨w.o₁, w.o₂, w.B.c₁, w.B.c₂⟩ := by
  classical
  by_contra c
  push Not at c
  obtain ⟨c1, c2, c3⟩ := c
  have S := g.setup K k
  obtain ⟨hi, -, -⟩ := g.high t k
  obtain ⟨ξ', more, a⟩ := high_passes S (fun γ => K.layO t γ hi) (fun γ => K.layN t γ hi) (K.denseO t hi) (K.denseN t hi) g.old₁ (w.vote H t) (g.vote K k)
    (R := Finset.univ.filter fun γ => (w.job t γ).isSome) (fun γ hγ => Option.isSome_iff_ne_none.2 (c2 γ (Finset.mem_filter.1 hγ).2)) (by convert reporters)
  obtain ⟨h1, -, -⟩ := old_ok K.old K.same
  have oo : w.o₁ ≤ w.o₂ := lbest_mono h1 (old_ok K.old K.same).2.1 g.names.1 g.ne.1 g.names.2 g.ends.1 g.ne.2 g.ends.2 (old_site K.same g.old₁) (old_site K.same g.old₂)
  have or : w.d₁ = ξ' ∨ (H.P t).X₁ < w.o₁ ∨ w.o₂ < (H.P t).X₀ := by
    by_cases s : (H.P t).toTerm.Site w.o₁
    · exact Or.inl (g.fst.trans (a s))
    · right
      by_contra n
      push Not at n
      have hx := S.term.x
      have lt : w.o₁ < (H.P t).X₀ := by
        by_contra q
        exact s ⟨not_lt.1 q, n.1⟩
      exact c3 ⟨⟨(H.P t).X₀, w.B.c₁, ⟨⟨lt.le, n.2⟩, le_rfl, g.ne.2⟩, le_rfl, hx⟩, w.o₁, w.B.c₁, ⟨⟨le_rfl, oo⟩, le_rfl, g.ne.2⟩, s⟩
  unfold Work.out at h
  rw [k] at h
  simp only at h
  rw [if_pos ⟨c1, ξ', more, or⟩] at h
  cases h

theorem rect_boxed (t : Term) : Boxed (Rect t) := fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => ⟨⟨h1.1.1.trans h3, h4.trans h2.1.2⟩, h1.2.1.trans h5, h6.trans h2.2.2⟩

theorem site_boxed (t : Term) : Boxed (fun x _ => t.Site x) := fun _ _ _ _ _ _ h1 h2 h3 h4 _ _ => ⟨h1.1.trans h3, h4.trans h2.2⟩

theorem countP_le_sum {α β : Type} [Fintype β] (L : List α) (p : α → Bool) (q : β → α → Bool) (h : ∀ x ∈ L, p x = true → ∃ t, q t x = true) : L.countP p ≤ ∑ t, L.countP (q t) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.countP_cons, Finset.sum_add_distrib]
    refine Nat.add_le_add ih ?_
    split_ifs with c
    · obtain ⟨t, ht⟩ := h x List.mem_cons_self c
      exact (by simp [ht] : 1 ≤ if q t x = true then 1 else 0).trans (Finset.single_le_sum (f := fun t => if q t x = true then 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
    · exact Nat.zero_le _

theorem countP_le_five {α : Type} (L : List α) (p a b c d e : α → Bool) (h : ∀ x ∈ L, p x = true → a x = true ∨ b x = true ∨ c x = true ∨ d x = true ∨ e x = true) :
    L.countP p ≤ L.countP a + L.countP b + L.countP c + L.countP d + L.countP e := count_five L p a b c d e h

/-- `W × [z₁,z₂]` and `W° × [z₁,z₂]` form ordered lists. -/
theorem hull_boxes (K : H.Ok High) {L : List (Work τ Γ)} (g : ∀ w ∈ L, w.Good H High) (o : Ordered (L.map Work.B)) :
    Ordered (L.map fun w => ⟨w.x₁, w.x₂, w.B.c₁, w.B.c₂⟩) ∧ Ordered (L.map fun w => ⟨w.o₁, w.o₂, w.B.c₁, w.B.c₂⟩) := by
  obtain ⟨P, P'⟩ := group_products K.old K.new K.same K.range
  have hb : ∀ w ∈ L, w.B.In (axis H.G.i₀ H.G.i₁ H.G.h₀ H.G.h₁ H.G.h₀ H.G.h₁).both := fun w h => box_in (g w h).ne (g w h).names (g w h).ends
  have hu := fun w h => group_hulls K.same K.old (g w h).ne.2 (g w h).ends (g w h).site₁ (g w h).site₂ (g w h).old₁ (g w h).old₂
  exact ⟨(hulls_ordered P' o hb fun w h => (hu w h).2).2.1, (hulls_ordered P o hb fun w h => (hu w h).1).2.1⟩

open Classical in
/-- "For each marked term … refuses at most two boxes": the test "Place", and the last test. -/
theorem place_count (K : H.Ok High) {L : List (Work τ Γ)} (g : ∀ w ∈ L, w.Good H High) (o : Ordered (L.map Work.B)) :
    L.countP (fun w => decide (∃ t, Part (Rect (H.P t).toTerm) ⟨w.x₁, w.x₂, w.B.c₁, w.B.c₂⟩)) ≤ 2 * Fintype.card τ ∧
      L.countP (fun w => decide (∃ t, Part (fun x _ => (H.P t).toTerm.Site x) ⟨w.o₁, w.o₂, w.B.c₁, w.B.c₂⟩)) ≤ 2 * Fintype.card τ := by
  obtain ⟨o1, o2⟩ := hull_boxes K g o
  constructor
  · refine (countP_le_sum L _ (fun t w => decide (Part (Rect (H.P t).toTerm) ⟨w.x₁, w.x₂, w.B.c₁, w.B.c₂⟩)) fun w _ h => by simpa using h).trans ((Finset.sum_le_card_nsmul Finset.univ _ 2 fun t _ => ?_).trans (by simp [mul_comm]))
    · have := partial_two (rect_boxed (H.P t).toTerm) o1
      rwa [countP_map'] at this
  · refine (countP_le_sum L _ (fun t w => decide (Part (fun x _ => (H.P t).toTerm.Site x) ⟨w.o₁, w.o₂, w.B.c₁, w.B.c₂⟩)) fun w _ h => by simpa using h).trans ((Finset.sum_le_card_nsmul Finset.univ _ 2 fun t _ => ?_).trans (by simp [mul_comm]))
    · have := partial_two (site_boxed (H.P t).toTerm) o2
      rwa [countP_map'] at this

end RangeLIS.Short.Pass
