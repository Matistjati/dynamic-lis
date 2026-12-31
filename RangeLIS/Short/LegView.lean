import RangeLIS.Short.LegSum

/-!
# Short proof, leg calculations, 8: numbers of a view

* `GView.Good.larger`: a view that is right with some numbers is right with larger ones.
* **`marked_few`**: "every event concerns `≲ 1` of the terms": at most `ω²` marked terms for each event.
* **`layer_few`**: the sizes of the marked layers together are `≲ S` for each event (eq:quota).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve.Ind (Truth Place)
open Pass (Placed Tree)

variable {W : Truth} {I : Place} {u D ω κ cφ cρ ω' κ' cφ' cρ' k : ℕ} {fin : Prop}

theorem LayerView.Good.larger {l : LayerView} {t : Pass.Term} (h : l.Good W I u D ω κ cφ cρ fin t k) (h1 : ω ≤ ω') (h2 : κ ≤ κ') (h3 : cφ ≤ cφ') (h4 : cρ ≤ cρ') : l.Good W I u D ω' κ' cφ' cρ' fin t k :=
  ⟨h.marks, h.up, h.inside, h.fst.larger h1 h2 (Nat.mul_le_mul_right _ h3) (Nat.mul_le_mul_right _ h4), h.snd.larger h1 h2 (Nat.mul_le_mul_right _ h3) (Nat.mul_le_mul_right _ h4)⟩

theorem TermView.Good.larger {τ : TermView} (h : τ.Good W I u D ω κ cφ cρ fin) (h1 : ω ≤ ω') (h2 : κ ≤ κ') (h3 : cφ ≤ cφ') (h4 : cρ ≤ cρ') : τ.Good W I u D ω' κ' cφ' cρ' fin where
  box := h.box
  kind := h.kind
  ord s e := (h.ord s e).larger h1 h2 (Nat.mul_le_mul_right _ h3) (Nat.mul_le_mul_right _ h4)
  high ls e := by obtain ⟨a, b, c, d, r⟩ := h.high ls e; exact ⟨a, b, c.trans h1, fun l m => (d l m).larger h1 h2 h3 h4, r⟩
  thin ls e := by obtain ⟨Λ, a, b⟩ := h.thin ls e; exact ⟨Λ, a, fun l m => (b l m).trans (Nat.mul_le_mul_right _ h1)⟩
  size := h.size

theorem GView.Good.larger {V : GView} {Dom : ℤ → ℤ → Prop} {src : List PaperText.Below.Pt} {i₀ : ℤ} (h : V.Good W I u D ω κ cφ cρ fin Dom src i₀) (h1 : ω ≤ ω') (h2 : κ ≤ κ') (h3 : cφ ≤ cφ') (h4 : cρ ≤ cρ') :
    V.Good W I u D ω' κ' cφ' cρ' fin Dom src i₀ where
  all := ⟨h.all.1, h.all.2.trans (Nat.mul_le_mul_right _ h1)⟩
  term j := ⟨(h.term j).1.trans h1, (h.term j).2.1, fun τ e => ((h.term j).2.2 τ e).larger h1 h2 h3 h4⟩
  part := h.part
  only := h.only
  tree := by
    obtain ⟨P, T, e⟩ := h.tree
    exact ⟨P, ⟨T.inside, fun t => (T.depth t).trans_le h1, T.disjoint, fun t => (T.few t).trans h1⟩, e⟩
  ends z a b := ⟨(h.ends z a b).1.trans h1, (h.ends z a b).2⟩
  sites z a b := ⟨(h.sites z a b).1.trans h1, (h.sites z a b).2⟩
  marked := ⟨h.marked.1.trans (Nat.mul_le_mul_right _ h1), h.marked.2⟩
  legs := h.legs.larger h1 h2 (Nat.mul_le_mul_right _ h3) (Nat.mul_le_mul_right _ h4)

open Classical in
/-- The terms whose span contains one height. -/
theorem leg_height_few {ι : Type} [Fintype ι] {P : ι → Placed} {δ c : ℕ} (H : Tree P δ c) (h : ℤ) : (Finset.univ.filter fun t => (P t).X₀ < h ∧ h ≤ (P t).C₁).card ≤ δ * c := by
  have sub : (Finset.univ.filter fun t => (P t).X₀ < h ∧ h ≤ (P t).C₁) ⊆ (Finset.range δ).biUnion fun e => Finset.univ.filter fun t => (P t).d = e ∧ (P t).X₀ < h ∧ h ≤ (P t).C₁ := fun t ht => by
    have : (P t).X₀ < h ∧ h ≤ (P t).C₁ := (Finset.mem_filter.1 ht).2
    exact Finset.mem_biUnion.2 ⟨_, Finset.mem_range.2 (H.depth t), by simp [this]⟩
  refine (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul _ _ c fun e _ => ?_).trans (by rw [Finset.card_range]))
  rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun t => (P t).d = e ∧ (P t).X₀ < h ∧ h ≤ (P t).C₁) with z | ⟨s, hs⟩
  · rw [z]; simp
  · obtain ⟨s1, s2, s3⟩ := (Finset.mem_filter.1 hs).2
    refine (Finset.card_le_card fun t ht => ?_).trans (H.few s)
    obtain ⟨t1, t2, t3⟩ := (Finset.mem_filter.1 ht).2
    have i := H.inside s; have j := H.inside t
    have := H.disjoint t s (by rw [t1, s1])
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rw [t1, s1], by omega⟩

open Classical in
/-- **At most `ω²` marked terms for each event.** -/
theorem marked_few {V : GView} {Dom : ℤ → ℤ → Prop} {src : List PaperText.Below.Pt} {i₀ : ℤ} (h : V.Good W I u D ω κ cφ cρ fin Dom src i₀) : V.marked.val.length ≤ (I.own W u D).length * (ω * ω) := by
  obtain ⟨P, T, e⟩ := h.tree
  obtain ⟨-, nd, m⟩ := h.marked
  rw [← List.toFinset_card_of_nodup nd]
  have sub : V.marked.val.toFinset ⊆ (I.own W u D).toFinset.biUnion fun v => (Finset.univ.filter fun t => (P t).X₀ < v.c.2 ∧ v.c.2 ≤ (P t).C₁).image Subtype.val := fun j hj => by
    obtain ⟨τ, a, b⟩ := (m j).1 (List.mem_toFinset.1 hj)
    have hall : j ∈ V.all.val := (h.term j).2.1.2 (by rw [a]; exact Option.some_ne_none _)
    obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos b
    obtain ⟨v1, v2⟩ := List.mem_filter.1 hv
    have q := e ⟨j, hall⟩ τ a
    rw [decide_eq_true_eq] at v2
    refine Finset.mem_biUnion.2 ⟨v, List.mem_toFinset.2 v1, Finset.mem_image.2 ⟨⟨j, hall⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩⟩
    rw [← q] at v2; exact v2
  refine (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul _ _ (ω * ω) fun v _ => Finset.card_image_le.trans (leg_height_few T _)).trans ?_)
  exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)

theorem list_sum_le {α : Type} (l : List α) (f : α → ℕ) (c : ℕ) (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) (h x List.mem_cons_self)

/-- **The marked layers.** -/
theorem layer_few {V : GView} {Dom : ℤ → ℤ → Prop} {src : List PaperText.Below.Pt} {i₀ : ℤ} {S : ℕ} (h : V.Good W I u D ω κ cφ cρ fin Dom src i₀)
    (nr : ∀ j τ ls, (V.term j).val = some τ → τ.body = .high ls → ∀ l ∈ ls, l.ps.size ≤ ω * S) :
    (V.marked.val.map fun j => (((V.term j).val.map TermView.count).getD 0)).sum ≤ (I.own W u D).length * (ω * ω) * (1 + ω * (ω * S)) := by
  refine (list_sum_le _ _ (1 + ω * (ω * S)) fun j _ => ?_).trans (Nat.mul_le_mul_right _ (marked_few h))
  cases q : (V.term j).val with
  | none => exact Nat.zero_le _
  | some τ =>
    show τ.count ≤ _
    unfold TermView.count
    cases b : τ.body with
    | ord s => exact Nat.le_add_right _ _
    | high ls =>
      obtain ⟨-, -, c, -⟩ := ((h.term j).2.2 τ q).high ls b
      exact Nat.add_le_add_left ((list_sum_le ls _ _ fun l m => nr j τ ls q b l m).trans (Nat.mul_le_mul_right _ c)) _

end RangeLIS.Short
