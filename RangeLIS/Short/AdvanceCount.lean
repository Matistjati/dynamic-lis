import RangeLIS.Short.ClaimsGood

/-!
# Short proof: how many terms contain a height

**Paper:** "Each term belongs to a node of a binary tree … `≲ 1` depths, … `≲ 1` terms": the nodes that contain a height are one for each depth.

`height_few`: a height is in the spans of at most `ω²` terms.  `seen_sum`: so the numbers `k_j` of the events that concern the marked terms have a sum of at most `ω² k`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve.Ind (Truth Place)
open Pass (Placed Tree)

/-- The places of a tree whose nodes contain `y`. -/
theorem places_few {τ : Type} [Fintype τ] {P : τ → Placed} {D c : ℕ} (H : Tree P D c) (y : ℤ) (S : Finset τ) (hS : ∀ t ∈ S, (P t).n₀ ≤ y ∧ y ≤ (P t).n₁) : S.card ≤ D * c := by
  classical
  have h := Finset.card_le_mul_card_image_of_maps_to (s := S) (t := Finset.range D) (f := fun t => (P t).d) (fun t _ => Finset.mem_range.2 (H.depth t)) c fun d _ => by
    rcases (S.filter fun t => (P t).d = d).eq_empty_or_nonempty with e | ⟨s, hs⟩
    · rw [e]; exact Nat.zero_le _
    · obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
      refine le_trans (Finset.card_le_card fun t ht => ?_) (H.few s)
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, t2.trans s2.symm, ?_⟩
      have a := hS s s1; have b := hS t t1
      rcases H.disjoint t s (t2.trans s2.symm) with q | q | q <;> omega
  rw [Finset.card_range] at h
  rw [Nat.mul_comm]; exact h

section
variable {V : GView} {W : Truth} {I : Place} {u D ω κ cφ cρ : ℕ} {fin : Prop} {Dom : ℤ → ℤ → Prop} {src : List PaperText.Below.Pt} {i₀ : ℤ}

/-- **A height is in at most `ω²` spans.** -/
theorem height_few (h : V.Good W I u D ω κ cφ cρ fin Dom src i₀) (y : ℤ) {js : List ℕ} (nd : js.Nodup) (hj : ∀ j ∈ js, ∃ τ, (V.term j).val = some τ ∧ τ.box.X₀ ≤ y ∧ y ≤ τ.box.C₁) : js.length ≤ ω * ω := by
  classical
  obtain ⟨P, T, e⟩ := h.tree
  have mem : ∀ j ∈ js, j ∈ V.all.val := fun j k => by
    obtain ⟨τ, a, -⟩ := hj j k
    exact (h.term j).2.1.2 (by rw [a]; simp)
  have q := places_few T y (Finset.univ.filter fun j => j.1 ∈ js) fun t ht => by
    have k := (Finset.mem_filter.1 ht).2
    obtain ⟨τ, a, b, c⟩ := hj t.1 k
    have ee := e t τ a
    have i := T.inside t
    have e1 : (P t).X₀ = τ.box.X₀ := by rw [← ee]
    have e2 : (P t).C₁ = τ.box.C₁ := by rw [← ee]
    omega
  refine le_trans (le_of_eq ?_) q
  rw [← List.toFinset_card_of_nodup nd]
  refine Finset.card_bij (fun j hj => ⟨j, mem j (List.mem_toFinset.1 hj)⟩) (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, List.mem_toFinset.1 hj⟩) (fun a _ b _ q => by simpa using q) fun b hb => ?_
  exact ⟨b.1, List.mem_toFinset.2 (Finset.mem_filter.1 hb).2, rfl⟩

/-- The number of the events that concern the term `j`. -/
def seenOf (V : GView) (W : Truth) (I : Place) (u D j : ℕ) : ℕ := match (V.term j).val with
  | some τ => seen W I u D τ.box.X₀ τ.box.C₁
  | none => 0

theorem swap_count {α β : Type} (p : α → β → Bool) (A : List α) : ∀ B : List β, (A.map fun a => (B.filter fun b => p a b).length).sum = (B.map fun b => (A.filter fun a => p a b).length).sum
  | [] => by simp
  | b :: B => by
    rw [List.map_cons, List.sum_cons, ← swap_count p A B]
    induction A with
    | nil => rfl
    | cons a A ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
      split_ifs <;> (try simp only [List.length_cons]) <;> omega

/-- **All marked terms together.** -/
theorem seen_sum (h : V.Good W I u D ω κ cφ cρ fin Dom src i₀) : (V.marked.val.map (seenOf V W I u D)).sum ≤ (I.own W u D).length * (ω * ω) := by
  set p : ℕ → PaperText.Below.Ev → Bool := fun j v => match (V.term j).val with
    | some τ => decide (τ.box.X₀ < v.c.2 ∧ v.c.2 ≤ τ.box.C₁)
    | none => false with ep
  have e : ∀ j, seenOf V W I u D j = ((I.own W u D).filter fun v => p j v).length := fun j => by
    simp only [seenOf, ep]
    cases (V.term j).val with
    | none => simp
    | some τ => rfl
  rw [List.map_congr_left fun j _ => e j, swap_count p]
  have q := List.sum_le_card_nsmul ((I.own W u D).map fun v => (V.marked.val.filter fun j => p j v).length) (ω * ω) fun x hx => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
    refine height_few h v.c.2 (h.marked.2.1.filter _) fun j hj => ?_
    obtain ⟨-, a⟩ := List.mem_filter.1 hj
    simp only [ep] at a
    cases c : (V.term j).val with
    | none => rw [c] at a; simp at a
    | some τ => rw [c] at a; have a := of_decide_eq_true a; exact ⟨τ, rfl, a.1.le, a.2⟩
  simpa using q
end

end RangeLIS.Short
