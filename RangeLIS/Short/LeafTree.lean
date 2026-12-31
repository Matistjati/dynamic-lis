import RangeLIS.Short.ContactsCharge
import RangeLIS.BelowHalf.PartTree

/-!
# Leaf units, part 15: the terms of a small part in a binary tree

**Paper (short proof):** `sec:calculation` ("Each term belongs to a node of a binary tree of intervals of heights …").

`places`: the node of each term of the partition of paper 2.  **`tree_of`**: the tree of the contract (`Pass.Tree`).
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.BelowHalf (Part IsPart Entry halves)
open Pass (Placed Tree)

/-- The rectangle of a term, as the contract writes it. -/
def boxT (t : BelowHalf.Term) : Pass.Term := ⟨t.l, t.h, t.v, t.w⟩

/-- The nodes of the terms, in the order of `Part.entries`. -/
def places : Part → ℤ → ℤ → ℕ → List Placed
  | .leaf e, a, b, d => [⟨boxT e.term, a, b, d⟩]
  | .node c es L R, a, b, d => es.map (fun e => ⟨boxT e.term, a, b, d⟩) ++ (places L a (c - 1) (d + 1) ++ places R c b (d + 1))

structure Seats (es : List Entry) (Ps : List Placed) (a b : ℤ) (d δ c : ℕ) : Prop where
  box : List.Forall₂ (fun e P => P.toTerm = boxT e.term) es Ps
  each : ∀ P ∈ Ps, (d ≤ P.d ∧ P.d < d + δ) ∧ (a ≤ P.n₀ ∧ P.n₀ ≤ P.n₁ ∧ P.n₁ ≤ b) ∧ (P.n₀ ≤ P.X₀ ∧ P.X₁ ≤ P.n₁) ∧ P.n₀ ≤ P.C₀ ∧ P.C₁ ≤ P.n₁
  apart : ∀ P ∈ Ps, ∀ Q ∈ Ps, P.d = Q.d → P.n₀ = Q.n₀ ∨ P.n₁ < Q.n₀ ∨ Q.n₁ < P.n₀
  few : ∀ (D : ℕ) (m : ℤ), Ps.countP (fun P => decide (P.d = D ∧ P.n₀ = m)) ≤ c

theorem seats_of {Z : List WaveLIS.Point} {x₀ x₁ : ℤ} {B S P Q : ℕ} (hQ : 1 ≤ Q) {a b : ℤ} {p : Part} (h : IsPart Z x₀ x₁ B S P Q a b p) : ∀ (k d : ℕ), b - a < 2 ^ k → Seats p.entries (places p a b d) a b d (k + 1) Q := by
  induction h with
  | @leaf a b e h1 h2 h3 h4 =>
    intro k d _
    have me : ∀ R ∈ places (.leaf e) a b d, R = ⟨boxT e.term, a, b, d⟩ := fun R hR => List.mem_singleton.1 hR
    refine ⟨.cons rfl .nil, fun R hR => ?_, fun R hR R' hR' _ => ?_, fun D m => (List.countP_le_length).trans hQ⟩
    · rw [me R hR, h2]; exact ⟨⟨le_rfl, by simp only; omega⟩, ⟨le_rfl, h1, le_rfl⟩, ⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩
    · rw [me R hR, me R' hR']; exact Or.inl rfl
  | @node a b es L R h1 h2 h3 h4 h5 hL hR ihL ihR =>
    intro k d hk
    obtain ⟨k', rfl, k1, k2⟩ := halves h1 hk
    have l := ihL k' (d + 1) k1
    have r := ihR k' (d + 1) k2
    set c := (a + b + 1) / 2 with hc
    have ac : a < c ∧ c ≤ b := by omega
    have own : ∀ X ∈ es.map (fun e => (⟨boxT e.term, a, b, d⟩ : Placed)), ∃ e ∈ es, X = ⟨boxT e.term, a, b, d⟩ := fun X hX => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hX; exact ⟨e, he, rfl⟩
    have sp : ∀ X ∈ places (.node c es L R) a b d, (∃ e ∈ es, X = ⟨boxT e.term, a, b, d⟩) ∨ X ∈ places L a (c - 1) (d + 1) ∨ X ∈ places R c b (d + 1) := fun X hX => by
      rcases List.mem_append.1 hX with hX | hX
      · exact Or.inl (own X hX)
      · exact Or.inr (List.mem_append.1 hX)
    refine ⟨?_, fun X hX => ?_, fun X hX Y hY e => ?_, fun D m => ?_⟩
    · refine List.rel_append ?_ (List.rel_append l.box r.box)
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun e _ => rfl
    · rcases sp X hX with ⟨e, he, rfl⟩ | hX | hX
      · have s := h3.shape _ (List.mem_map_of_mem (f := Entry.term) he)
        refine ⟨⟨le_rfl, by simp only; omega⟩, ⟨le_rfl, h1.le, le_rfl⟩, ?_, ?_⟩ <;> simp only [boxT] <;> omega
      · have := l.each X hX; exact ⟨by omega, by omega, this.2.2⟩
      · have := r.each X hX; exact ⟨by omega, by omega, this.2.2⟩
    · rcases sp X hX with ⟨x, _, rfl⟩ | hX | hX <;> rcases sp Y hY with ⟨y, _, rfl⟩ | hY | hY
      · exact Or.inl rfl
      · have := l.each Y hY; simp only at e; omega
      · have := r.each Y hY; simp only at e; omega
      · have := l.each X hX; simp only at e; omega
      · exact l.apart X hX Y hY e
      · have := l.each X hX; have := r.each Y hY; exact Or.inr (Or.inl (by omega))
      · have := r.each X hX; simp only at e; omega
      · have := r.each X hX; have := l.each Y hY; exact Or.inr (Or.inr (by omega))
      · exact r.apart X hX Y hY e
    · change (_ ++ (_ ++ _) : List Placed).countP _ ≤ Q
      rw [List.countP_append, List.countP_append]
      have z : ∀ T : List Placed, (∀ X ∈ T, ¬ (X.d = D ∧ X.n₀ = m)) → T.countP (fun P => decide (P.d = D ∧ P.n₀ = m)) = 0 := fun T hT => List.countP_eq_zero.2 fun X hX => by simpa using hT X hX
      by_cases e : D = d
      · rw [z (places L a (c - 1) (d + 1)) fun X hX c => by have := l.each X hX; omega, z (places R c b (d + 1)) fun X hX c => by have := r.each X hX; omega]
        have := List.countP_le_length (p := fun P : Placed => decide (P.d = D ∧ P.n₀ = m)) (l := es.map fun e => (⟨boxT e.term, a, b, d⟩ : Placed))
        rw [List.length_map] at this; omega
      · rw [z (es.map _) fun X hX c => by obtain ⟨y, _, rfl⟩ := own X hX; exact e c.1.symm]
        have := l.few D m; have := r.few D m
        by_cases hm : m < c
        · rw [z (places R c b (d + 1)) fun X hX c => by have := r.each X hX; omega]; omega
        · rw [z (places L a (c - 1) (d + 1)) fun X hX c => by have := l.each X hX; omega]; omega

/-- **The tree of the contract**, if the terms have the numbers `0, 1, …`. -/
theorem tree_of {Z : List WaveLIS.Point} {x₀ x₁ : ℤ} {B S P Q : ℕ} (hQ : 1 ≤ Q) {a b : ℤ} {p : Part} (h : IsPart Z x₀ x₁ B S P Q a b p) {k ω : ℕ} (hk : b - a < 2 ^ k) (h1 : k + 1 ≤ ω) (h2 : Q ≤ ω) {ids : List ℕ} (hi : ids = List.range' 0 p.entries.length) :
    ∃ P : {j // j ∈ ids} → Placed, Tree P ω ω ∧ ∀ j e, p.entries[j.1]? = some e → (P j).toTerm = boxT e.term := by
  have s := seats_of hQ h k 0 hk
  have ln := s.box.length_eq
  have lt : ∀ j : {j // j ∈ ids}, j.1 < (places p a b 0).length := fun j => by
    have a : ∀ i ∈ ids, i < p.entries.length := fun i hx => by rw [hi, List.mem_range'_1] at hx; omega
    exact ln ▸ a j.1 j.2
  have me : ∀ j, (places p a b 0)[j.1]'(lt j) ∈ places p a b 0 := fun j => List.getElem_mem _
  refine ⟨fun j => (places p a b 0)[j.1]'(lt j), ⟨fun j => (s.each _ (me j)).2.2, fun j => by have := (s.each _ (me j)).1; omega, fun i j e => s.apart _ (me i) _ (me j) e, fun i => ?_⟩, fun j e he => ?_⟩
  · classical
    generalize hD : ((places p a b 0)[i.1]'(lt i)).d = D
    generalize hm : ((places p a b 0)[i.1]'(lt i)).n₀ = m
    refine le_trans ?_ ((s.few D m).trans h2)
    set l := places p a b 0 with hl
    have : l.countP (fun P => decide (P.d = D ∧ P.n₀ = m)) = (Finset.univ.filter fun j : Fin l.length => (l.get j).d = D ∧ (l.get j).n₀ = m).card := by
      conv_lhs => rw [← List.ofFn_get l]
      rw [List.countP_eq_length_filter, ← List.map_id (List.ofFn l.get), List.ofFn_eq_map, List.map_map, List.filter_map, List.length_map]
      rw [Finset.card_def]
      rfl
    rw [this]
    refine Finset.card_le_card_of_injOn (fun j => ⟨j.1, lt j⟩) (fun j hj => ?_) fun j _ j' _ e => Subtype.ext (by simpa using e)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj ⊢
    exact hj
  · obtain ⟨q1, q2⟩ := List.getElem?_eq_some_iff.1 he
    have := List.forall₂_iff_get.1 s.box
    have := this.2 j.1 q1 (lt j)
    simp only [List.get_eq_getElem] at this
    rw [q2] at this
    exact this

end RangeLIS.Short.Leaf
