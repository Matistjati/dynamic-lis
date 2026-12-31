import RangeLIS.Curve.UFFrCell
import RangeLIS.Curve.UFFrNode
import RangeLIS.Curve.CInvG

/-!
# The kinds of the terms, their names, and the tree of H

**Paper:** `lem:regions`.

* `cut_facts`: `CutOk` for a large generation in the state; `few_of`: the field `few` of `Frame`.
* `tags_of`, `row_of`, `zero_of`, `large_of`: the fields of `Kinds` that do not need the tree.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp

open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {r : Script (composeMake T B N A A')} {S κ₀ K w k D s : ℕ} {g : Gen}

/-- After the last event nothing changes. -/
theorem V_min (s : ℕ) : (meaning W r).G.V s = (meaning W r).G.V (min s (r.I.loc W r.now)) := by
  show (_ : Steps (List Gen)).val = (_ : Steps (List Gen)).val
  rw [min_assoc, min_self]

/-- **`CutOk` for a large generation.** -/
theorem cut_facts (hc : CutOk B T.cut) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K₁ K w : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script (composeMake T B st.N A A')),
    Big B b p st κ₀ K₁ K → Setting B p st κ₀ ((sense T B).of st.N Z Z') W r → (meaning W r).G.Good w →
    ∀ k D s, ∀ g ∈ (meaning W r).G.V s, ¬ g.dom.Small → ∀ P u v shut, GenAt W r k D g P u v shut → let X := T.cut (plotOf (fxNow st.N W r.I) P u)
      g.terms.length ≤ K ∧ (X.val.filter fun c => !c.2.1).length ≤ 1 ∧ X.cost ≤ K * (st.N.S + P.p) := by
  obtain ⟨b, hc⟩ := hc
  refine ⟨b, fun p st κ₀ K₁ K w A A' Z Z' W r hB hs hG k D s g hg hS P u v shut h => ?_⟩
  have hP : ¬ P.dom.Small := h.dom ▸ hS
  have hI := hs.right.place
  have sh : P.dom.r₂ + 1 = P.dom.c₁ := by
    rw [← h.dom]
    rcases (hG.parts s).shape (List.mem_map_of_mem hg) with ⟨l, h', -, e⟩ | ⟨l, h', -, e⟩
    · exact absurd (by rw [e]; rfl) hS
    · rw [e]; rfl
  have L := h.living
  have q := L.quota
  rw [if_neg hS] at q
  have np : P.p ≤ 2 * W.n := by
    have e : P.p = held ((meaning W r).recs g.birth) g.dom := L.recs.1
    rw [e]
    exact ((held_le_card _ _).trans (recs_labels hI _)).trans (by omega)
  obtain ⟨⟨-, a2, a3⟩, -, a4⟩ := hc p st κ₀ K₁ K W r.I (plotOf (fxNow st.N W r.I) P u) hB hs.truth.1 hs.truth.2 hI rfl hP L.box.1 sh L.box.2.1 L.box.2.2
    ((L.dates.1.2.trans L.dates.2.1).trans L.dates.2.2) q.1 np ⟨L.list.1, L.list.2.1⟩ L.list.2.2
  refine ⟨le_trans (le_of_eq ?_) a2, a3, a4⟩
  have := congrArg List.length (h.large hP).1
  unfold plotsOf at this
  rw [List.length_map, List.length_map, List.length_map] at this
  exact this

/-! ### Kinds -/

/-- **The kinds in a state are those of the meaning.** -/
theorem large_of {Z : Spec (composeMake T B N A A')} (L : Lived W r) (hr : r.Right Z W S κ₀) (hk : r.Upto k D) (hs : s ≤ r.I.loc W D) (hg : g ∈ (meaning W r).G.V s) {C : Term} (hC : C ∈ g.terms) (hS : ¬ g.dom.Small) :
    (GroupSt.terms (r.play W.seed k)).high C = !(meaning W r).low C := by
  obtain ⟨P, u, v, shut, -, -, -, x⟩ := L.cells hr hk hs hg hS
  obtain ⟨c, -, y⟩ := x C hC
  rw [y.low, Bool.not_not]
  exact cell_hi y.cell

theorem few_of (hc : CutOk B T.cut) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K₁ K w : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script (composeMake T B st.N A A')),
    Big B b p st κ₀ K₁ K → Setting B p st κ₀ ((sense T B).of st.N Z Z') W r → Lived W r → (meaning W r).G.Good w →
    ∀ s, ∀ g ∈ (meaning W r).G.V s, ¬ g.dom.Small → g.terms.length ≤ K ∧ (g.terms.filter (meaning W r).low).length ≤ 1 := by
  obtain ⟨b, hc⟩ := cut_facts hc
  refine ⟨b, fun p st κ₀ K₁ K w A A' Z Z' W r hB hs L hG s g hg hS => ?_⟩
  have hr : Script.Right (A := composeMake T B st.N A A') r ((sense T B).of st.N Z Z') W p.S κ₀ := hs.right
  rw [V_min] at hg
  obtain ⟨P, u, v, shut, h⟩ := L.at_ _ _ (upto_all hr) _ (min_le_right _ _) g hg
  obtain ⟨a1, a2, -⟩ := hc p st κ₀ K₁ K w A A' Z Z' W r hB hs hG _ _ _ g hg hS P u v shut h
  refine ⟨a1, le_trans (le_of_eq ?_) a2⟩
  have hP : ¬ P.dom.Small := h.dom ▸ hS
  obtain ⟨e1, e2⟩ := h.large hP
  have e : g.terms.map (meaning W r).low = (plotsOf T (fxNow st.N W r.I) P u).map fun c => !c.1 := by
    refine List.ext_getElem? fun i => ?_
    have len := congrArg List.length e1
    rw [List.length_map, List.length_map] at len
    rw [List.getElem?_map, List.getElem?_map]
    cases hi : g.terms[i]? with
    | none =>
      have : (plotsOf T (fxNow st.N W r.I) P u)[i]? = none := List.getElem?_eq_none (len ▸ List.getElem?_eq_none_iff.1 hi)
      rw [this]; rfl
    | some C =>
      obtain ⟨c, c1, -, -, -, c5⟩ := e2 i C hi
      rw [c1, Option.map_some, Option.map_some]
      refine congrArg some ?_
      show (!((final W r).hi C).isSome) = _
      exact congrArg not (cell_hi c5)
  have f : ∀ {α : Type} (l : List α) (q : α → Bool), (l.filter q).length = (l.map q).count true := fun l q => by rw [List.count, List.countP_map, List.countP_eq_length_filter]; congr 1; try exact List.filter_congr fun a _ => by simp
  rw [f, f, e]
  unfold plotsOf
  rw [List.map_map]; rfl

theorem zero_of (L : Lived W r) (hg : g ∈ (meaning W r).G.V s) {C : Term} (hC : C ∈ g.terms) (hS : g.dom.Small) : (meaning W r).PC C = 0 ∧ (meaning W r).AC C = 0 := by
  have ow : genOf (meaning₀ W r).G C = g := L.own s g hg C hC
  constructor
  · show (if (genOf (meaning₀ W r).G C).dom.Small then 0 else _) = 0; rw [ow, if_pos hS]
  · show (if (genOf (meaning₀ W r).G C).dom.Small then 0 else _) = 0; rw [ow, if_pos hS]

theorem range_mid {α : Type} {f : α → ℕ} {a b c : List α} {n : ℕ} (h : (a ++ b ++ c).map f = List.range n) : b.map f = List.range' a.length b.length := by
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < b.length
  · have := congrArg (fun l => l[a.length + i]?) h
    simp only [List.map_append, List.append_assoc] at this
    rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [List.length_map]; exact hi)] at this
    have hn : a.length + i < n := by
      have := congrArg List.length h
      simp only [List.length_map, List.length_append, List.length_range] at this
      omega
    rw [this, List.getElem?_range hn, List.getElem?_range' hi, one_mul]
  · rw [List.getElem?_eq_none (by rw [List.length_map]; omega), List.getElem?_eq_none (by rw [List.length_range']; omega)]

/-- The terms of one generation have consecutive names. -/
theorem row_of {mk : ℕ → List Gen} {K₁ : ℕ} (hL : Logged W r K₁ mk) (hT : Told W r K mk) (hg : g ∈ (meaning W r).G.V s) : ∃ o, g.terms.map Term.name = List.range' o g.terms.length := by
  rw [V_min] at hg
  have b1 := hT.good.birth_le hg
  have b2 : g.birth ≤ r.I.loc W r.now := b1.trans (min_le_right _ _)
  have b3 := (hT.made g.birth b2 g).1 ⟨hT.good.since hg le_rfl b1, rfl⟩
  have m : g ∈ (List.range (r.I.loc W r.now + 1)).flatMap mk := List.mem_flatMap.2 ⟨_, List.mem_range.2 (by omega), b3⟩
  obtain ⟨a, c, e⟩ := List.append_of_mem m
  have n := (hL.named _ le_rfl).terms
  dsimp only at n
  rw [e, List.flatMap_append, List.flatMap_cons, ← List.append_assoc] at n
  exact ⟨_, range_mid n⟩

theorem tags_of (hG : (meaning W r).G.Good w) {g' : Gen} (hg : g ∈ (meaning W r).G.V s) {C C' : Term} (hC : C ∈ g.terms) (hg' : g' ∈ (meaning W r).G.V s) (hC' : C' ∈ g'.terms) {γ γ' : ℕ}
    (h : (GroupSt.terms (r.play W.seed k)).tag C γ = (GroupSt.terms (r.play W.seed k)).tag C' γ') : C = C' ∧ γ = γ' := by
  obtain ⟨a, b⟩ := Nat.pair_eq_pair.1 (show Nat.pair C.name γ = Nat.pair C'.name γ' from h)
  exact ⟨(hG.terms s s g hg g' hg' C hC C' hC' a).2, b⟩

end RangeLIS.Curve.Ind.Comp
