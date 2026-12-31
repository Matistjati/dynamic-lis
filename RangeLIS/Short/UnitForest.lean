import RangeLIS.Short.UnitGather

/-!
# Short proof, units, part 13: the terms of the group lie on a tree

**Paper:** `lem:units` (c), `lem:structure`: "Each term belongs to a node of a binary tree of intervals of heights … The tree has `≲ 1` depths, the nodes of one depth are disjoint, and each has `≲ 1` terms."

The tree of a unit hangs below the node of the unit in the height tree: a term at the depth `d'` of the unit's tree, for a unit at the depth `δ`, has the depth `δ ω + d'`, and its node is cut to the heights of the unit.  **`forest`**.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.Curve.Ind (Place Truth)
open Pass (Term Placed)

variable {b u t τ D ω K : ℕ} {W : Truth} {G : Given} {A : Makers} {P : Part} {fin : Prop} {d e : ℤ} {T : Tree}

/-- `Pass.Tree`, for the names with `S`. -/
structure Grove (S : ℕ → Prop) (P : ℕ → Placed) (δ c : ℕ) (d e : ℤ) : Prop where
  inside : ∀ t, S t → ((P t).n₀ ≤ (P t).X₀ ∧ (P t).X₁ ≤ (P t).n₁) ∧ (P t).n₀ ≤ (P t).C₀ ∧ (P t).C₁ ≤ (P t).n₁
  depth : ∀ t, S t → (P t).d < δ
  disjoint : ∀ s t, S s → S t → (P s).d = (P t).d → (P s).n₀ = (P t).n₀ ∨ (P s).n₁ < (P t).n₀ ∨ (P t).n₁ < (P s).n₀
  few : ∀ s, S s → ∀ l : List ℕ, l.Nodup → (∀ t ∈ l, S t ∧ (P t).d = (P s).d ∧ (P t).n₀ = (P s).n₀) → l.length ≤ c
  room : ∀ t, S t → d ≤ (P t).n₀ ∧ (P t).n₀ ≤ (P t).n₁ ∧ (P t).n₁ ≤ e

/-- The tree of a view, cut to the heights `[d, e]` that contain all its boxes. -/
theorem grove_view {V : GView} {I : Place} {κ φ ρ : ℕ} {Dom : ℤ → ℤ → Prop} {src : List PaperText.Below.Pt} {i₀ : ℤ} (h : V.Good W I τ D ω κ φ ρ fin Dom src i₀) :
    ∃ Pl : ℕ → Placed, Grove (fun i => ∃ σ, (V.term i).val = some σ) Pl ω ω I.d I.e ∧ ∀ i σ, (V.term i).val = some σ → (Pl i).toTerm = σ.box := by
  classical
  obtain ⟨P, T, q⟩ := h.tree
  have al : ∀ {i σ}, (V.term i).val = some σ → i ∈ V.all.val := fun {i σ} w => (h.term i).2.1.2 (by rw [w]; simp)
  let Pl : ℕ → Placed := fun i => if m : i ∈ V.all.val then { P ⟨i, m⟩ with n₀ := max (P ⟨i, m⟩).n₀ I.d, n₁ := min (P ⟨i, m⟩).n₁ I.e } else ⟨⟨0, 0, 0, 0⟩, 0, 0, 0⟩
  have ev : ∀ i (m : i ∈ V.all.val), Pl i = { P ⟨i, m⟩ with n₀ := max (P ⟨i, m⟩).n₀ I.d, n₁ := min (P ⟨i, m⟩).n₁ I.e } := fun i m => dif_pos m
  have bx : ∀ i σ (w : (V.term i).val = some σ), (P ⟨i, al w⟩).toTerm = σ.box ∧ σ.box.In I.d I.e ∧ σ.box.C₀ ≤ σ.box.C₁ := fun i σ w => ⟨q ⟨i, al w⟩ σ w, ((h.term i).2.2 σ w).box⟩
  have fact : ∀ i σ (w : (V.term i).val = some σ), let p := P ⟨i, al w⟩; (I.d ≤ p.X₀ ∧ p.X₀ ≤ p.X₁ ∧ p.X₁ ≤ I.e ∧ I.d ≤ p.C₀ ∧ p.C₀ ≤ p.C₁ ∧ p.C₁ ≤ I.e) ∧ (p.n₀ ≤ p.X₀ ∧ p.X₁ ≤ p.n₁) ∧ p.n₀ ≤ p.C₀ ∧ p.C₁ ≤ p.n₁ := fun i σ w => by
    obtain ⟨b1, b2, b3⟩ := bx i σ w
    refine ⟨?_, T.inside ⟨i, al w⟩⟩
    rw [b1]; exact ⟨b2.x₀, b2.x, b2.x₁, b2.c₀, b3, b2.c₁⟩
  refine ⟨Pl, ⟨?_, ?_, ?_, ?_, ?_⟩, fun i σ w => ?_⟩
  · rintro i ⟨σ, w⟩
    have := fact i σ w
    rw [ev i (al w)]; dsimp only at this ⊢; omega
  · rintro i ⟨σ, w⟩
    rw [ev i (al w)]; exact T.depth ⟨i, al w⟩
  · rintro s t ⟨σ, w⟩ ⟨σ', w'⟩ q
    have f1 := fact s σ w; have f2 := fact t σ' w'
    rw [ev s (al w), ev t (al w')] at q ⊢
    have := T.disjoint ⟨s, al w⟩ ⟨t, al w'⟩ q
    dsimp only at f1 f2 this ⊢; omega
  · rintro s ⟨σ, w⟩ l nd hl
    have f1 := fact s σ w
    have key : l.toFinset ⊆ (Finset.univ.filter fun t => (P t).d = (P ⟨s, al w⟩).d ∧ (P t).n₀ = (P ⟨s, al w⟩).n₀).image Subtype.val := fun t ht => by
      obtain ⟨⟨σ', w'⟩, a, b⟩ := hl t (List.mem_toFinset.1 ht)
      have f2 := fact t σ' w'
      rw [ev s (al w), ev t (al w')] at a b
      have := T.disjoint ⟨t, al w'⟩ ⟨s, al w⟩ a
      refine Finset.mem_image.2 ⟨⟨t, al w'⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ?_⟩, rfl⟩
      dsimp only at f1 f2 this b ⊢; omega
    rw [← List.toFinset_card_of_nodup nd]
    refine (Finset.card_le_card key).trans (Finset.card_image_le.trans ?_)
    convert T.few ⟨s, al w⟩
  · rintro i ⟨σ, w⟩
    have := fact i σ w
    rw [ev i (al w)]; dsimp only at this ⊢; omega
  · rw [ev i (al w)]; exact (bx i σ w).1

/-- Back to the tree of the contract. -/
theorem Grove.tree {S : ℕ → Prop} {Pl : ℕ → Placed} {δ c : ℕ} (h : Grove S Pl δ c d e) {js : List ℕ} (hS : ∀ j ∈ js, S j) : Pass.Tree (fun j : {j // j ∈ js} => Pl j.1) δ c := by
  classical
  refine ⟨fun t => h.inside t.1 (hS _ t.2), fun t => h.depth t.1 (hS _ t.2), fun s t => h.disjoint s.1 t.1 (hS _ s.2) (hS _ t.2), fun s => ?_⟩
  have := h.few s.1 (hS _ s.2) ((Finset.univ.filter fun t : {j // j ∈ js} => (Pl t.1).d = (Pl s.1).d ∧ (Pl t.1).n₀ = (Pl s.1).n₀).toList.map Subtype.val) ((Finset.nodup_toList _).map Subtype.val_injective) fun t ht => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    exact ⟨hS _ x.2, (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2⟩
  rw [List.length_map, Finset.length_toList] at this
  convert this

/-- What the units offer, for the whole tree. -/
def Offers (A : Makers) (W : Truth) (t τ D ω κ φ ρ : ℕ) (fin : Prop) (T : Tree) : Prop := ∀ P ∈ T.parts, (upOf A P t).view.Good W P.G.I τ D ω κ φ ρ fin (domOf P.G) [] P.G.i₀

theorem Offers.leaf {κ φ ρ : ℕ} (h : Offers A W t τ D ω κ φ ρ fin (.leaf P)) : (upOf A P t).view.Good W P.G.I τ D ω κ φ ρ fin (domOf P.G) [] P.G.i₀ := h P (List.mem_singleton_self _)
theorem Offers.cross {κ φ ρ : ℕ} {lo hi : Tree} (h : Offers A W t τ D ω κ φ ρ fin (.cross P lo hi)) : (upOf A P t).view.Good W P.G.I τ D ω κ φ ρ fin (domOf P.G) [] P.G.i₀ ∧ Offers A W t τ D ω κ φ ρ fin lo ∧ Offers A W t τ D ω κ φ ρ fin hi :=
  ⟨h P List.mem_cons_self, fun V hV => h V (List.mem_cons_of_mem _ (List.mem_append_left _ hV)), fun V hV => h V (List.mem_cons_of_mem _ (List.mem_append_right _ hV))⟩

theorem Grove.deeper {S : ℕ → Prop} {Pl : ℕ → Placed} {δ δ' c : ℕ} (h : Grove S Pl δ c d e) (hd : δ ≤ δ') : Grove S Pl δ' c d e := ⟨h.inside, fun t q => (h.depth t q).trans_le hd, h.disjoint, h.few, h.room⟩

/-- The tree of one unit, by the names of the group. -/
theorem grove_unit {n κ φ ρ : ℕ} (k : KeyOk n P d e) (r : P.G.I.d = d ∧ P.G.I.e = e) (h : (upOf A P t).view.Good W P.G.I τ D ω κ φ ρ fin (domOf P.G) [] P.G.i₀) :
    ∃ Pl : ℕ → Placed, Grove (fun j => ∃ σ, (upOf A P t).look j σ) Pl ω ω d e ∧ ∀ j σ, (upOf A P t).look j σ → (Pl j).toTerm = σ.box := by
  obtain ⟨Pl, g, bx⟩ := grove_view h
  rw [r.1, r.2] at g
  have tr : ∀ {j σ}, (upOf A P t).look j σ → ((upOf A P t).view.term (j / 4 / (n + 1))).val = some σ := fun {j σ} w => ((unit_look k j σ).1 w).2.2
  have back : ∀ {j σ}, (upOf A P t).look j σ → j = (upOf A P t).name (j / 4 / (n + 1)) := fun {j σ} w => by
    obtain ⟨k1, k2, k3, k4⟩ := k.le (A := A) (τ := t)
    obtain ⟨i, rfl, _⟩ := w
    congr 1
    have o := (name_parts (n := n) (c := decide (P.kind = .cross)) (s := (upOf A P t).sus) (i := i) k1).2.2.2
    unfold UPart.name; rw [k2, k3, k4]; exact o.symm
  refine ⟨fun j => Pl (j / 4 / (n + 1)), ⟨fun j ⟨σ, w⟩ => g.inside _ ⟨σ, tr w⟩, fun j ⟨σ, w⟩ => g.depth _ ⟨σ, tr w⟩, fun s t' ⟨σ, w⟩ ⟨σ', w'⟩ => g.disjoint _ _ ⟨σ, tr w⟩ ⟨σ', tr w'⟩, fun s ⟨σ, w⟩ l nd hl => ?_, fun j ⟨σ, w⟩ => g.room _ ⟨σ, tr w⟩⟩, fun j σ w => bx _ σ (tr w)⟩
  have := g.few _ ⟨σ, tr w⟩ (l.map fun j => j / 4 / (n + 1)) (List.Nodup.map_on (fun x hx y hy q => ?_) nd) fun i hi => ?_
  · rwa [List.length_map] at this
  · obtain ⟨_, wx⟩ := (hl x hx).1; obtain ⟨_, wy⟩ := (hl y hy).1
    rw [back wx, back wy, q]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    obtain ⟨⟨σ', w'⟩, q⟩ := hl j hj
    exact ⟨⟨σ', tr w'⟩, q⟩

/-- **All terms of the group.** -/
theorem forest (hG : Real W G) {κ φ ρ : ℕ} : ∀ {T : Tree} (f : ℕ) {d e : ℤ}, T.Ok u W G τ D fin d e → e - d < 2 ^ f → Offers A W t τ D ω κ φ ρ fin T →
    ∃ Pl : ℕ → Placed, Grove (fun j => ∃ σ, (upT A t T).look j σ) Pl ((f + 1) * ω) ω d e ∧ ∀ j σ, (upT A t T).look j σ → (Pl j).toTerm = σ.box
  | .leaf P, f, d, e, h, hf, H => by
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).1 h
    obtain ⟨Pl, g, bx⟩ := grove_unit k h.1 H.leaf
    exact ⟨Pl, g.deeper (Nat.le_mul_of_pos_left _ (by omega)), bx⟩
  | .cross P lo hi, f, d, e, h, hf, H => by
    classical
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).2 h
    obtain ⟨r, ft, x, y, a, a'⟩ := h
    obtain ⟨H0, H1, H2⟩ := H.cross
    have y1 := y.1
    cases f with
    | zero => simp at hf; omega
    | succ f =>
    have two : (2 : ℤ) ^ (f + 1) = 2 * 2 ^ f := by ring
    rw [two] at hf
    obtain ⟨P₀, g₀, b₀⟩ := grove_unit k r H0
    obtain ⟨P₁, g₁, b₁⟩ := forest hG f a (by omega) H1
    obtain ⟨P₂, g₂, b₂⟩ := forest hG f a' (by omega) H2
    have ap := fun j => reg_apart (n := W.n) (h := P.key) (d := d) (e := e) (j := j)
    rw [k.cross hk] at ap
    have rU : ∀ {j σ}, (upOf A P t).look j σ → One W.n true P.key j := fun {j σ} w => by have := ((unit_look k j σ).1 w).1; simpa [hk] using this
    have rl := fun j σ => look_reg (A := A) (t := t) hG a j σ
    have rh := fun j σ => look_reg (A := A) (t := t) hG a' j σ
    let up : Placed → Placed := fun p => { p with d := ω + p.d }
    let Pl : ℕ → Placed := fun j => if One W.n true P.key j then P₀ j else if Reg W.n d ((d + e + 1) / 2 - 1) j then up (P₁ j) else up (P₂ j)
    have e0 : ∀ {j σ}, (upOf A P t).look j σ → Pl j = P₀ j := fun w => if_pos (rU w)
    have e1 : ∀ {j σ}, (upT A t lo).look j σ → Pl j = up (P₁ j) := fun {j σ} w => by
      show (if _ then _ else _) = _
      rw [ite_eq_right (fun q => (ap j).1 q (rl j σ w)), ite_eq_left (rl j σ w)]
    have e2 : ∀ {j σ}, (upT A t hi).look j σ → Pl j = up (P₂ j) := fun {j σ} w => by
      show (if _ then _ else _) = _
      rw [ite_eq_right (fun q => (ap j).2.1 q (rh j σ w)), ite_eq_right (fun q => (ap j).2.2 q (rh j σ w))]
    refine ⟨Pl, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro j ⟨σ, w | w | w⟩
      · rw [e0 w]; exact g₀.inside j ⟨σ, w⟩
      · rw [e1 w]; exact g₁.inside j ⟨σ, w⟩
      · rw [e2 w]; exact g₂.inside j ⟨σ, w⟩
    · have mul : (f + 1 + 1) * ω = ω + (f + 1) * ω := by ring
      rintro j ⟨σ, w | w | w⟩
      · rw [e0 w]; have := g₀.depth j ⟨σ, w⟩; omega
      · rw [e1 w]; have := g₁.depth j ⟨σ, w⟩; show ω + _ < _; omega
      · rw [e2 w]; have := g₂.depth j ⟨σ, w⟩; show ω + _ < _; omega
    · rintro i j ⟨σ, w | w | w⟩ ⟨σ', w' | w' | w'⟩ q
      · rw [e0 w, e0 w'] at q ⊢; exact g₀.disjoint i j ⟨σ, w⟩ ⟨σ', w'⟩ q
      · rw [e0 w, e1 w'] at q; have := g₀.depth i ⟨σ, w⟩; exact absurd q (by show ¬ _ = ω + _; omega)
      · rw [e0 w, e2 w'] at q; have := g₀.depth i ⟨σ, w⟩; exact absurd q (by show ¬ _ = ω + _; omega)
      · rw [e1 w, e0 w'] at q; have := g₀.depth j ⟨σ', w'⟩; exact absurd q (by show ¬ ω + _ = _; omega)
      · rw [e1 w, e1 w'] at q ⊢; exact g₁.disjoint i j ⟨σ, w⟩ ⟨σ', w'⟩ (Nat.add_left_cancel q)
      · rw [e1 w, e2 w']; have := g₁.room i ⟨σ, w⟩; have := g₂.room j ⟨σ', w'⟩; right; left; show (P₁ i).n₁ < (P₂ j).n₀; omega
      · rw [e2 w, e0 w'] at q; have := g₀.depth j ⟨σ', w'⟩; exact absurd q (by show ¬ ω + _ = _; omega)
      · rw [e2 w, e1 w']; have := g₂.room i ⟨σ, w⟩; have := g₁.room j ⟨σ', w'⟩; right; right; show (P₁ j).n₁ < (P₂ i).n₀; omega
      · rw [e2 w, e2 w'] at q ⊢; exact g₂.disjoint i j ⟨σ, w⟩ ⟨σ', w'⟩ (Nat.add_left_cancel q)
    · rintro i ⟨σ, w | w | w⟩ l nd hl
      · refine g₀.few i ⟨σ, w⟩ l nd fun j hj => ?_
        obtain ⟨⟨σ', w'⟩, q1, q2⟩ := hl j hj
        have dp := g₀.depth i ⟨σ, w⟩
        rcases w' with w' | w' | w'
        · rw [e0 w, e0 w'] at q1 q2; exact ⟨⟨σ', w'⟩, q1, q2⟩
        · rw [e0 w, e1 w'] at q1; exact absurd q1 (by show ¬ ω + _ = _; omega)
        · rw [e0 w, e2 w'] at q1; exact absurd q1 (by show ¬ ω + _ = _; omega)
      · refine g₁.few i ⟨σ, w⟩ l nd fun j hj => ?_
        obtain ⟨⟨σ', w'⟩, q1, q2⟩ := hl j hj
        have rm := g₁.room i ⟨σ, w⟩
        rcases w' with w' | w' | w'
        · rw [e1 w, e0 w'] at q1; have := g₀.depth j ⟨σ', w'⟩; exact absurd q1 (by show ¬ _ = ω + _; omega)
        · rw [e1 w, e1 w'] at q1 q2; exact ⟨⟨σ', w'⟩, Nat.add_left_cancel q1, q2⟩
        · rw [e1 w, e2 w'] at q2; have := g₂.room j ⟨σ', w'⟩; exact absurd q2 (by show ¬ (P₂ j).n₀ = (P₁ i).n₀; omega)
      · refine g₂.few i ⟨σ, w⟩ l nd fun j hj => ?_
        obtain ⟨⟨σ', w'⟩, q1, q2⟩ := hl j hj
        have rm := g₂.room i ⟨σ, w⟩
        rcases w' with w' | w' | w'
        · rw [e2 w, e0 w'] at q1; have := g₀.depth j ⟨σ', w'⟩; exact absurd q1 (by show ¬ _ = ω + _; omega)
        · rw [e2 w, e1 w'] at q2; have := g₁.room j ⟨σ', w'⟩; exact absurd q2 (by show ¬ (P₁ j).n₀ = (P₂ i).n₀; omega)
        · rw [e2 w, e2 w'] at q1 q2; exact ⟨⟨σ', w'⟩, Nat.add_left_cancel q1, q2⟩
    · rintro j ⟨σ, w | w | w⟩
      · rw [e0 w]; have := g₀.room j ⟨σ, w⟩; omega
      · rw [e1 w]; have := g₁.room j ⟨σ, w⟩; show d ≤ (P₁ j).n₀ ∧ (P₁ j).n₀ ≤ (P₁ j).n₁ ∧ (P₁ j).n₁ ≤ e; omega
      · rw [e2 w]; have := g₂.room j ⟨σ, w⟩; show d ≤ (P₂ j).n₀ ∧ (P₂ j).n₀ ≤ (P₂ j).n₁ ∧ (P₂ j).n₁ ≤ e; omega
    · rintro j σ (w | w | w)
      · rw [e0 w]; exact b₀ j σ w
      · rw [e1 w]; exact b₁ j σ w
      · rw [e2 w]; exact b₂ j σ w

end RangeLIS.Short.Clock
