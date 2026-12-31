import RangeLIS.Short.GroupAskTerm

/-!
# Short proof: lem:charge, the sum of the prices of the terms

**Paper:** `lem:charge`: "the sum of `k_t` over all terms whose ends are asked is `≲ k`".

`sum_prices`: the terms of a group with a price for each term that has one of the asked ends.  The patches of the family give `6ω²k`, the events of the group `ω² k_f`; the flags and the prices of the helpers are paid by the events of the group alone.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box Ordered)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

/-- A question with one end as a box. -/
def ptBox (q : Quest) : Box := ⟨q.i, q.i, q.z₁, q.z₁⟩

theorem hull_names {qs : List Quest} {t : Term} {a b : ℤ} (h : Hull qs t a b) : NameHull (qs.map ptBox) t a b := by
  obtain ⟨⟨q, h1, h2, h3⟩, ⟨q', h1', h2', h3'⟩, h4⟩ := h
  refine ⟨⟨ptBox q, List.mem_map_of_mem h1, h2, h3⟩, ⟨ptBox q', List.mem_map_of_mem h1', h2', h3'⟩, fun c hc hs => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
  exact h4 r hr ⟨hs.1, hs.2⟩

theorem ordered_quests {qs : List Quest} (o : qs.Pairwise Quest.Before) (one : ∀ q ∈ qs, q.z₁ = q.z₂) : Ordered (qs.map ptBox) :=
  List.pairwise_map.2 (o.imp_of_mem fun {q q'} hq _ h => ⟨h.1, (one q hq).le.trans h.2.1⟩)

/-- The events of a group are among those of the calculation. -/
theorem evts_le (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) : C.evts W u D f ≤ (C.I.own W u D).length := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  show ((C.slab C.I (g + 1)).own W u D).length ≤ _
  unfold Place.own
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  refine List.countP_mono_left fun v _ hv => ?_
  have c0 := cuts_mono A 0 (g + 1 - 1) (by omega) (by omega)
  have c2 := cuts_mono A (g + 1) C.t hf.2 le_rfl
  have e := A.calc_.cuts.2.1
  have hv : v.InBox (C.cut (g + 1 - 1)) (C.cut (g + 1)) C.I.d C.I.e := of_decide_eq_true hv
  refine decide_eq_true (?_ : v.InBox C.I.a C.I.b C.I.d C.I.e)
  unfold PaperText.Below.Ev.InBox at hv ⊢
  omega

open Classical in
/-- **The sum over all asked terms.** -/
theorem sum_prices (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {Pt : ℕ → ℤ → ℤ → Prop} (H : Chain C W u D f Pt) {bs : List Box} (o : Ordered bs) (ne : ∀ b ∈ bs, b.r₁ ≤ b.r₂ ∧ b.c₁ ≤ b.c₂)
    {ι : Type} [Fintype ι] {P : ι → Placed} (T : Tree P ω ω) {lo hi : ι → ℤ} (w : ℕ) :
    ∑ t ∈ Finset.univ.filter (fun t => NameHull bs (P t).toTerm (lo t) (hi t)), termPrice w ω κ cφ cρ (nFam (3 * (C.I.own W u D).length) Pt (P t).toTerm (lo t) (hi t)) (seen W (C.slab C.I f) u D (P t).X₀ (P t).C₁) ≤
      bigP w ω * (ω * κ * (7 * (ω * ω) * (C.I.own W u D).length + cφ * (ω * ω * C.evts W u D f)) + cρ * (ω * ω * C.evts W u D f)) := by
  obtain ⟨M, hM, -, -⟩ := H
  have few := fun v => con_few (C := C) (W := W) (u := u) (D := D) (f := f) T v
  have c1 := lem_charge T o ne (lo := lo) (hi := hi) (A := Pt) (m := 3 * (C.I.own W u D).length) (fun j hj => hM.boxed hj) (con := fun v t => con C W u D f (P t) v) few
  have c2 := lem_charge T o ne (lo := lo) (hi := hi) (A := Pt) (m := 0) (fun j hj => absurd hj (Nat.not_lt_zero j)) (con := fun v t => con C W u D f (P t) v) few
  unfold charge at c1 c2
  simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.add_zero, Nat.mul_zero] at c2
  have cs : ∀ t, (Finset.univ.filter fun v => con C W u D f (P t) v).card = seen W (C.slab C.I f) u D (P t).X₀ (P t).C₁ := fun t => by
    rw [← con_card hf.1]
  simp only [cs] at c1 c2
  rw [Finset.sum_add_distrib] at c1
  unfold termPrice
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  set S := ∑ t ∈ Finset.univ.filter (fun t => NameHull bs (P t).toTerm (lo t) (hi t)), seen W (C.slab C.I f) u D (P t).X₀ (P t).C₁
  have k := Nat.mul_le_mul_left (ω * ω) (evts_le A hf)
  have nf : ∑ t ∈ Finset.univ.filter (fun t => NameHull bs (P t).toTerm (lo t) (hi t)), nFam (3 * (C.I.own W u D).length) Pt (P t).toTerm (lo t) (hi t) + S ≤ 7 * (ω * ω) * (C.I.own W u D).length := by
    have e : ω * ω * C.evts W u D f + 2 * ω * ω * (3 * (C.I.own W u D).length) = ω * ω * C.evts W u D f + 6 * (ω * ω * (C.I.own W u D).length) := by ring
    have e' : 7 * (ω * ω) * (C.I.own W u D).length = 7 * (ω * ω * (C.I.own W u D).length) := by ring
    unfold nFam
    rw [e'] ; rw [e] at c1
    omega
  gcongr

end

end RangeLIS.Short.Grp
