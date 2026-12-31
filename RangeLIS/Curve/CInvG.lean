import RangeLIS.Curve.CInvF
import RangeLIS.Curve.IInduct
import RangeLIS.Curve.TMild

/-!
# The invariant, seventh part: a new region gets its terms

**Paper:** `thm:levels`.

`fresh_cut`: the terms of a region that `LogOk` names (`PlanOk`) are a `Gen.Cut`, `≲ 1 + p / S` many: from `CutOk` for a crossing, from `SmallOk` for a small triangle.  For the triangle the contract is used at the birth, with a meaning in which only this generation exists.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open Place (own_split own_self loc_add loc_birth date_spec)

variable {T : Tools} {A A' : Maker} {W : Truth} {I : Place} {N : Num} {B now s u : ℕ} {P : Plan}

theorem Dyad.within {d e l h : ℤ} (hd : Dyad d e l h) (hde : d ≤ e) : d ≤ l ∧ l ≤ h ∧ h ≤ e := by
  induction hd with
  | root => exact ⟨le_rfl, hde, le_rfl⟩
  | left _ hlt ih => have := half_bounds hlt; omega
  | right _ hlt ih => have := half_bounds hlt; omega

/-- What is known of the box of a new region. -/
theorem PlanOk.box (h : PlanOk W I N now s u P) (hI : I.Ok W) : (P.dom.Proper ∧ I.d ≤ P.dom.r₁ ∧ P.dom.c₂ ≤ I.e) ∧ (P.dom.Small → P.dom = tri P.dom.r₁ P.dom.c₂) ∧ (¬ P.dom.Small → P.dom.r₂ + 1 = P.dom.c₁) := by
  obtain ⟨l, h', hd, hlh, hP⟩ := h.node
  obtain ⟨a1, -, a3⟩ := hd.within hI.labels.2.1
  rcases hP with hP | ⟨hlt, hP⟩
  · rw [hP]
    refine ⟨⟨?_, a1, a3⟩, fun _ => rfl, fun hn => absurd rfl hn⟩
    unfold Box.Proper tri; dsimp only; omega
  · rw [hP]
    have := half_bounds hlt
    refine ⟨⟨?_, a1, a3⟩, fun hn => ?_, fun _ => rfl⟩
    · unfold Box.Proper cross; dsimp only; omega
    · unfold Box.Small cross at hn; dsimp only at hn; omega

/-- All heights are labels of the place. -/
theorem recs_labels (hI : I.Ok W) (t : ℕ) : (I.recs W now t).card ≤ W.n := by
  have sub : I.recs W now t ⊆ Finset.Ioc I.d I.e := fun y hy => by
    rw [Finset.mem_Ioc]
    unfold Place.recs at hy
    rcases Finset.mem_union.1 hy with h | h
    · obtain ⟨c, c1, rfl⟩ := Finset.mem_image.1 h
      exact (Finset.mem_filter.1 c1).2.2
    · obtain ⟨v, v1, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      have := of_decide_eq_true (List.mem_filter.1 (List.mem_of_mem_take v1)).2
      exact ⟨this.2.2.1, this.2.2.2⟩
  refine (Finset.card_le_card sub).trans ?_
  rw [Int.card_Ioc]
  have := hI.labels
  omega

theorem PlanOk.pts_len (h : PlanOk W I N now s u P) (hW : W.Ok B) (hI : I.Ok W) (hu : I.D₀ ≤ u ∧ u ≤ now ∧ I.loc W u = s) : P.pts.length ≤ P.p := by
  have := pts_le hW hu.1 hu.2.1 ⟨(h.box hI).1.2.1, (h.box hI).1.2.2⟩ h.list
  rw [hu.2.2] at this
  rw [h.recs]; exact this

theorem bigLess {B b b' : ℕ} {p : Par} {st : Stage} {κ₀ K K' : ℕ} (h : Big B b p st κ₀ K K') (hb : b' ≤ b) : Big B b' p st κ₀ K K' := by
  have hL := one_le_bits p.n
  have le : (2 * bits p.n) ^ b' ≤ (2 * bits p.n) ^ b := Nat.pow_le_pow_right (by omega) hb
  have hK : 1 ≤ K := (Nat.one_le_pow _ _ (by omega)).trans (h.read.1.trans h.read.2)
  exact ⟨h.par.mono le, h.deep, h.place.mono le, ⟨le.trans h.read.1, h.read.2⟩, (Nat.mul_le_mul le (Nat.pow_le_pow_right hK hb)).trans h.up⟩

/-- The meaning in which only `g` exists, with the records `R`. -/
def alone (I : Place) (g : Gen) (R : Finset ℤ) : Meaning := ⟨⟨I.d, I.e, fun _ => I.d, fun _ => [g], fun _ _ _ => 0⟩, fun _ => R, fun _ => 0, fun _ => 0, fun _ => false, fun _ _ _ _ => True⟩

/-- A small triangle at its birth. -/
theorem living_alone (h : PlanOk W I N now s u P) (hW : W.Ok B) (hI : I.Ok W) (hu : I.D₀ ≤ u ∧ u ≤ now ∧ I.loc W u = s) (hn : now ≤ W.es.length) (hd : I.date W s = u) (hs : P.dom.Small) {g : Gen} (g1 : g.dom = P.dom) (g2 : g.birth = s) :
    Living W I N (alone I g (I.recs W now s)) g (plotOf ⟨N, W.seed, bits W.n, I⟩ P u) u u false := by
  have bx := h.box hI
  have rc : P.p = held (I.recs W now s) g.dom := by rw [g1]; exact h.recs
  refine ⟨hI, rfl, ⟨⟨hu.1, le_rfl⟩, le_rfl, hu.2.1.trans hn⟩, by rw [g2]; exact hd, ?_, ⟨List.mem_singleton.2 rfl, rfl⟩, bx.1, by rw [g1]; exact ⟨le_rfl, le_rfl⟩, ⟨rc, ?_⟩, ⟨h.list.1, h.list.2, h.pts_len hW hI hu⟩, ?_, rc.le⟩
  · unfold Place.until_; rw [if_pos]; exact List.mem_singleton.2 rfl
  · show P.p ≤ _
    rw [rc]
    have := recs_card (W := W) (I := I) hu.1 hu.2.1
    rw [hu.2.2] at this
    exact (held_le_card _ _).trans this
  · rw [if_pos (by rw [g1]; exact hs)]
    have z := h.size
    rw [if_pos hs] at z
    refine ⟨z, ?_⟩
    show ((I.sub P.dom u).own W u u).length * _ ≤ _
    rw [own_self, List.length_nil, Nat.zero_mul]; exact Nat.zero_le _

/-- **The terms of a new region.** -/
theorem fresh_cut (hc : CutOk B T.cut) (hs : SmallOk B T.small) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K' : ℕ) (W : Truth) (I : Place) (now s u : ℕ) (P : Plan) (g : Gen),
    Big B b p st κ₀ K K' → W.Ok B → W.n = p.n → I.Ok W → now ≤ W.es.length → (I.D₀ ≤ u ∧ u ≤ now ∧ I.loc W u = s) → I.date W s = u → PlanOk W I st.N now s u P →
    (g.dom = P.dom ∧ g.birth = s) →
    (g.terms.map Term.dom = if P.dom.Small then (T.small.build (plotOf ⟨st.N, W.seed, bits W.n, I⟩ P u)).val.2.map Prod.fst else (plotsOf T ⟨st.N, W.seed, bits W.n, I⟩ P u).map fun c => c.2.dom) → g.Cut K' ∧ g.terms.length * st.N.S ≤ K' * (st.N.S + P.p) := by
  obtain ⟨b₁, h₁⟩ := hc; obtain ⟨b₂, h₂⟩ := hs
  refine ⟨b₁ + b₂, fun p st κ₀ K K' W I now s u P g hB hW hn hI hnow hu hd h ⟨g1, g2⟩ gt => ?_⟩
  have bx := h.box hI
  have pl := h.pts_len hW hI hu
  by_cases sm : P.dom.Small
  · rw [if_pos sm] at gt
    obtain ⟨a1, a2, a3, -⟩ := h₂ p st κ₀ K K' W I _ g _ u u false (bigLess hB (Nat.le_add_left _ _)) hW hn (living_alone h hW hI hu hnow hd sm g1 g2) (by rw [g1]; exact sm) g1 (bx.2.1 sm) (fun C _ => ⟨rfl, rfl⟩)
    refine ⟨(a1 gt).1, le_trans (Nat.mul_le_mul_right _ ?_) a3⟩
    have e : g.terms.length = (T.small.at W I (plotOf ⟨st.N, W.seed, bits W.n, I⟩ P u) u false).val.2.length := by rw [a2, ← List.length_map (f := Term.dom), gt, List.length_map]
    rw [e]
    have : ∀ L : List (T.small.High ⊕ T.small.Flat), ∀ f : (T.small.High ⊕ T.small.Flat) → ℕ, L.length ≤ (L.map fun c => 1 + f c).sum := fun L f => by
      induction L with
      | nil => exact le_rfl
      | cons c L ih => rw [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact this _ _
  · rw [if_neg sm] at gt
    have z := h.size
    rw [if_neg sm] at z
    have np : P.p ≤ 2 * W.n := by rw [h.recs]; exact ((held_le_card _ _).trans (recs_labels hI s)).trans (by omega)
    obtain ⟨⟨a1, a2, -⟩, -, -⟩ := h₁ p st κ₀ K K' W I (plotOf ⟨st.N, W.seed, bits W.n, I⟩ P u) (bigLess hB (Nat.le_add_right _ _)) hW hn hI rfl sm bx.1.1 (bx.2.2 sm) bx.1.2.1 bx.1.2.2 (hu.2.1.trans hnow) z np h.list pl
    have e : (plotsOf T ⟨st.N, W.seed, bits W.n, I⟩ P u).map (fun c => c.2.dom) = (T.cut (plotOf ⟨st.N, W.seed, bits W.n, I⟩ P u)).val.map Prod.fst := by unfold plotsOf; rw [List.map_map]; rfl
    refine ⟨a1 g g1 (gt.trans e), ?_⟩
    have l : g.terms.length = (T.cut (plotOf ⟨st.N, W.seed, bits W.n, I⟩ P u)).val.length := by rw [← List.length_map (f := Term.dom), gt, e, List.length_map]
    rw [l]
    exact Nat.mul_le_mul a2 (Nat.le_add_right _ _)

end RangeLIS.Curve.Ind.Comp
