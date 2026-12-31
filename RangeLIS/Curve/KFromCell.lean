import RangeLIS.Curve.KFromKit
import RangeLIS.Curve.KFromDates
import RangeLIS.Curve.DTail
import RangeLIS.Curve.IInduct

/-!
# The large cells of a generation, from `Lived`: the common part of `HighFrom` and `LowFrom`

**Paper:** `lem:high-step`, `lem:low-step`.

* `CellIs`: what the invariant gives for one cell `c` of a large generation, with the two rows of the table of D1.
* `Lived.cells`: every cell of a large generation, at every present date.
* `cells_from`: from a contract `CellOk` for one kind of cells: its claims for every term of this kind, and the dues `paid` and `ended` of the group.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {r : Script (composeMake T B N A A')} {S κ₀ k D s : ℕ} {g : Gen}

/-- **One cell `c` of the generation `g`** after `k` commands at the date `D`, under the term `C`. -/
structure CellIs (W : Truth) (r : Script (composeMake T B N A A')) (k D : ℕ) (g : Gen) (C : Term) (c : Bool × Plot) (v : ℕ) (shut : Bool) : Prop where
  dom : C.dom = c.2.dom
  size : (r.play W.seed k).fx.sd.n = W.n
  facts : CellFacts W r.I N c.2.dom c.2.p c.2.D c.1
  living : Living W r.I N (meaning W r) g c.2 D v shut
  cell : (r.play W.seed k).cells[C.name]? = some (if c.1 then .inl (.inr ((T.high A).at W r.I c.2 v shut).val) else .inr (.inr ((T.low A').at W r.I c.2 v shut).val))
  low : (meaning W r).low C = !c.1
  PC : (meaning W r).PC C = if c.1 then highPC N c.2.p else lowPC N c.2.p
  AC : (meaning W r).AC C = if c.1 then highAC N c.2.p else lowAC N c.2.p

theorem cell_hi {s : GroupSt T A A'} {C : Term} {b : Bool} {x : (T.high A).St} {y : (T.low A').St} (h : s.cells[C.name]? = some (if b then .inl (.inr x) else .inr (.inr y))) : (s.hi C).isSome = b := by
  unfold GroupSt.hi; rw [h]; cases b <;> rfl

theorem upto_all {Z : Spec (composeMake T B N A A')} (hr : r.Right Z W S κ₀) : r.Upto r.cs.length r.now :=
  ⟨⟨le_rfl, hr.span.1, le_rfl⟩, fun c hc => (hr.inside c (List.mem_of_mem_take hc)).2, fun c hc => by rw [List.drop_length] at hc; exact absurd hc List.not_mem_nil⟩

/-- **All cells of a large generation.**  The kind of a cell is read in the last state, where the meaning has it. -/
theorem Lived.cells {Z : Spec (composeMake T B N A A')} (L : Lived W r) (hr : r.Right Z W S κ₀) (hk : r.Upto k D) (hs : s ≤ r.I.loc W D) (hg : g ∈ (meaning W r).G.V s) (hS : ¬ g.dom.Small) :
    ∃ P u v shut, GenAt W r k D g P u v shut ∧ let L := plotsOf T ⟨N, W.seed, bits W.n, r.I⟩ P u
      L.length = g.terms.length ∧ (∀ c ∈ L, ∃ C ∈ g.terms, CellIs W r k D g C c v shut) ∧ ∀ C ∈ g.terms, ∃ c ∈ L, CellIs W r k D g C c v shut := by
  obtain ⟨P, u, v, shut, h⟩ := L.at_ k D hk s hs g hg
  obtain ⟨P', u', v', shut', h'⟩ := L.at_ _ _ (upto_all hr) s (hs.trans (Place.loc_mono hk.le.2.1 hk.le.2.2)) g hg
  obtain ⟨rfl, rfl⟩ : P = P' ∧ u = u' := by
    have := h.born.1.symm.trans h'.born.1
    exact Prod.mk.inj (Option.some.inj this)
  have hP : ¬ P.dom.Small := h.dom ▸ hS
  obtain ⟨e1, e2⟩ := h.large hP
  obtain ⟨-, e2'⟩ := h'.large hP
  have len : (plotsOf T ⟨N, W.seed, bits W.n, r.I⟩ P u).length = g.terms.length := by
    have := congrArg List.length e1; rw [List.length_map, List.length_map] at this; exact this.symm
  have key : ∀ (i : ℕ) (C : Term) (c : Bool × Plot), g.terms[i]? = some C → (plotsOf T ⟨N, W.seed, bits W.n, r.I⟩ P u)[i]? = some c → CellIs W r k D g C c v shut := fun i C c hC hc => by
    obtain ⟨c₁, a1, a2, a3, a4, a5⟩ := e2 i C hC
    obtain ⟨c₂, b1, -, -, -, b5⟩ := e2' i C hC
    obtain rfl := Option.some.inj (a1.symm.trans hc)
    obtain rfl := Option.some.inj (b1.symm.trans hc)
    have pl : c₂.2.p = P.p ∧ c₂.2.D = u := by
      unfold plotsOf at hc
      rw [List.getElem?_map] at hc
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hc
      exact ⟨rfl, rfl⟩
    have fin : ((final W r).hi C).isSome = c₂.1 := cell_hi b5
    have ow : genOf (meaning₀ W r).G C = g := L.own s g hg C (List.mem_of_getElem? hC)
    have p : held ((meaning₀ W r).recs g.birth) g.dom = c₂.2.p := a4.recs.1.symm
    refine ⟨a2, by rw [h.fx.1]; rfl, by rw [pl.1, pl.2]; exact a3, a4, a5, ?_, ?_, ?_⟩
    · show (!((final W r).hi C).isSome) = _; rw [fin]
    · show (if (genOf (meaning₀ W r).G C).dom.Small then 0 else if ((final W r).hi C).isSome then highPC N (held ((meaning₀ W r).recs (genOf (meaning₀ W r).G C).birth) (genOf (meaning₀ W r).G C).dom)
        else lowPC N (held ((meaning₀ W r).recs (genOf (meaning₀ W r).G C).birth) (genOf (meaning₀ W r).G C).dom)) = _
      rw [ow, if_neg hS, fin, p]
    · show (if (genOf (meaning₀ W r).G C).dom.Small then 0 else if ((final W r).hi C).isSome then highAC N (held ((meaning₀ W r).recs (genOf (meaning₀ W r).G C).birth) (genOf (meaning₀ W r).G C).dom)
        else lowAC N (held ((meaning₀ W r).recs (genOf (meaning₀ W r).G C).birth) (genOf (meaning₀ W r).G C).dom)) = _
      rw [ow, if_neg hS, fin, p]
  refine ⟨P, u, v, shut, h, len, fun c hc => ?_, fun C hC => ?_⟩
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem hc
    have hi' : i < g.terms.length := len ▸ hi
    exact ⟨g.terms[i], List.getElem_mem hi', key i _ _ (List.getElem?_eq_getElem hi') ((List.getElem?_eq_getElem hi).trans (congrArg some e))⟩
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem hC
    have hi' : i < (plotsOf T ⟨N, W.seed, bits W.n, r.I⟩ P u).length := len ▸ hi
    exact ⟨_, List.getElem_mem hi', key i _ _ ((List.getElem?_eq_getElem hi).trans (congrArg some e)) (List.getElem?_eq_getElem hi')⟩

/-- The costs of the cells of one kind, each at most `X`. -/
theorem lifeCost_le {P : Plan} {u v v' X : ℕ} {shut shut' b : Bool} (h : GenAt W r k D g P u v shut) (hS : ¬ g.dom.Small)
    (hX : ∀ c ∈ plotsOf T ⟨N, W.seed, bits W.n, r.I⟩ P u, c.1 = b → (if b then ((T.high A).at W r.I c.2 v' shut').cost else ((T.low A').at W r.I c.2 v' shut').cost) ≤ X) :
    lifeCost W r g b v' shut' ≤ (plotsOf T ⟨N, W.seed, bits W.n, r.I⟩ P u).length * X := by
  have hP : ¬ P.dom.Small := h.dom ▸ hS
  unfold lifeCost
  rw [h.born.1]
  simp only [if_neg hP, h.fx.2]
  refine (List.sum_le_card_nsmul _ X fun x hx => ?_).trans (by rw [List.length_map, smul_eq_mul])
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  by_cases e : c.1 = b
  · rw [if_pos e]; exact hX c hc e
  · rw [if_neg e]; exact Nat.zero_le _

/-- The numbers of the dues: `l ≤ K₁` cells, each with the constant `K₀`, and the factor 4 of the bill. -/
theorem dues_num {S p a K₀ K₁ K' l : ℕ} (hK : 16 * (K₁ * K₀) ≤ K') (hl : l ≤ K₁) : 4 * (l * (K₀ * (S + p) + K₀ * S * a)) ≤ K' * (S + p) + K' * S * a := by
  calc 4 * (l * (K₀ * (S + p) + K₀ * S * a)) ≤ 4 * (K₁ * (K₀ * (S + p) + K₀ * S * a)) := by gcongr
    _ = 4 * (K₁ * K₀) * (S + p + S * a) := by ring
    _ ≤ K' * (S + p + S * a) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- A larger power of the logarithm pays for `16 K` times the constant of a smaller one. -/
theorem _root_.RangeLIS.Curve.Ind.Big.split {b b' : ℕ} {p : Par} {st : Stage} {κ₀ K K' : ℕ} (h : Big B b p st κ₀ K K') (hb : b' + 4 ≤ b) : ∃ K₀, Big B b' p st κ₀ K K₀ ∧ Big B b' p st κ₀ K K' ∧ 16 * (K * K₀) ≤ K' ∧ 1 ≤ K' := by
  have hL := one_le_bits p.n
  have pw : ∀ x y : ℕ, x ≤ y → (2 * bits p.n) ^ x ≤ (2 * bits p.n) ^ y := fun x y => Nat.pow_le_pow_right (by omega)
  have hK : 1 ≤ K := (Nat.one_le_pow b _ (by omega)).trans (h.read.1.trans h.read.2)
  have l := pw b' b (by omega)
  have big : 16 * (K * ((2 * bits p.n) ^ b' * K ^ b')) ≤ K' := by
    refine le_trans ?_ h.up
    calc 16 * (K * ((2 * bits p.n) ^ b' * K ^ b')) = 2 ^ 4 * (2 * bits p.n) ^ b' * (K ^ b' * K) := by ring
      _ ≤ (2 * bits p.n) ^ 4 * (2 * bits p.n) ^ b' * (K ^ b' * K) := by gcongr; omega
      _ = (2 * bits p.n) ^ (b' + 4) * K ^ (b' + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul (pw _ _ hb) (Nat.pow_le_pow_right hK (by omega))
  have mk : ∀ X, (2 * bits p.n) ^ b' * K ^ b' ≤ X → Big B b' p st κ₀ K X := fun X hX => ⟨h.par.mono l, h.deep, h.place.mono l, ⟨l.trans h.read.1, h.read.2⟩, hX⟩
  exact ⟨_, mk _ le_rfl, mk _ (le_trans (by nlinarith [Nat.zero_le ((2 * bits p.n) ^ b' * K ^ b')]) big), big, (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hK)).trans_le h.up⟩

end RangeLIS.Curve.Ind.Comp
