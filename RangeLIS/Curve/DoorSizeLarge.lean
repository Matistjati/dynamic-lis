import RangeLIS.Curve.DoorSizeKid

/-!
# The size of the stored numbers, part 21: a group with its large cells

**Paper:** `sec:formal`, "The size of the numbers".

* `named_le`: names at an earlier clock reading.
* `large_from`: **a cell of the state that is not of a small triangle is the life of a cell of the cut** of a large crossing, with the facts that `CellOk` uses (`Living`, `CellFacts`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (composeMake theTools theStep smallOk)

/-- The names are right at every earlier clock reading. -/
theorem named_le {S K : ℕ} {mk : ℕ → List Gen} {plans : ℕ → List Ind.Plan} {m t : ℕ} (h : Comp.Named S K mk plans m) (ht : t ≤ m) : Comp.Named S K mk plans t := by
  obtain ⟨L, hsub⟩ : ∃ L, (List.range (m + 1)).flatMap mk = (List.range (t + 1)).flatMap mk ++ L := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show t + k + 1 = (t + 1) + k by omega, List.range_add, List.flatMap_append]; exact ⟨_, rfl⟩
  have pre : ∀ {α : Type} (f : α → ℕ) (X Y : List α), (X ++ Y).map f = List.range (X ++ Y).length → X.map f = List.range X.length := fun f X Y e => by
    have := congrArg (List.take X.length) e
    rw [List.map_append, List.take_left' (List.length_map ..), List.take_range, List.length_append, min_eq_left (Nat.le_add_right _ _)] at this
    exact this
  refine ⟨fun s hs => h.fits s (hs.trans ht), ?_, ?_⟩
  · have a := h.names; rw [hsub] at a; exact pre _ _ _ a
  · have a := h.terms; rw [hsub, List.flatMap_append] at a; exact pre _ _ _ a

section
variable {T : Tools} {A A' : Maker} {W : Truth} {N : Ind.Num} {B K K₂ k D : ℕ} {r : Script (composeMake T B N A A')} {Y : Spec (composeMake T B N A A')} {S κ₀ b : ℕ}

/-- **Where a large cell comes from.** -/
theorem large_from (hr : r.Right Y W S κ₀) (hW : W.Ok B) (hF : Comp.Fresh T A A' W r.I N r.now K) (hC : Comp.Cells T W r.I N r.now) (hK : Comp.Known T W r.I N r.now r.Z (Comp.mkOf W r) K K₂ (Comp.meaning W r).G)
    (hk : r.Upto k D) {c : Comp.Cell T A A'} (hc : c ∈ (r.play W.seed k).cells.toList) (hs : ∀ x, c ≠ Comp.smallCell x) :
    ∃ (g : Gen) (q : Plot) (hi : Bool) (v : ℕ) (shut : Bool), Comp.Living W r.I N (Comp.meaning W r) g q D v shut ∧ ¬ g.dom.Small ∧ Comp.CellFacts W r.I N q.dom q.p q.D hi ∧ q.fx = ⟨N, W.seed, bits W.n, r.I⟩ ∧
      c = if hi then .inl (.inr ((T.high A).at W r.I q v shut).val) else .inr (.inr ((T.low A').at W r.I q v shut).val) := by
  have hnow := hr.span.1
  obtain ⟨-, hD, hn⟩ := hk.le
  have hm : r.I.loc W D ≤ r.I.loc W r.now := Ind.Place.loc_mono hD hn
  obtain ⟨H, t⟩ := Comp.track_run hr hF hK.logs k hk.le.1
  rw [Comp.upto_clock hr hk] at t
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hc
  have ec : (r.play W.seed k).cells[i]? = some c := by rw [← Array.getElem?_toList, List.getElem?_eq_getElem hi, e]
  have F : ((Comp.bases (r.play W.seed k)).flatMap fun b => b.g.terms).map Term.name = List.range (r.play W.seed k).cells.size := t.flat
  have hi' : i ∈ List.range (r.play W.seed k).cells.size := List.mem_range.2 (by rwa [Array.length_toList] at hi)
  rw [← F] at hi'
  obtain ⟨C, hC', eC⟩ := List.mem_map.1 hi'
  obtain ⟨β, hβ, hC'⟩ := List.mem_flatMap.1 hC'
  have g0 : β.g ∈ (List.range (r.I.loc W D + 1)).flatMap (Comp.mkOf W r) := by rw [← t.all]; exact List.mem_map_of_mem hβ
  obtain ⟨s, hs', g1⟩ := List.mem_flatMap.1 g0
  have hs' : s ≤ r.I.loc W D := by have := List.mem_range.1 hs'; omega
  have g2 := ((hK.logs.new s (hs'.trans hm) (named_le hK.named (hs'.trans hm)) β.g).2 g1).1
  have g3 : β.g ∈ (Comp.meaning W r).G.V s := by rw [← hK.V hnow (hs'.trans hm) le_rfl]; exact g2
  obtain ⟨P, u, v, shut, G⟩ := Comp.gen_at hr hW hF hC hK hk hs' g3
  obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hC'
  have ej : β.g.terms[j]? = some C := by rw [List.getElem?_eq_getElem hj, ej]
  by_cases sm : P.dom.Small
  · obtain ⟨-, -, h⟩ := G.small sm
    obtain ⟨x, -, h⟩ := h j C ej
    rw [eC, ec] at h
    exact absurd (Option.some.inj h) (hs x)
  · obtain ⟨-, h⟩ := G.large sm
    obtain ⟨x, x1, -, x3, x4, x5⟩ := h j C ej
    rw [eC, ec] at x5
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? x1)
    exact ⟨β.g, _, y.2.1, v, shut, x4, by rw [G.dom]; exact sm, x3, rfl, Option.some.inj x5⟩

end

end RangeLIS.Curve.Size
