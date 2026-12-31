import RangeLIS.Curve.DoorLives
import RangeLIS.Curve.EQuick

/-!
# E2: the small tool keeps the terms of `quadAt`

**Paper:** `lem:pick`.

| text | here |
|---|---|
| "after every life the high terms are the cells and selectors of the program for paper 2" (`Keeps`, DoorNear.lean) | `tool_keeps`, from `life_is` (DoorLives.lean) |
| for the programs of paper 2 | `inner_keeps` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps
open WaveLIS (Point)
open RangeLIS.BelowHalf.Piece (Keep)
open DynLIS.CubeOuter (Price)
open RangeLIS.Curve.Few (quadAt)
open Ind (Plot Truth Place Told Holds₂ Keeps)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS R : Price}

theorem terms_nodup {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ last : ℕ} (hG : Given q Z act s₀ last) : (terms q (Z s₀)).Nodup :=
  List.Nodup.of_map BelowHalf.Entry.id (by rw [show (terms q (Z s₀)).map BelowHalf.Entry.id = _ from (tree_facts hG).ids]; exact List.nodup_range')

/-- **`Keeps` for `smallTool K`**, for every kit whose programs are right. -/
theorem tool_keeps (hK : Quick K V PL PS) (hR : Few.Right K R 3) : Keeps (smallTool K) (toolNears K) := by
  intro W I N p v shut Z act hf hs hT i h hh
  have hG : Given (siteAt p) Z act p.D v := hT.given
  have hi : p.D + (v - p.D) = v := Nat.add_sub_cancel' hG.story.span
  have hA : Acts W (I.sub p.dom p.D) act p.D v := fun t h1 h2 => hT.acts t h1 h2
  have L := life_is (i := v - p.D) hK hR (I := I) hG hA rfl hT.start hi.le
  rw [hi] at L
  -- the terms of the birth
  have B := (st_start hK hG (p := p) rfl hT.start rfl).2.1
  obtain ⟨κ, X⟩ : ∃ κ, DoneIs κ (siteAt p) Z act p.D v shut (quadAt K (siteAt p) p.D (Z p.D) act (v - p.D)) ((smallTool K).at W I p v shut).val.2 := by
    cases shut
    · exact ⟨_, L.1.1⟩
    · exact ⟨_, L.2.1⟩
  have hl : i < (terms (siteAt p) (Z p.D)).length := by rw [← X.len]; exact (List.getElem?_eq_some_iff.1 hh).1
  have he := List.getElem_mem hl
  have hp := place_of hG he
  have hid : (terms (siteAt p) (Z p.D))[i].id = i := by
    have h1 := List.getElem?_eq_some_iff.1 hp.2
    exact (List.Nodup.getElem_inj_iff (terms_nodup hG)).1 h1.2
  obtain ⟨x, x1, x2, -⟩ := X.each _ he
  rw [hid] at x1
  obtain rfl : x = .inl h := Option.some.inj (x1.symm.trans hh)
  obtain ⟨y1, y2, y3, y4, -⟩ := x2
  have part := (quad_tab hK hG (i := v - p.D) hi.le).2.1
  have box := congrArg (·[i]?) B
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hl] at box
  rw [← hT.start]
  refine ⟨_, h.c, h.E, ?_, y2, box, y3, y4, ?_⟩
  · have mv : ∀ e ∈ terms (siteAt p) (Z p.D), e ∈ (quadAt K (siteAt p) p.D (Z p.D) act (v - p.D)).tri.part.entries := fun e h => by
      unfold terms at h
      rwa [← part] at h
    exact mv _ he
  · exact congrArg (fun q => (⟨q, h.c, h.E⟩ : Ind.Kept σl)) y1

/-- The same for any reading `U` of the tool with these numbers. -/
theorem keeps_any (hK : Quick K V PL PS) (hR : Few.Right K R 3) (U : Ind.Nears (smallTool K) K) (h1 : ∀ p, U.site p = siteAt p) (h2 : ∀ x : SmallHigh σs σl, U.kept x = ⟨x.q, x.c, x.E⟩) : Keeps (smallTool K) U := by
  intro W I N p v shut Z act hf hs hT i h hh
  rw [h1] at hT ⊢
  obtain ⟨e, c, E, a1, a2, a3, a4, a5, a6⟩ := tool_keeps hK hR W I N p v shut Z act hf hs hT i h hh
  exact ⟨e, c, E, a1, a2, a3, a4, a5, (h2 h).trans (a6.trans (by rw [h1]; rfl))⟩

/-- **`Keeps` for the small tool with the programs of paper 2.** -/
theorem inner_keeps (U : Ind.Nears (smallTool PaperText.Below.innerT) PaperText.Below.innerT) (h1 : ∀ p, U.site p = siteAt p) (h2 : ∀ x, U.kept x = ⟨x.q, x.c, x.E⟩) : Keeps (smallTool PaperText.Below.innerT) U := by
  obtain ⟨V, PL, PS, hK⟩ := quick_text
  obtain ⟨R, hR⟩ := Few.right_good hK
  exact keeps_any hK hR U h1 h2

end RangeLIS.Curve.Little
