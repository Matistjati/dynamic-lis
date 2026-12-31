import RangeLIS.PaperText.KStage
import RangeLIS.BelowHalf.PieceLayer

/-!
# The small piece of the text: the values of a layer

"The first has the rows `s` and the pivots as columns. Its maxima are the weights of the second."  `layer_valueT`: the second live maximum has the best offers of the layer; `layer_endsT`: with the least and the greatest best row (`lem:winners`).
The offers themselves (`Way`, `Bids`, `honest`, `sure`) are in the library and do not speak of live maxima.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece
open RangeLIS.Steps WaveLIS RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel
open RangeLIS.BelowHalf.Ord (PMat IsProd gridMat)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Wins Edit Honest Sure)

variable {σs σl : Type} {K : Piece.Inner σs σl} {q : Spot} {I : Ink} {W : Inputs} {t : Term} {Z : List Point} {ps : Array Point} {i z x p : ℤ}

/-! ### Offers -/

variable {Ls : Array (Option LayerSt)} {Ms : List (List Point)}

/-! ### The cells of a layer have the best offers -/

variable {G₀ : TermGeo σs σl} {Q k : ℕ} {L : LayerSt} {b U V : ℤ → ℤ} {C : CellT × CellT}

/-- The ends that the layer has for the input. -/
theorem layer_colT (hr : RowsAt K q I t G₀ k L Z) (H : LayerAtT K q I W t G₀ Q Z i b k L C U V) : C.2.x0 ≤ x ∧ x ≤ t.w ↔ ∃ z w, Way q W t Z L.ps i z x w := by
  have e : C.2.x0 ≤ x ∧ x ≤ t.w ↔ C.2.x0 ≤ x ∧ x ≤ (ctxB K q I t G₀ k L).B.x1 := Iff.rfl
  rw [e, ← H.2.col_iff, H.2.col hr.2]
  constructor
  · rintro ⟨p, ⟨z, h1, h2⟩, h3⟩; exact ⟨z, _, p, ⟨h1, h2⟩, h3, rfl⟩
  · rintro ⟨z, _, p, ⟨h1, h2⟩, h3, -⟩; exact ⟨p, ⟨z, h1, h2⟩, h3⟩

/-- **The value of the layer.** -/
theorem layer_valueT (hr : RowsAt K q I t G₀ k L Z) (H : LayerAtT K q I W t G₀ Q Z i b k L C U V) (hx : C.2.x0 ≤ x ∧ x ≤ t.w) :
    IsGreatest {v | ∃ z w, Way q W t Z L.ps i z x w ∧ v = b z + w} (V x) := by
  have col := H.2.col_iff.2 hx
  have h := Meet.two_stage H.1.shape_good H.1.top H.2.top (fun p hp => (H.1.col hr.1).2 ((H.2.1 p).2 ⟨hp.1, Int.lt_add_one_iff.1 hp.2⟩).1) col
  constructor
  · obtain ⟨z, p, f, g, e⟩ := h.1
    exact ⟨z, _, ⟨p, (H.1.feas hr.1).1 f, ((H.2.feas hr.2).1 g).2, rfl⟩, by rw [e]; ring⟩
  · rintro _ ⟨z, _, ⟨p, f, g, rfl⟩, rfl⟩
    exact h.2 ⟨z, p, (H.1.feas hr.1).2 f, (H.2.feas hr.2).2 ⟨⟨z, f⟩, g⟩, by ring⟩

/-- **With the extreme rows**: `p`, `p'` the extreme best pivots, `z` the first best row of `p`, `z'` the last one of `p'`. -/
theorem layer_endsT (hr : RowsAt K q I t G₀ k L Z) (H : LayerAtT K q I W t G₀ Q Z i b k L C U V) (hx : C.2.x0 ≤ x ∧ x ≤ t.w) {p p' z z' : ℤ}
    (hp : IsLeast {p | Wins (C.2.shape (ctxB K q I t G₀ k L) fun p => max t.v (mark L.ps p).2) U (q.matB Z t L.ps).val V p x} p)
    (hz : IsLeast {z | Wins (C.1.shape (ctxA K q I t G₀ k L) (upOf L.ps)) b (q.matA Z t L.ps).val U z p} z)
    (hp' : IsGreatest {p | Wins (C.2.shape (ctxB K q I t G₀ k L) fun p => max t.v (mark L.ps p).2) U (q.matB Z t L.ps).val V p x} p')
    (hz' : IsGreatest {z | Wins (C.1.shape (ctxA K q I t G₀ k L) (upOf L.ps)) b (q.matA Z t L.ps).val U z p'} z') :
    Sums (fun v z => ∃ w, Way q W t Z L.ps i z x w ∧ v = b z + w) (some (V x, z, z')) := by
  have h := Meet.layer_extremes H.1.shape_good H.1.rising H.1.top H.2.top hp hz hp' hz'
  have e : {z | ∃ p, Meet.Pair (C.1.shape (ctxA K q I t G₀ k L) (upOf L.ps)) b (q.matA Z t L.ps).val (C.2.shape (ctxB K q I t G₀ k L) fun p => max t.v (mark L.ps p).2)
      (q.matB Z t L.ps).val V z p x} = {z | ∃ w, Way q W t Z L.ps i z x w ∧ V x = b z + w} := by
    ext z
    constructor
    · rintro ⟨p, f, g, e⟩
      exact ⟨_, ⟨p, (H.1.feas hr.1).1 f, ((H.2.feas hr.2).1 g).2, rfl⟩, by linarith⟩
    · rintro ⟨_, ⟨p, f, g, rfl⟩, e⟩
      exact ⟨p, (H.1.feas hr.1).2 f, (H.2.feas hr.2).2 ⟨⟨z, f⟩, g⟩, by linarith⟩
  rw [e] at h
  exact ⟨fun v z ⟨w, h1, h2⟩ => (layer_valueT hr H hx).2 ⟨z, w, h1, h2⟩, h.1, h.2⟩

end RangeLIS.PaperText.Below
