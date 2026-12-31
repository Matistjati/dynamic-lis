import RangeLIS.PaperText.KLayer
import RangeLIS.BelowHalf.PieceLayerRun

/-!
# The small piece of the text: the programs for one layer

`makeLayerT_does`, `askLayerT_does`, `weightLayerT_does`, **`editLayerT_does`**: the live maxima of the layer stay right, and the layer returns "the interval of the ends at which *its* value changes" (`Votes`).
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece
open RangeLIS.Steps WaveLIS RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel
open RangeLIS.BelowHalf.Ord (PMat IsProd)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Wins Edit)
open DynLIS.CubeOuter (Price)

variable {σs σl : Type} {K : Piece.Inner σs σl} {q : Spot} {I : Ink} {W : Inputs} {t : Term} {G₀ G G' : TermGeo σs σl} {κ₀ κ k : ℕ} {Z₀ Z Z' : List Point} {L : LayerSt} {i : ℤ}
  {b U V : ℤ → ℤ} {C : CellT × CellT} {Q P : Price}

/-! ### The installation -/

section Make

variable (hP : CellGoodT Q P) (H : LayerFixed K q I W t G₀ κ₀ κ Z₀ k L) (ht : q.Takes t) (h1 : q.n0 ≤ i) (h2 : i ≤ q.n1)

include hP H ht h1 h2

theorem makeLayerT_does (c : ℤ) : let r := makeLayerT K q I t G₀ i c k (some L)
    r.cost ≤ 2 * P.unit q.n κ ∧ match r.val with
      | some C => ∃ U V, LayerAtT K q I W t G₀ (Q.unit q.n κ) Z₀ i (fun z => W.F i z - c) k L C U V
      | none => NoWay q W t Z₀ L.ps i := by
  obtain ⟨D, lo, hD, hB⟩ := H.two
  obtain ⟨a1, a2⟩ := cellAt_makeT hP H.one (H.inA ht) h1 h2 c
  obtain ⟨b1, b2⟩ := cellAt_makeT hP hB (H.inB ht) h1 h2 c
  have hr := H.rows Z₀
  have reach_iff : D.ok i = reach q W t Z₀ L.ps i := funext fun p => propext (hD i p).1
  simp only [makeLayerT, val_bind, cost_bind]
  generalize cellStartT (ctxA K q I t G₀ k L) i c = o at a1 a2
  generalize cellStartT (ctxB K q I t G₀ k L) i c = o' at b1 b2
  obtain ⟨o, n1⟩ := o
  obtain ⟨o', n2⟩ := o'
  cases o with
  | none =>
    refine ⟨by simp only [cost_pure] at a1 b1 ⊢; omega, ?_⟩
    exact fun z p x h => a2 z p ⟨h.1, h.2.1⟩
  | some C =>
    cases o' with
    | none =>
      refine ⟨by simp only [cost_pure] at a1 b1 ⊢; omega, ?_⟩
      exact fun z p x h => b2 p x ⟨(hD i p).1.2 ⟨z, h.1, h.2.1⟩, h.2.2⟩
    | some C' =>
      refine ⟨by simp only [cost_pure] at a1 b1 ⊢; omega, ?_⟩
      obtain ⟨U, hU⟩ := a2
      obtain ⟨V, hV⟩ := b2
      refine ⟨U, V, hU, ?_⟩
      rw [reach_iff] at hV
      refine hV.congr hr.2 (fun p hp _ => ?_) fun _ _ => rfl
      have hp' := hp
      obtain ⟨z, hz⟩ := hp'
      obtain ⟨y, ⟨w1, w2⟩, w3⟩ := (hD i p).2 ((hD i p).1.2 ⟨z, hz⟩)
      refine (hU.unique hr.1 ((hU.col hr.1).2 ⟨z, hz⟩) ⟨⟨y, w1, ?_⟩, ?_⟩).symm
      · rw [← w3]; simp only [Ord.offer]; ring
      · rintro _ ⟨u, hu, rfl⟩
        have := w2 u hu
        rw [w3] at this; simp only [Ord.offer] at this; linarith

end Make

/-! ### Reading -/

section Use

variable (hP : CellGoodT Q P) (H : LayerFixed K q I W t G₀ κ₀ κ Z₀ k L) (ht : q.Takes t) (A : LayerAtT K q I W t G₀ (Q.unit q.n κ) Z i b k L C U V)
  (eA : MatReads (G.eyeA K q k) κ (q.matA Z t L.ps)) (eB : MatReads (G.eyeB K q k) κ (q.matB Z t L.ps))

include hP H ht A eA eB

theorem askLayerT_does {x : ℤ} (hx : x ≤ t.w) : let r := askLayerT K q I t G₀ G x k (some L) (some C)
    r.cost ≤ 3 * P.unit q.n κ + 1 ∧ Sums (fun v z => ∃ w, Way q W t Z L.ps i z x w ∧ v = b z + w) r.val := by
  obtain ⟨D, lo, hD, hB⟩ := H.two
  have hr := H.rows Z
  by_cases h : C.2.x0 ≤ x
  · have col := A.2.col_iff.2 (show C.2.x0 ≤ x ∧ x ≤ (ctxB K q I t G₀ k L).B.x1 from ⟨h, hx⟩)
    obtain ⟨a1, a2, a3, a4⟩ := cellAt_askT (N := q.matB Z t L.ps) hP hB (H.inB ht) rfl A.2 eB col
    have cA : ∀ {p}, Wins (C.2.shape (ctxB K q I t G₀ k L) fun p => max t.v (mark L.ps p).2) U (q.matB Z t L.ps).val V p x → (C.1.shape (ctxA K q I t G₀ k L) (upOf L.ps)).Col p :=
      fun hp => (A.1.col hr.1).2 ((A.2.feas hr.2).1 hp.1).1
    obtain ⟨b1, -, b3, -⟩ := cellAt_askT (N := q.matA Z t L.ps) hP H.one (H.inA ht) rfl A.1 eA (cA a3.1)
    obtain ⟨c1, -, -, c4⟩ := cellAt_askT (N := q.matA Z t L.ps) hP H.one (H.inA ht) rfl A.1 eA (cA a4.1)
    have e := layer_endsT hr A ⟨h, hx⟩ a3 b3 a4 c4
    simp only [askLayerT, if_pos h, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    refine ⟨by omega, ?_⟩
    rw [a2]; exact e
  · simp only [askLayerT, if_neg h, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    refine ⟨by omega, fun v z ⟨w, hw, _⟩ => h ((layer_colT hr A).2 ⟨z, w, hw⟩).1⟩

/-! ### Changes -/

theorem weightLayerT_does (up : Bool) (c d : ℤ) : let r := weightLayerT K q I t G₀ G up c d k (some L) (some C)
    r.cost ≤ 2 * P.unit q.n κ ∧ ∃ C' U' V', r.val = some C' ∧ LayerAtT K q I W t G₀ (Q.unit q.n κ) Z i (shifted up c d b) k L C' U' V' := by
  obtain ⟨D, lo, hD, hB⟩ := H.two
  obtain ⟨a1, a2, -⟩ := cellAt_weightT (N := q.matA Z t L.ps) hP H.one (H.inA ht) rfl A.1 eA up c d
  obtain ⟨b1, b2, -⟩ := cellAt_weightT (N := q.matB Z t L.ps) hP hB (H.inB ht) rfl A.2 eB up (C.1.weightT (ctxA K q I t G₀ k L) (G.eyeA K q k) up c d).val.2.1
    (C.1.weightT (ctxA K q I t G₀ k L) (G.eyeA K q k) up c d).val.2.2
  simp only [weightLayerT, val_bind, cost_bind, val_pure, cost_pure]
  exact ⟨by omega, _, _, _, rfl, a2, b2⟩

omit hP ht eA eB in
theorem votes_ofT {C' : CellT × CellT} {U' : ℤ → ℤ} {up : Bool} {J : ℤ × ℤ} (A' : LayerAtT K q I W t G₀ (Q.unit q.n κ) Z' i b k L C' U' (bent up J V))
    (hJ : J.1 ≤ J.2 → C.2.x0 ≤ J.1 ∧ J.2 ≤ t.w) : Votes q W t Z Z' L.ps i b up J := by
  have hr := H.rows Z
  have hr' := H.rows Z'
  have same : ∀ x, C.2.x0 ≤ x ∧ x ≤ t.w → C'.2.x0 ≤ x ∧ x ≤ t.w := fun x hx => by
    obtain ⟨z, w, p, h1, h2, -⟩ := (layer_colT hr A).1 hx
    exact (layer_colT hr' A').2 ⟨z, _, p, h1, h2, rfl⟩
  have sg : sign up ≠ 0 := by cases up <;> decide
  intro x
  constructor
  · intro h
    have hx : C.2.x0 ≤ x ∧ x ≤ t.w := by have := hJ (h.1.trans h.2); omega
    have e := layer_valueT hr' A' (same x hx)
    simp only [bent, if_pos h] at e
    exact ⟨V x, layer_valueT hr A hx, e⟩
  · rintro ⟨v, h1, h2⟩
    obtain ⟨⟨z, w, hw, -⟩, -⟩ := id h1
    have hx := (layer_colT hr A).2 ⟨z, w, hw⟩
    have e1 := h1.unique (layer_valueT hr A hx)
    have e2 := h2.unique (layer_valueT hr' A' (same x hx))
    by_contra h
    simp only [bent, if_neg h] at e2
    omega

theorem editLayerT_does (hm : Marks q.x₀ q.x₁ 0 ((L.ps.size : ℤ) - 1) (mark L.ps)) (hZ' : Sorted Z') (eA' : MatReads (G'.eyeA K q k) κ (q.matA Z' t L.ps))
    (eB' : MatReads (G'.eyeB K q k) κ (q.matB Z' t L.ps)) {up : Bool} {E : LegEdit} (hE : LegTick q t κ up Z Z' L.ps E) :
    let r := editLayerT K q I t G₀ G G' up k (some L) (some C) (some E)
    r.cost ≤ 2 * P.unit q.n κ ∧ (∃ C' U' V', r.val.1 = some C' ∧ LayerAtT K q I W t G₀ (Q.unit q.n κ) Z' i b k L C' U' V') ∧ Votes q W t Z Z' L.ps i b up r.val.2 := by
  obtain ⟨D₀, lo, hD, hB⟩ := H.two
  have hr := H.rows Z
  cases E with
  | one D =>
    obtain ⟨⟨S, hS, hT⟩, rest⟩ := hE
    obtain ⟨a1, a2, -⟩ := cellAt_turnT (N := q.matA Z t L.ps) (N' := q.matA Z' t L.ps) hP H.one (H.inA ht) rfl A.1 eA up rfl (incA hZ' hm) eA' hS hT
    obtain ⟨b1, b2, b3⟩ := cellAt_weightT (N := q.matB Z t L.ps) hP hB (H.inB ht) rfl A.2 eB up (C.1.matrixT (ctxA K q I t G₀ k L) (G.eyeA K q k) (G'.eyeA K q k) up D).val.2.1
      (C.1.matrixT (ctxA K q I t G₀ k L) (G.eyeA K q k) (G'.eyeA K q k) up D).val.2.2
    have b2 := b2.rests hr.2 (M' := q.matB Z' t L.ps) rfl rest
    simp only [editLayerT, val_bind, cost_bind, val_pure, cost_pure]
    exact ⟨by omega, ⟨_, _, _, rfl, a2, b2⟩, votes_ofT H A (C' := (_, _)) ⟨a2, b2⟩ b3⟩
  | two D =>
    obtain ⟨⟨S, hS, hT⟩, rest⟩ := hE
    obtain ⟨b1, b2, b3⟩ := cellAt_turnT (N := q.matB Z t L.ps) (N' := q.matB Z' t L.ps) hP hB (H.inB ht) rfl A.2 eB up rfl (incB hZ' hm) eB' hS hT
    have a2 := A.1.rests hr.1 (M' := q.matA Z' t L.ps) rfl rest
    simp only [editLayerT, val_bind, cost_bind, val_pure, cost_pure]
    exact ⟨by omega, ⟨_, _, _, rfl, a2, b2⟩, votes_ofT H A
      (C' := (C.1, (C.2.matrixT (ctxB K q I t G₀ k L) (G.eyeB K q k) (G'.eyeB K q k) up D).val.1)) ⟨a2, b2⟩ b3⟩

end Use

end RangeLIS.PaperText.Below
