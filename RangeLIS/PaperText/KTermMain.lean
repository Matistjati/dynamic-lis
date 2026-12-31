import RangeLIS.PaperText.KTerm
import RangeLIS.BelowHalf.PieceTermMain

/-!
# The small piece of the text: the gain of a high rectangle

`high_turnT`: every layer is changed and returns its interval; the ends that are in more than half of the `Q` intervals are those at which the value of the term changes (`major`).
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece
open RangeLIS.Steps WaveLIS RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel
open RangeLIS.BelowHalf.Ord (PMat IsProd)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Wins Edit)
open DynLIS.CubeOuter (Price)
open DynLIS.CubeBlock.K3

variable {σs σl : Type} {K : Piece.Inner σs σl} {q : Spot} {I : Ink} {W : Inputs} {t : Term} {G₀ G G' : TermGeo σs σl} {κ₀ κ : ℕ} {Z₀ Z Z' : List Point} {i : ℤ}
  {b V V' : ℤ → ℤ} {Q P : Price} {T : Tree} {Ls : Array (Option LayerSt)} {Ms : List (List Point)}

/-- The repair of all layers. -/
def turnAllT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (t : Term) (G₀ G G' : TermGeo σs σl) (up : Bool) (Ls : Array (Option LayerSt)) (Cs : Array (Option (CellT × CellT)))
    (Ds : Array (Option LegEdit)) (k : ℕ) : Steps (Option (CellT × CellT) × (ℤ × ℤ)) := editLayerT K q I t G₀ G G' up k (Ls.getD k none) (Cs.getD k none) (Ds.getD k none)

section Turn

variable (hP : CellGoodT Q P) (ht : q.Takes t) (hf : ∀ k L, Ls.getD k none = some L → LayerFixed K q I W t G₀ κ₀ κ Z₀ k L)
  {Cs : Array (Option (CellT × CellT))} (A : HighAtT K q I W t G₀ (Q.unit q.n κ) Z i b Ls Cs)
  (hE : ∀ k L, Ls.getD k none = some L → MatReads (G.eyeA K q k) κ (q.matA Z t L.ps) ∧ MatReads (G.eyeB K q k) κ (q.matB Z t L.ps))
  (hZ' : Sorted Z') (hE' : ∀ k L, Ls.getD k none = some L → MatReads (G'.eyeA K q k) κ (q.matA Z' t L.ps) ∧ MatReads (G'.eyeB K q k) κ (q.matB Z' t L.ps))
  {up : Bool} {Ds : Array (Option LegEdit)} (hD : ∀ k L, Ls.getD k none = some L → ∃ E, Ds.getD k none = some E ∧ LegTick q t κ up Z Z' L.ps E)

include hP ht hf A hE hZ' hE' hD

theorem turn_oneT (k : ℕ) : (turnAllT K q I t G₀ G G' up Ls Cs Ds k).cost ≤ 2 * P.unit q.n κ + 1 ∧ Voted q W t Ls Z Z' i b k up (turnAllT K q I t G₀ G G' up Ls Cs Ds k).val.2 ∧
    ∀ L, Ls.getD k none = some L → match (turnAllT K q I t G₀ G G' up Ls Cs Ds k).val.1 with
      | some C => ∃ U V, LayerAtT K q I W t G₀ (Q.unit q.n κ) Z' i b k L C U V
      | none => NoWay q W t Z' L.ps i := by
  have none_votes : (∀ z x w, ¬ Bids q W t Ls Z i k z x w) → Voted q W t Ls Z Z' i b k up (1, 0) := fun h x =>
    ⟨fun h' => by simp only at h'; omega, fun ⟨v, ⟨⟨z, w, h', _⟩, _⟩, _⟩ => absurd h' (h z x w)⟩
  unfold turnAllT
  cases e : Ls.getD k none with
  | none =>
    refine ⟨by cases Cs.getD k none <;> simp [editLayerT], ?_, fun L h => by cases h⟩
    have r : (editLayerT K q I t G₀ G G' up k none (Cs.getD k none) (Ds.getD k none)).val.2 = (1, 0) := by cases Cs.getD k none <;> rfl
    rw [r]
    exact none_votes fun z x w ⟨L, e', _⟩ => by rw [e] at e'; cases e'
  | some L =>
    have a := A k L e
    obtain ⟨E, d1, d2⟩ := hD k L e
    rw [d1]
    have bid : ∀ (Y : List Point) z x w, Bids q W t Ls Y i k z x w ↔ Way q W t Y L.ps i z x w := fun Y z x w =>
      ⟨fun ⟨L', e', h⟩ => by rw [e] at e'; cases e'; exact h, fun h => ⟨L, e, h⟩⟩
    cases e' : Cs.getD k none with
    | none =>
      rw [e'] at a
      have r : (editLayerT K q I t G₀ G G' up k (some L) none (some E)).val = (none, (1, 0)) := rfl
      refine ⟨by simp [editLayerT], ?_, fun L' h => ?_⟩
      · rw [r]; exact none_votes fun z x w h => noWay_iff.1 a z x w ((bid Z z x w).1 h)
      · cases h; rw [r]; exact fun z p x h => a z p x h
    | some C =>
      rw [e'] at a
      obtain ⟨U, V, a⟩ := a
      obtain ⟨c1, ⟨C', U', V', c2, c3⟩, c4⟩ := editLayerT_does hP (hf k L e) ht a (hE k L e).1 (hE k L e).2 (hf k L e).marks hZ' (hE' k L e).1 (hE' k L e).2 d2
      refine ⟨by omega, fun x => ?_, fun L' h => ?_⟩
      · have := c4 x
        simp only [← bid] at this
        exact this
      · cases h; rw [c2]; exact ⟨U', V', c3⟩

theorem high_turnT (hs : Ls.size = Ms.length) (hl : Laid q Ls Ms) (hq : q.x₀ ≤ q.x₁) (h1 : q.n0 ≤ i) (h2 : i ≤ q.n1) (hi : W.lo i ≤ t.h) (hZ : Sorted Z)
    (step : Step up (q.matS Z t) (q.matS Z' t)) : let r := (do
        let l ← eachFrom (turnAllT K q I t G₀ G G' up Ls Cs Ds) 0 Ls.size
        let A ← mapL Prod.fst l
        let A ← toArrayL A
        let V ← mapL Prod.snd l
        let J ← most V
        return (TermVerT.high A, J))
    r.cost ≤ Ls.size * (2 * P.unit q.n κ + 2) + 1 + 3 * (Ls.size + 1) + (Ls.size * (2 * Ls.size + 4) + 2) ∧
      (∃ Cs', r.val.1 = .high Cs' ∧ HighAtT K q I W t G₀ (Q.unit q.n κ) Z' i b Ls Cs') ∧
      ∀ V V', Cert Z q.x₀ q.x₁ t Ms → Cert Z' q.x₀ q.x₁ t Ms → Meet.Top (t.shape (W.lo i)) b (q.H Z) V → Meet.Top (t.shape (W.lo i)) b (q.H Z') V' →
        (r.val.2.1 ≤ r.val.2.2 → (t.shape (W.lo i)).Col r.val.2.1 ∧ (t.shape (W.lo i)).Col r.val.2.2) ∧ ∀ x, (t.shape (W.lo i)).Col x → V' x = bent up r.val.2 V x := by
  have one := turn_oneT hP ht hf A hE hZ' hE' hD
  have c := cost_eachFrom (turnAllT K q I t G₀ G G' up Ls Cs Ds) (C := 2 * P.unit q.n κ + 1) Ls.size 0 fun k _ _ => (one k).1
  rw [show 2 * P.unit q.n κ + 1 + 1 = 2 * P.unit q.n κ + 2 from rfl] at c
  have ev : ((List.range Ls.size).map fun k => (turnAllT K q I t G₀ G G' up Ls Cs Ds (0 + k)).val).map Prod.snd =
      (List.range Ls.size).map fun k => (turnAllT K q I t G₀ G G' up Ls Cs Ds k).val.2 := by simp [List.map_map, Function.comp_def]
  have arr : ∀ k, k < Ls.size → (((List.range Ls.size).map fun k => (turnAllT K q I t G₀ G G' up Ls Cs Ds (0 + k)).val).map Prod.fst).toArray.getD k none =
      (turnAllT K q I t G₀ G G' up Ls Cs Ds k).val.1 := fun k hk => by simp [Array.getD, hk]
  simp only [val_bind, cost_bind, val_eachFrom, val_mapL, cost_mapL, val_toArrayL, cost_toArrayL, val_pure, cost_pure, List.length_map, List.length_range]
  rw [ev]
  refine ⟨?_, ⟨_, rfl, fun k L e => ?_⟩, fun V V' hc hc' hV hV' => ?_⟩
  · obtain ⟨A₀, hA₀⟩ := step
    have m : (most ((List.range Ls.size).map fun k => (turnAllT K q I t G₀ G G' up Ls Cs Ds k).val.2)).cost ≤ Ls.size * (2 * Ls.size + 4) + 2 := by
      have := (mostOf_does ((List.range Ls.size).map fun k => (turnAllT K q I t G₀ G G' up Ls Cs Ds k).val.2).length ((List.range Ls.size).map fun k => (turnAllT K q I t G₀ G G' up Ls Cs Ds k).val.2)
        ((List.range Ls.size).map fun k => (turnAllT K q I t G₀ G G' up Ls Cs Ds k).val.2)).2
      simp only [List.length_map, List.length_range] at this
      have e : Ls.size * (2 * Ls.size + 4) = Ls.size * (2 * Ls.size + 3) + Ls.size := by ring
      simp only [most, cost_bind, val_lenL, cost_lenL, cost_pure, List.length_map, List.length_range]
      omega
    omega
  · rw [arr k (lt_size e)]; exact (one k).2.2 L e
  · obtain ⟨A₀, hA₀⟩ := step
    cases up with
    | true =>
      obtain ⟨m1, m2⟩ := major hl hq ht h1 h2 hi hZ hZ' hA₀ hV hV' hc hc' (J := fun k => (turnAllT K q I t G₀ G G' true Ls Cs Ds k).val.2) fun k _ x => (one k).2.1 x
      exact ⟨m1, fun x hx => m2 x hx⟩
    | false =>
      obtain ⟨m1, m2⟩ := major hl hq ht h1 h2 hi hZ' hZ hA₀ hV' hV hc' hc (J := fun k => (turnAllT K q I t G₀ G G' false Ls Cs Ds k).val.2) fun k _ x => by
        refine ((one k).2.1 x).trans ⟨fun ⟨v, a, a'⟩ => ⟨v + sign false, a', ?_⟩, fun ⟨v, a, a'⟩ => ⟨v + 1, a', ?_⟩⟩
        · rw [show v + sign false + 1 = v by simp [sign]]; exact a
        · rw [show v + 1 + sign false = v by simp [sign]]; exact a
      refine ⟨m1, fun x hx => ?_⟩
      have := m2 x hx
      unfold bent
      rw [this]
      split_ifs <;> simp [sign]

end Turn

end RangeLIS.PaperText.Below
