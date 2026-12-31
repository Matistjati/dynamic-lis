import RangeLIS.PaperText.NScoresLegs

/-! # (F1) and (F2) with the programs of the text: `scoresT`, `scoreBuildT`

The instance of the contracts `Scores` (`CTimeCopy.lean`) and `ScoreBuild` (`CPlanDefs.lean`) with the legs `legsT` (search (A) in the strip of the point, also in the first one; one array of the
sources for all selectors), in the place of `theScores`, `theBuild` (`DScores.lean`). Short windows: `read1`, `event1`, `build1` (`DScoresShort.lean`), unchanged.
`partsT_k`, `partsT_e`: the two numbers of the price, `Õ(1) = k·(lg (M+Y))^e`. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps DynLIS.CubeOuter DynLIS.CubeBlock

/-- What `legsT` keeps. -/
noncomputable def invT := sideGoodT.2.choose

theorem legsT_spec : ∃ Q : Price, LegsLT legsT invT Q := legsLT_spec legsT invT sideGoodT.2.choose_spec.good

/-- One price for the short windows and for the layers. -/
theorem priceT : ∃ Q : Price, ∀ n, short_spec.choose.unit n 0 + legsT_spec.choose.unit n 0 ≤ Q.unit n 0 := by
  obtain ⟨Q, h⟩ := units short_spec.choose legsT_spec.choose 1 1 0
  exact ⟨Q, fun n => by have := h n; omega⟩

/-- The factor and the exponent of the price. -/
noncomputable def partsT_k : ℕ := priceT.choose.c
noncomputable def partsT_e : ℕ := priceT.choose.e

theorem priceT_ge {M Y τ : ℕ} (hτ : partsT_k * lg (M + Y) ^ partsT_e ≤ τ) :
    short_spec.choose.unit (M + Y) 0 ≤ τ ∧ legsT_spec.choose.unit (M + Y) 0 ≤ τ := by
  have h := priceT.choose_spec (M + Y)
  rw [unit_eq priceT.choose] at h
  unfold partsT_k partsT_e at hτ
  omega

/-- **(F1) and (F2) with the programs of the text**, for every `S ≥ 1`, every block and every `τ ≥ k·(lg(M+Y))^e`, with the prices of the text: a value `τ`, a change of a short window `τ·S`,
a change of a layer with `r` pivots in a window of scale `D` `τ·(S+(r+1)(1+D/S))`. Old states stay readable: the programs of an event write into no array. -/
noncomputable def scoresT {S M Y τ : ℕ} (hS : 1 ≤ S) (hτ : partsT_k * lg (M + Y) ^ partsT_e ≤ τ) :
    Scores S M Y τ (τ * S) fun D r => τ * (S + (r + 1) * (1 + D / S)) where
  σ1 := Short
  σ2 := Option (K9.Face _)
  rt := read1 M Y
  ra := readFirstT legsT S M Y
  rb := readSecondT legsT S M Y
  tg1 := event1 M Y
  tg2 := eventLT legsT S M Y
  is1 := Is1 M Y
  is2 := IsLT invT S M Y
  rt_ok h x z h1 h2 h3 :=
    have g := (short_spec.choose_spec M Y).1 h x z h1 h2 h3
    ⟨g.1, g.2.trans (priceT_ge hτ).1⟩
  ra_ok h j hj x h1 h2 :=
    have g := ((legsT_spec.choose_spec S M Y hS).1 h).1 j hj x h1 h2
    ⟨g.1, g.2.trans (priceT_ge hτ).2⟩
  rb_ok h i hi z h1 h2 :=
    have g := ((legsT_spec.choose_spec S M Y hS).1 h).2 i hi z h1 h2
    ⟨g.1, g.2.trans (priceT_ge hτ).2⟩
  keep1 h e := by unfold Is1 at *; rw [e]; exact h
  keep2 {P P' W D R a s} h e := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨e ▸ h1, h2, h3, h4, ?_⟩
    rcases s with _ | f
    · exact h5
    · obtain ⟨a', h7, h8⟩ := h5
      exact ⟨a', by omega, by rw [e]; exact h8⟩
  tg1_ok h hP hP' ht h1 h2 _ l1 l2 :=
    have g := (short_spec.choose_spec M Y).2.1 hS h hP hP' ht h1 h2 l1 l2
    have q := Nat.mul_le_mul_right S (priceT_ge hτ).1
    ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1.trans q, g.2.2.2.2.1.trans q, g.2.2.2.2.2.trans q⟩
  tg2_ok h ha hP hP' ht h1 h2 _ :=
    have g := (legsT_spec.choose_spec S M Y hS).2.1 h ha hP hP' ht h1 h2
    ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.trans (Nat.mul_le_mul_right _ (priceT_ge hτ).2)⟩

/-- **The builds of (F1) and (F2)**: at most `τ·(m_W+1)` steps for a short window and for a layer. -/
noncomputable def scoreBuildT {S M Y τ : ℕ} (hS : 1 ≤ S) (hτ : partsT_k * lg (M + Y) ^ partsT_e ≤ τ) : ScoreBuild (scoresT hS hτ) τ where
  mk1 := build1 M Y
  mk2 l W D R := buildLT legsT S M Y l W D R
  mk1_ok hP _ hW e hl hlen :=
    have g := (short_spec.choose_spec M Y).2.2 hS hP hW e hl hlen
    ⟨g.1, g.2.trans (Nat.mul_le_mul_right _ (priceT_ge hτ).1)⟩
  mk2_ok hP _ hW e hl hD _ hlen hR hmem hr :=
    have g := (legsT_spec.choose_spec S M Y hS).2.2 hP hW e hl hD hlen hR hmem hr
    ⟨g.1, g.2.trans (Nat.mul_le_mul_right _ (priceT_ge hτ).2)⟩

end RangeLIS.PaperText.Cube
