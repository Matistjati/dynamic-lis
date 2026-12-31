import RangeLIS.PaperText.DScoresLegsSpec

/-!
# (F1) and (F2) for the program of `thm:cube-amortised`: the instance

`Scores` (`CTimeCopy.lean`) and `ScoreBuild` (`CPlanDefs.lean`) are the contracts that `thm_cube_steps_text` takes for the structures of
Section "Score changes".  `theScores` and `theBuild` fulfil them for every `S ≥ 1` and all `M`, `Y`, with the prices of the text.  The programs
are `read1`, `event1`, `build1` (`DScoresShort.lean`), `readA`, `readB`, `event2`, `build2` (`DScoresLegs.lean`).
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps DynLIS.CubeOuter

theorem unit_eq (Q : Price) (n : ℕ) : Q.unit n 0 = Q.c * lg n ^ Q.e := by unfold Price.unit; rw [zero_add, mul_one]

/-- One price for the short windows and for the layers. -/
theorem score_price : ∃ Q : Price, ∀ n, short_spec.choose.unit n 0 + legs_spec.choose.unit n 0 ≤ Q.unit n 0 := by
  obtain ⟨Q, h⟩ := units short_spec.choose legs_spec.choose 1 1 0
  exact ⟨Q, fun n => by have := h n; omega⟩

/-- **The price `Õ(1)` of the scores**: `c·(lg n)^e` with `n = M+Y`, where `lg n = ⌊log₂(n+2)⌋+1` and `c`, `e` are constants. -/
noncomputable def scoreCost (M Y : ℕ) : ℕ := score_price.choose.c * lg (M + Y) ^ score_price.choose.e

theorem scoreCost_ge (M Y : ℕ) : short_spec.choose.unit (M + Y) 0 ≤ scoreCost M Y ∧ legs_spec.choose.unit (M + Y) 0 ≤ scoreCost M Y := by
  have h := score_price.choose_spec (M + Y)
  have e : score_price.choose.unit (M + Y) 0 = scoreCost M Y := unit_eq _ _
  rw [e] at h; omega

/-- **(F1) and (F2), without hypotheses.**  For every `S ≥ 1`, every block (`M`, `Y`) and every `τ ≥ c·(lg(M+Y))^e`: a value takes at most `τ`
steps, a change of a short window at most `τ·S` steps with lists of at most `τ·S` entries, and a change of a layer with `r` pivots in a window
of scale `D` at most `τ·(S+(r+1)(1+D/S))` steps.  The text: "changed in `Õ(S)` time" (F1), "`Õ(S+(r+1)(1+D/S))`" (`lem:layer`, for (F2)).
**After `tg1` and `tg2` the old state stays readable**: a state is a value, and the programs write into no array of it.  A change makes a new
tree by copying the paths to the changed places (the tree of the strip, the search trees of the selectors, of the added points and of the positions), and
new lists for the shelves; new arrays (the runs of a wave, the intervals of the second legs) are made with `toArrayL`, which costs their length.
`event1`, `event2` and the programs that they call have no `writeA` (it occurs only in builds, on arrays made there), and each visited node has a `tick`.
Differences: the lists of (F1) are proved to have `Õ(S)` entries here; that they have `O(S)` is `F1_steps` and `card_bands_short`. -/
noncomputable def theScores {S M Y τ : ℕ} (hS : 1 ≤ S) (hτ : scoreCost M Y ≤ τ) : Scores S M Y τ (τ * S) fun D r => τ * (S + (r + 1) * (1 + D / S)) where
  σ1 := Short
  σ2 := Legs2
  rt := read1 M Y
  ra := readA S M Y
  rb := readB S M Y
  tg1 := event1 M Y
  tg2 := event2 S M Y
  is1 := Is1 M Y
  is2 := Is2 S M Y
  rt_ok h x z h1 h2 h3 :=
    have g := (short_spec.choose_spec M Y).1 h x z h1 h2 h3
    ⟨g.1, g.2.trans ((scoreCost_ge M Y).1.trans hτ)⟩
  ra_ok h j hj x h1 h2 :=
    have g := ((legs_spec.choose_spec S M Y hS).1 h).1 j hj x h1 h2
    ⟨g.1, g.2.trans ((scoreCost_ge M Y).2.trans hτ)⟩
  rb_ok h i hi z h1 h2 :=
    have g := ((legs_spec.choose_spec S M Y hS).1 h).2 i hi z h1 h2
    ⟨g.1, g.2.trans ((scoreCost_ge M Y).2.trans hτ)⟩
  keep1 h e := by unfold Is1 at *; rw [e]; exact h
  keep2 {P P' W D R a s} h e := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨e ▸ h1, h2, h3, h4, ?_⟩
    rcases s with _ | f
    · exact h5
    · obtain ⟨h6, a', h7, h8⟩ := h5
      exact ⟨by rw [e]; exact h6, a', by omega, by rw [e]; exact h8⟩
  tg1_ok h hP hP' ht h1 h2 _ l1 l2 :=
    have g := (short_spec.choose_spec M Y).2.1 hS h hP hP' ht h1 h2 l1 l2
    have q := Nat.mul_le_mul_right S ((scoreCost_ge M Y).1.trans hτ)
    ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1.trans q, g.2.2.2.2.1.trans q, g.2.2.2.2.2.trans q⟩
  tg2_ok h ha hP hP' ht h1 h2 _ :=
    have g := (legs_spec.choose_spec S M Y hS).2.1 h ha hP hP' ht h1 h2
    ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.trans (Nat.mul_le_mul_right _ ((scoreCost_ge M Y).2.trans hτ))⟩

/-- **The builds of (F1) and (F2)**: at most `τ·(m_W+1)` steps for a short window and for a layer ("in `Õ(m_W+1)` time"). -/
noncomputable def theBuild {S M Y τ : ℕ} (hS : 1 ≤ S) (hτ : scoreCost M Y ≤ τ) : ScoreBuild (theScores hS hτ) τ where
  mk1 := build1 M Y
  mk2 l W D R := build2 S M Y l W D R
  mk1_ok hP _ hW e hl hlen :=
    have g := (short_spec.choose_spec M Y).2.2 hS hP hW e hl hlen
    ⟨g.1, g.2.trans (Nat.mul_le_mul_right _ ((scoreCost_ge M Y).1.trans hτ))⟩
  mk2_ok hP _ hW e hl hD _ hlen hR hmem hr :=
    have g := (legs_spec.choose_spec S M Y hS).2.2 hP hW e hl hD hlen hR hmem hr
    ⟨g.1, g.2.trans (Nat.mul_le_mul_right _ ((scoreCost_ge M Y).2.trans hτ))⟩

/-- **`scores_ok`**: there are constants `c`, `e` such that for all `S ≥ 1`, `M`, `Y` and `τ ≥ c·(lg(M+Y))^e` the contract `Scores` holds with the
prices of the text, and so does `ScoreBuild`.  No other hypothesis. -/
theorem scores_ok : ∃ c e : ℕ, ∀ S M Y τ : ℕ, 1 ≤ S → c * lg (M + Y) ^ e ≤ τ →
    ∃ Sc : Scores S M Y τ (τ * S) (fun D r => τ * (S + (r + 1) * (1 + D / S))), Nonempty (ScoreBuild Sc τ) :=
  ⟨_, _, fun _ _ _ _ hS hτ => ⟨theScores hS hτ, ⟨theBuild hS hτ⟩⟩⟩

end RangeLIS.PaperText.Cube
