import RangeLIS.PaperText.CTimeWitPlan

/-! # The plan of a copy, 1: what `Build` needs from the scores

`Scores` (`CTimeCopy.lean`) says how the structures of (F1) and (F2) are read and changed. `ScoreBuild` is its first half: "For a short window, the structure for `T(x,z)` can be
built in `Õ(m_W+1)` time", "for a layer …, the structure for the legs can be built in `Õ(m_W+1)` time". The points of the window come as a list by increasing position. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

/-- **The builds of (F1) and (F2)**, in at most `u·(m_W+1)` steps. The hypotheses are those of the text: the window has the length that the build of the copy gives it (`lem:windows`: at most
`800 D`), the pivots come by increasing key, they are an antichain, and `r D ≤ m_W` (eq:pivots). The age of the new structure is `0`. -/
structure ScoreBuild {S M Y τ b1 : ℕ} {b2 : ℕ → ℕ → ℕ} (Sc : Scores S M Y τ b1 b2) (u : ℕ) where
  mk1 : List (ℕ × ℕ) → ℕ × ℕ → Steps Sc.σ1
  mk2 : List (ℕ × ℕ) → ℕ × ℕ → ℕ → List (ℕ × ℕ) → Steps Sc.σ2
  mk1_ok : ∀ {P W l}, IsPts M Y P → W.1 < W.2 → W.2 ≤ Y → l.toFinset = inWin P W → l.Pairwise (fun a b => a.1 < b.1) → len (inWin P W) ≤ 800 * S →
    Sc.is1 P W (mk1 l W).val ∧ (mk1 l W).cost ≤ u * (#(inWin P W) + 1)
  mk2_ok : ∀ {P W D l R}, IsPts M Y P → W.1 < W.2 → W.2 ≤ Y → l.toFinset = inWin P W → l.Pairwise (fun a b => a.1 < b.1) →
    IsScale S M D → 2 * S ≤ D → len (inWin P W) ≤ 800 * D →
    R.Pairwise (fun a b => a.2 < b.2 ∧ b.1 < a.1) → (∀ p ∈ R, p ∈ inWin P W) → R.length * D ≤ #(inWin P W) →
    Sc.is2 P W D R.toArray 0 (mk2 l W D R).val ∧ (mk2 l W D R).cost ≤ u * (#(inWin P W) + 1)

end RangeLIS.PaperText.Cube
