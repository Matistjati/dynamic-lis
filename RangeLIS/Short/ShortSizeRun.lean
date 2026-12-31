import RangeLIS.Short.PlanTop
import RangeLIS.Short.ShortFrameRun
import RangeLIS.Curve.DoorSizeCurve

/-!
# Short proof, sizes 1: the states of a run, for any outermost program

**Paper:** `sec:limits`, "In the dense case none of the three cases occurs … all numbers that we store are slots, heights, dates, scores, weights, and sums … polynomial in `n`".

| here | says |
|---|---|
| `good_poor` (`ShortFrameRun.lean`) | with probability at least `1 - n^(-b)` all answers are right **and after each `s ≤ t` operations the frame follows a true history** (`GoodAt`), but for its credit |
| `OuterProp`, `RunSized` | a statement `Live N n M σ` about the state `σ` of the outermost program, with the bound `M`; it holds in every state of every run in a legal history, for every power that is large enough for the date |
| `OuterSizes` | **what is said about the sizes**, for one `n`, `S`: file and frame on every tape, the outermost group with high probability |
| `good_live` | from `GoodAt` and `RunSized` to `Live` |

**Difference to the text**: there the dates are numbers of events in the present epoch, at most `2n`.  In Lean they count all events since the start, so all bounds are powers of `n + s + 2` for the number `s` of operations.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Gap (slotN)
open RangeLIS.BelowHalf.Odds (tapes)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.E (Adversary AllRight arr policy)
open RangeLIS.PaperText.Below (bits Omega Pr Pr_mono num)
open RangeLIS.PaperText.Below.Whole (world advOf file_facts events_prefix)
open RangeLIS.Curve
open RangeLIS.Curve.Ind (Maker Truth)
open RangeLIS.Curve.Top
open RangeLIS.Curve.Above (aboveR)
open DynLIS.CubeOuter (lg)

/-! ### A statement about the outermost group -/

/-- A statement about the state of the outermost program, for the numbers `N`, for `n` and a bound `M`. -/
abbrev OuterProp (O : Nums → Outer) := ∀ (N : Nums) (_n _M : ℕ), (O N).State → Prop

/-- **`Live` holds in all runs**: in the epoch `k` after `i` events, for each power `y^e` with `n + 2 ≤ y`, date `≤ y^j`, `f j ≤ e`.  `f` depends on the exponent `b` of the sample and on the number `h` of levels only. -/
def RunSized (O : Nums → Outer) (Live : OuterProp O) : Prop := ∀ b h : ℕ, ∃ f : ℕ → ℕ, ∀ n S g : ℕ, 2 ≤ n → Sizes g h n S → ∀ W : Truth, W.Ok b → W.n = n → (∀ i, W.χ i < 2 ^ bits n) →
  ∀ k, (k + 1) * (S * aboveR n S) ≤ W.es.length → ∀ i ≤ S * aboveR n S, ∀ y j e : ℕ, n + 2 ≤ y → k * (S * aboveR n S) + i ≤ y ^ j → f j ≤ e →
    Live ⟨S, g, h⟩ n (y ^ e) ((O ⟨S, g, h⟩).run W (S * aboveR n S) k i)

/-- **What is said about the sizes**, for one `n` and the numbers `N`: (1) for **every** tape, all numbers of the file and of the frame; (2) with high probability all answers are right and `Live` holds after each operation. -/
def OuterSizes (O : Nums → Outer) (Live : OuterProp O) (N : Nums) (b n : ℕ) (cap : Caps) (B : ℝ) (e : ℕ) : Prop :=
  let S := frameService (O N).maker b cap
  ∀ (A : ℕ → ℤ) (adv : Adversary), (∀ seen, (adv seen).In n) →
    let after := fun w t => (S.reach (policy adv) t (S.start w (arr n A)).val []).1
    (∀ w t, Size.FrameIn ((n + t + 2) ^ e) (after w t)) ∧
    ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes (tapeBits b n)) fun w =>
      AllRight (PaperText.E.play S adv t (S.start w (arr n A)).val A []) ∧ ∀ s ≤ t, ∃ σ : (O N).State, (after w s).2.live = some σ ∧ Live N n ((n + s + 2) ^ e) σ

/-- From a good state to `Live`. -/
theorem good_live {O : Nums → Outer} {Live : OuterProp O} {b h : ℕ} {f : ℕ → ℕ}
    (hf : ∀ n S g : ℕ, 2 ≤ n → Sizes g h n S → ∀ W : Truth, W.Ok b → W.n = n → (∀ i, W.χ i < 2 ^ bits n) →
      ∀ k, (k + 1) * (S * aboveR n S) ≤ W.es.length → ∀ i ≤ S * aboveR n S, ∀ y j e : ℕ, n + 2 ≤ y → k * (S * aboveR n S) + i ≤ y ^ j → f j ≤ e → Live ⟨S, g, h⟩ n (y ^ e) ((O ⟨S, g, h⟩).run W (S * aboveR n S) k i))
    {n S g : ℕ} (hn : 2 ≤ n) (z : Sizes g h n S) {cap : Caps} (hE : cap.E = S * aboveR n S) {F : Frame (O ⟨S, g, h⟩).maker} (G : GoodAt cap b n F) {y j e : ℕ} (hy : n + 2 ≤ y) (hd : F.date ≤ y ^ j) (he : f j ≤ e) :
    ∃ σ, F.live = some σ ∧ Live ⟨S, g, h⟩ n (y ^ e) σ := by
  obtain ⟨W, D, m, hWn, hW, hχ, hk, hE1, T⟩ := G
  have dl := T.date
  have l := T.live
  rw [hE] at hk hE1 l
  have li := (Nat.mod_lt D hE1).le
  rw [play_run _ hk _ li] at l
  refine ⟨_, l, hf n S g hn z W hW hWn hχ _ hk _ li y j e hy ?_ he⟩
  rw [Nat.div_add_mod' D, ← dl]
  exact hd

end RangeLIS.Short
