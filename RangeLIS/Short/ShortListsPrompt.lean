import RangeLIS.Short.ShortListsPad

/-!
# Short proof, lists: the first updates without the build

**Paper:** `cor:lists` for `thm:above-third`: "The first `t` updates are `Õ(t)` assignments", so they take `O(t S log^κ n)` time together, for every outcome of the random bits and every `t`.

* `prompt_extra`: `Prompt` on fixed requests, in the form `Extra` of the finished proof with `X = 0`.  Its reductions `bot_extra` (empty cells) and `gap_extra` (the file of the list) then apply as they are.
* **`ListsPrompt`**: the statement, **`lists_prompt`**: from `Prompt`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.PivotAlg (lg)
open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (tapes)
open RangeLIS.Gap (slotN)
open RangeLIS.PaperText (E.arr E.play E.assignTimes)
open RangeLIS.PaperText.XGap
open RangeLIS.Curve
open RangeLIS.Curve.Top

/-- **The first `m` updates of a list take at most `D m U` steps together**, for every `m`, on every tape and against every adversary. -/
def ListsPrompt (V : Dyn (List Bool) Arr Edit) (z : ℤ) (D : ℝ) (nb n : ℕ) (U : ℝ) : Prop :=
  ∀ xs : Arr, xs.length ≤ n → Vals (z < ·) xs → ∀ adv : Adv Edit, (∀ seen, ListOk (z < ·) (adv seen)) → ∀ w ∈ tapes nb, ∀ t m : ℕ,
    (((editTimes (play V (listW n) adv t (V.start w xs).val xs [])).take m).sum : ℝ) ≤ D * (m * U)

/-- On fixed requests. -/
theorem prompt_extra {S : Service (List Bool)} {D U : ℝ} {nb N : ℕ} (hN : 1 ≤ N) (h : Prompt S D nb N U) :
    Extra (ofService S) intsW (fun A => A.length = N) (IntsOk N) (tapes nb) 0 (D * U) := fun w hw A hA qs hq => by
  have same : E.arr N (fun i => A.getD (i - 1) 0) = A := by rw [← hA]; exact arr_of A
  have run := (play_advOf S N qs qs (S.start w A).val (fun i => A.getD (i - 1) 0) [] rfl).1
  rw [same] at run
  have h1 := h (fun i => A.getD (i - 1) 0) (advOf qs) (advOf_in hN hq) w hw qs.length (E.assignTimes (E.play S (advOf qs) qs.length (S.start w A).val (fun i => A.getD (i - 1) 0) [])).length
  rw [same, List.take_length] at h1
  change ((editTimes (playOn (ofService S) intsW (S.start w A).val A qs)).sum : ℝ) ≤ _ + (editTimes (playOn (ofService S) intsW (S.start w A).val A qs)).length * _
  rw [run, times_of]
  exact h1.trans (le_of_eq (by ring))

theorem lists_prompt {S : ℕ → Service (List Bool)} {nb n : ℕ} {D D' U U' : ℝ} (z : ℤ) (hn : 1 ≤ n) (hU : 0 ≤ D * U) (h : Prompt (S (2 * slotN n)) D nb (2 * slotN n) U) (x2 : 5 * lg n ^ 2 * (D * U + 21) ≤ D' * U') :
    ListsPrompt (listOf S n z) z D' nb n U' := fun xs hx hv adv hadv w hw t m => by
  have hN : 1 ≤ 2 * slotN n := by have := slotN_ge n; omega
  have g := (gap_extra hn (by linarith) (bot_extra (b := z) (prompt_extra hN h))).mono (X' := 0) (U' := D' * U') le_rfl ((le_of_eq (by ring)).trans x2)
  have u0 : 0 ≤ D' * U' := le_trans (by positivity) x2
  exact (g.against u0 hw ⟨hx, hv⟩ hadv t m).trans (le_of_eq (by ring))

end RangeLIS.Short
