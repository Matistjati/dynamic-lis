import RangeLIS.PaperText.YGapSpaceList
import RangeLIS.CubeSpace.SizeClosed

/-!
# The numbers that the programs of `thm_space_empty` and `thm_space_list` store

From `Words.stored_valid`, the theorem for `Headline.CubeSpace`: all positions of the adversary are in the new array. For every value of the random words and any number of operations. What "all numbers" means (`Words.state`), the size of the bounds (most numbers are at most `256 (n+U+4)`, the sums and the two budgets are larger, but
polynomial, so all have `O(log(n+U))` bits), and what is left out, is written in `RangeLIS/CubeSpace/SizeClosed.lean`.
-/

set_option linter.style.longLine false

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps RangeLIS.Gap
open RangeLIS.PaperText.XGap (Edit Holds cellsOf startG)
open DynLIS.CubeOuter DirectLIS

/-- The bounds of `Words.stored_valid` for an array of `N` cells and values up to `V`, with `q = 2a + 8 + e`, for the state `W`. -/
def Cube.GapSpace.Sized (N V q : ℕ) (W : Space.State (Slow.Chain Words.BlockT)) : Prop :=
  let T := side (N + 3)
  Words.state (256 * ((N : ℤ) + V + 2)) (Words.innerBound (N + T ^ 2 + V + 3)) (Words.sumBound (N + T ^ 2 + V + 3) T) (Words.roundBudget N V q) (Words.jobBudget N V q) W

theorem Cube.GapSpace.polOf_place {n U : ℕ} {av : List ℕ → ℕ × ℤ} (hn : 1 ≤ n) (h : IsAdv n U av) (r : List ℕ) : (GapSpace.polOf av r).1 < n := by
  have := h r.reverse
  change (av r.reverse).1 - 1 < n; omega

/-- **`thm_space_empty`**: all stored numbers, after any number `i` of assignments. -/
theorem space_empty_stored (a e n U : ℕ) (hn : 2 ≤ n) (c : List (Option ℤ)) (hc : c.length = n) (hU : ∀ v, some v ∈ c → |v| ≤ U) (adv : List ℕ → ℕ × Option ℤ) (hadv : IsAdvE n U adv) (i : ℕ) :
    let T := side (n + 1 + 3)
    let R := repetitions (n + 1 + 3) (2 * a + 8 + e)
    let E := cubeSpace T (T ^ 2) R
    ∀ words : Fin R → Fin (2 ^ Shared.width T (T ^ 2)), let ω := DynLIS.Headline.ranks T (T ^ 2) words
      GapSpace.Sized (n + 1) (U + 1) (2 * a + 8 + e) (GapSpace.runE U (GapSpace.stepB E ω) (GapSpace.preE E ω U c).val adv i).val.1 := by
  intro T R E words ω
  have ok := Gap.advF_ok hadv
  have h := Words.stored_valid a e (some (Gap.bot U) :: c.map fun o => some (Gap.fill U o)) (n + 1) (by rw [List.length_cons, List.length_map, hc]) (U + 1) (GapSpace.polOf (Gap.advF U adv))
    (GapSpace.front_list_small hU) (fun r => GapSpace.polOf_small ok r) (fun r => GapSpace.polOf_place (by omega) ok r) i words
  have b := GapSpace.bridge_state (E := E) (ω := ω) (W₀ := (GapSpace.preE E ω U c).val) (av := Gap.advF U adv) i 0
  rw [Nat.zero_add] at b
  rw [GapSpace.runE_eq, ← b]
  have pv : (GapSpace.preE E ω U c).val = (E.start (U + 1) ω (some (Gap.bot U) :: c.map fun o => some (Gap.fill U o))).val := by simp only [GapSpace.preE, val_bind, val_mapL]
  rw [pv]; exact h

/-- **`thm_space_list`**: all stored numbers, after any number `i` of operations: those of the layout are at most `max (12 n) (U+1)`, and those of the structure have the bounds of `Words.stored_valid` for `slotN n + 1` cells, `slotN n ≤ 12 n`. -/
theorem space_list_stored (a e n U : ℕ) (hn : 2 ≤ n) (xs : List (Option ℤ)) (hx : xs.length ≤ n) (hU : ∀ v, some v ∈ xs → |v| ≤ U) (adv : List ℕ → Edit) (hadv : GapList.IsAdvL U adv) (i : ℕ) :
    let T := side (slotN n + 1 + 3)
    let R := repetitions (slotN n + 1 + 3) (2 * (a + 1) + 8 + e)
    let E := cubeSpace T (T ^ 2) R
    ∀ words : Fin R → Fin (2 ^ Shared.width T (T ^ 2)), let ω := DynLIS.Headline.ranks T (T ^ 2) words
      let state := (GapList.runS U (GapSpace.stepB E ω) (GapSpace.preL E ω n U xs).val adv i).val.1
      GapList.GapNums (max (12 * n) (U + 1)) state.1 ∧ GapSpace.Sized (slotN n + 1) (U + 1) (2 * (a + 1) + 8 + e) state.2 := by
  intro T R E words ω
  obtain ⟨g0, g2, -, -⟩ := XGap.startG_spec (by omega : 1 ≤ n) hx
  have ok := Gap.advB_ok (GapList.advL_ok g0 hU hadv)
  have pv : (GapSpace.preL E ω n U xs).val = ((startG n xs).val, (E.start (U + 1) ω (some (Gap.bot U) :: (cellsOf (startG n xs).val).map fun o => some (Gap.fill U o))).val) := by
    simp only [GapSpace.preL, GapSpace.preE, val_bind, val_mapL, val_pure, g2]
  intro state
  have hs : state = (GapList.runS U (GapSpace.stepB E ω) (GapSpace.preL E ω n U xs).val adv i).val.1 := rfl
  rw [hs, pv]
  refine ⟨GapList.runS_nums (by omega) g0 hU hadv i, ?_⟩
  obtain ⟨s, -, h2⟩ := GapList.runS_state (B := GapSpace.stepB E ω) (T0 := (E.start (U + 1) ω (some (Gap.bot U) :: (cellsOf (startG n xs).val).map fun o => some (Gap.fill U o))).val) (t := i) (by omega) g0 hU hadv le_rfl
  have b := GapSpace.bridge_state (E := E) (ω := ω) (W₀ := (E.start (U + 1) ω (some (Gap.bot U) :: (cellsOf (startG n xs).val).map fun o => some (Gap.fill U o))).val) (av := Gap.advB U (GapList.advL (startG n xs).val adv)) s 0
  rw [Nat.zero_add] at b
  rw [h2, ← b]
  exact Words.stored_valid (a + 1) e (some (Gap.bot U) :: (cellsOf (startG n xs).val).map fun o => some (Gap.fill U o)) (slotN n + 1) (by rw [List.length_cons, List.length_map, g0.length_cells]) (U + 1) _
    (GapSpace.front_list_small fun v hv => hU v (g0.mem_cells hv)) (fun r => GapSpace.polOf_small ok r) (fun r => GapSpace.polOf_place (by omega) ok r) s words

end RangeLIS.PaperText
