import RangeLIS.PaperText.YGrowConst
import RangeLIS.PaperText.YGapSpaceSize

/-!
# `cor:growth` for the whole array with bounded memory (`thm:space`)

The structures of `thm_space_list` in the program of `YGrowDefs.lean`, with the memory.

**While one builds, both structures exist.** The old one is counted as `thm_space_list` counts it inside an operation. To this we add **all steps** of the build (`gtn`): reading the list from the layout, and the whole preprocessing of the new structure. A step makes at most a constant number of words (the cost model), so this is at least what the
build has written at any moment.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps RangeLIS.Gap
open RangeLIS.PaperText.XGap (Edit Near cellsOf startG editG)
open DynLIS.CubeOuter DirectLIS
open RangeLIS.Headline (cubeMemory)

namespace Cube.GrowList

/-- The parameters of `thm_space_list` for at most `N` places. -/
def spT (N : ℕ) : ℕ := side (slotN N + 1 + 3)
def spR (q N : ℕ) : ℕ := repetitions (slotN N + 1 + 3) q
def spW (N : ℕ) : ℕ := Shared.width (spT N) (spT N ^ 2)

/-- The structure of `thm_space_list` for at most `N` places. -/
def spE (q N : ℕ) : ChainOps (Space.State (Slow.Chain Words.BlockT)) (spT N ^ 2) (spR q N) := cubeSpace (spT N) (spT N ^ 2) (spR q N)

/-- The random words, and what the structure reads of them. -/
abbrev SpMem (q N : ℕ) : Type := Fin (spR q N) → Fin (2 ^ spW N)
def spO {q N : ℕ} (words : SpMem q N) : Tape (Shared.Scale (spT N ^ 2)) (spR q N) := DynLIS.Headline.ranks (spT N) (spT N ^ 2) words

/-- Words from single bits. -/
def wordsOf (q N : ℕ) : (Fin (spR q N * spW N) → Fin 2) ≃ SpMem q N := (rows (spR q N) (spW N)).trans (Equiv.arrowCongr (Equiv.refl _) finFunctionFinEquiv)

/-- One step for each of `k` random bits. -/
def readBits : ℕ → Steps Unit
  | 0 => return ()
  | k+1 => do tick; readBits k

theorem readBits_cost : ∀ k, (readBits k).cost = k
  | 0 => rfl
  | k+1 => by simp only [readBits, cost_bind, cost_tick, readBits_cost k]; omega

/-- **The structures of `thm_space_list`**, with one step for every random bit. -/
def spaceFam (U q : ℕ) : Fam where
  Mem N := SpMem q N
  St _ := Space.State (Slow.Chain Words.BlockT)
  need N := spR q N * spW N
  start N u xs := do
    readBits (spR q N * spW N)
    let p ← GapSpace.preL (spE q N) (spO (wordsOf q N u)) N U xs
    return (wordsOf q N u, p)
  step N words := GapSpace.stepB (spE q N) (spO words)

/-- **The memory of the structure for `N` places in the state `W` is at most `y`**: `W` is the state of `cubeSpace` after some assignments to some array, `cubeMemory` for these, with `slotN N + 2` cells for the new array, is at most `y`, and `cubeMemory` counts all that is stored in `W` (`Space.Recent`). -/
def MemLe (U q N : ℕ) (words : SpMem q N) (W : Space.State (Slow.Chain Words.BlockT)) (y : ℕ) : Prop :=
  ∃ (c' : List (Option ℤ)) (pol : List ℕ → ℕ × ℤ) (s' : ℕ), W = (Space.reached (spE q N) pol (spO words) s' ((spE q N).start (U + 1) (spO words) c').val []).1 ∧
    cubeMemory (spE q N) (U + 1) c' pol (spT N) words s' + (slotN N + 2) ≤ y ∧ Space.Recent (cubeSlow (spT N) (spT N ^ 2) (spR q N)) (spE q N) pol (spO words) (U + 1) c' s'

/-- The assignments to cells of an operation, with the layout `G`. -/
def cellOps (U : ℕ) (G : GapSt) (e : Edit) : List (ℕ × ℤ) := Gap.inner U ((editG G e).val.2.map GapList.up)

/-- **The memory between two operations** is at most `Y`: with the layout. -/
def MemAt (U q N : ℕ) (words : SpMem q N) (S : GapSt × Space.State (Slow.Chain Words.BlockT)) (Y : ℝ) : Prop := ∃ y : ℕ, MemLe U q N words S.2 y ∧ ((y + S.1.lay.cells : ℕ) : ℝ) ≤ Y

/-- **The memory inside the operation `e`** is at most `Y`, after each of its assignments: with the old layout, all that `editG` writes, the two lists of the assignments, and `z` words more. -/
def MemIn (U q N : ℕ) (words : SpMem q N) (S : GapSt × Space.State (Slow.Chain Words.BlockT)) (e : Edit) (z : ℕ) (Y : ℝ) : Prop := ∀ k ≤ (cellOps U S.1 e).length, ∃ y : ℕ,
  MemLe U q N words (Gap.seqS (GapSpace.stepB (spE q N) (spO words)) ((cellOps U S.1 e).take k) S.2 0).val.1 y ∧ ((y + (S.1.lay.cells + (editG S.1 e).cost + (2 * (cellOps U S.1 e).length + 2)) + z : ℕ) : ℝ) ≤ Y

/-- The bound for the memory, for a list of `m` places. -/
noncomputable def memB (K : ℝ) (C U n m : ℕ) : ℝ := K * (max n m : ℕ) * Real.log ((max n m : ℕ) + U) ^ C

/-- What the paper's bounds for `N` places give for `max(n, m)`. -/
theorem mem_bound {K₀ : ℝ} (hK : 0 ≤ K₀) {n : ℕ} (hn : 2 ≤ n) (C U : ℕ) {ℓ m : ℕ} (h : Near n ℓ m) :
    K₀ * (2 * ℓ : ℕ) * Real.log ((2 * ℓ : ℕ) + U) ^ C + ((ℓ / 2 + 1 : ℕ) : ℝ) * payB K₀ C U ℓ ≤ memB (2 * growK K₀ C) C U n m := by
  obtain ⟨h1, h2⟩ := h
  unfold memB payB growK
  have hM : 2 ≤ max n m := hn.trans (le_max_left _ _)
  generalize max n m = M at *
  have r1 : (ℓ : ℝ) ≤ 2 * M := by exact_mod_cast h2
  have r2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hn.trans h1
  have r3 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have r4 : ((ℓ / 2 + 1 : ℕ) : ℝ) ≤ 2 * M := by exact_mod_cast (by omega : ℓ / 2 + 1 ≤ 2 * M)
  obtain ⟨a1, a2, a3⟩ := log_eight hM U C (y := ((2 * ℓ : ℕ) : ℝ)) (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨b1, -, b3⟩ := log_eight hM U C (y := 4 * (ℓ : ℝ)) (by linarith) (by linarith)
  set L : ℝ := 4 ^ C * Real.log (M + U) ^ C
  have d1 : K₀ * (2 * ℓ : ℕ) * Real.log ((2 * ℓ : ℕ) + U) ^ C ≤ K₀ * (4 * M) * L := by
    have : ((2 * ℓ : ℕ) : ℝ) ≤ 4 * M := by push_cast; linarith
    gcongr
  have d2 : 8 * K₀ * Real.log (4 * ℓ + U) ^ C + 246 ≤ (8 * K₀ + 246) * L := by
    have : 8 * K₀ * Real.log (4 * ℓ + U) ^ C ≤ 8 * K₀ * L := by gcongr
    linarith
  have d3 : ((ℓ / 2 + 1 : ℕ) : ℝ) * (8 * K₀ * Real.log (4 * ℓ + U) ^ C + 246) ≤ 2 * M * ((8 * K₀ + 246) * L) := mul_le_mul r4 d2 (by positivity) (by linarith)
  have d4 : 0 ≤ (M : ℝ) * L := by positivity
  calc _ ≤ K₀ * (4 * M) * L + 2 * M * ((8 * K₀ + 246) * L) := add_le_add d1 d3
    _ ≤ 2 * (10 * K₀ + 247) * (M * L) := by nlinarith
    _ = _ := by ring

end Cube.GrowList

end RangeLIS.PaperText
