import RangeLIS.Machine.BlocksSafeK6g

/-!
# The kernels of a strip: how long the lists are that an operation returns

A later part counts these lists on the machine (`sel_build`, `sel_strip` ask that their length fits). For any points:

* `build_few`: a new strip returns at most two cells for each point.
* `toggle_few`: a change returns at most `2 B + 4` moves and at most `2 B + 4` cells, one for each row of its box.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS RangeLIS.Steps

variable {σ : Setting} {A B X Y : ℤ}

theorem build_few (n : ℕ) (X Y : ℤ) (p q : ℤ → Run ℤ) (Z : List WaveLIS.Point) : ((stripOps domOps).build n X Y p q Z).val.2.length ≤ 2 * Z.length := by
  simp only [stripOps, val_bind, val_pure]
  exact DynLIS.CubeBlock.K6.stat_length _ X Y p q _ 0 X Z le_rfl

/-- Few moves and few cells. -/
def Few (B : ℤ) (m : DynLIS.CubeBlock.K6.Moves × Cells) : Prop := (m.1.length : ℤ) ≤ 2 * B + 4 ∧ (m.2.length : ℤ) ≤ 2 * B + 4

theorem patch_few (old new : ℤ → ℤ → Run ℤ) (r₀ r₁ s₀ s₁ : ℤ) (w : CellSum) (h : (((r₁ + 1) - (r₀ - 1)).toNat : ℤ) ≤ 2 * B + 4) : Few B (DynLIS.CubeBlock.K6.patch domOps old new r₀ r₁ s₀ s₁ w).val.2 := by
  have a := DynLIS.CubeBlock.K6.rows_length old (s₀ - 1) (s₁ + 1) _ (r₀ - 1) (r₁ + 1) le_rfl
  simp only [DynLIS.CubeBlock.K6.patch, val_bind, val_pure, val_filterL, val_traverseL, val_mapL, Few, List.length_map]
  refine ⟨le_trans (Nat.cast_le.2 (List.length_filter_le _ _)) ?_, ?_⟩
  · rw [List.length_map]; omega
  · omega

theorem newKer_few {n : ℕ} (hX : |X| ≤ B) (hY : |Y| ≤ B) (z : WaveLIS.Point) (leaf : Bool) (d : ℤ) (p q : ℤ → Run ℤ) (w : CellSum) (L R LT RB : Option CellSum) : Few B (DynLIS.CubeBlock.K6.newKer domOps n X Y z leaf d p q w L R LT RB).val.2 := by
  have a := DynLIS.CubeBlock.K3.first_near (fun s => do let x ← p s; return decide (x < z.1)) (-X) Y
  have b := DynLIS.CubeBlock.K3.first_near (fun s => do let x ← p s; return decide (z.2 ≤ x + s)) (-X) Y
  have x := abs_le.1 hX
  have y := abs_le.1 hY
  simp only [DynLIS.CubeBlock.K6.newKer, val_bind, val_ite]
  split_ifs
  all_goals exact patch_few _ _ _ _ _ _ _ (by omega)

theorem togT_few {n : ℕ} (hX : |X| ≤ B) (hY : |Y| ≤ B) (p q : ℤ → Run ℤ) (z : WaveLIS.Point) (l r : ℤ) (T : DynLIS.CubeBlock.K6.Tree CellSum) : Few B (DynLIS.CubeBlock.K6.togT domOps n X Y p q z l r T).val.2 := by
  rw [DynLIS.CubeBlock.K6.togT]
  simp only [val_bind]
  split
  · simp only [val_ite]
    split_ifs
    all_goals
      simp only [val_bind, val_pure, DynLIS.CubeBlock.K6.newKers]
      exact newKer_few hX hY ..
  · simp only [val_bind, val_pure, DynLIS.CubeBlock.K6.newKers]
    exact newKer_few hX hY ..

/-- **The answer of a change is short.** -/
theorem toggle_few {S : DynLIS.CubeBlock.K6.Strip CellSum} (h : DynLIS.CubeBlock.K6.Held B A S) (z : WaveLIS.Point) : Few B ((stripOps domOps).toggle S z).val.2 := by
  obtain ⟨n, X, Y, p, q, T⟩ := S
  obtain ⟨⟨-, h2, h3, -, -, -⟩, -⟩ := h
  exact togT_few h2 h3 p q z 0 X T

end RangeLIS.Machine.BlocksSafe
