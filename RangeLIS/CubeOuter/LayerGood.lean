module

public import RangeLIS.CubeOuter.LayerProbe
public import RangeLIS.CubeOuter.LayerMove
public import RangeLIS.CubeOuter.LayerEvent

/-!
# One layer of pivots: the contract

`longGood`: `LongGood` and `PivotReads` for `layerOps`, from the contracts of the row trees (`TreeGood`, `Tree*.lean`) and of the legs of the pivots
(`LegsGoodS`, `Face*.lean`), and five statements about one column. The price depends on the prices of the two parts only, not on `T`, `n`, the
strip, or the programs. The operations are proved one by one in `LayerProbe`, `LayerMove` (`shift`, `admit`), `LayerShift` (nothing to do) and
`LayerEvent` (`build`, `event`); here their prices are put under one.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock CubeBlock.K3 O3

/-- All prices of a layer under one. -/
def O3.price (PL PT : Price) : {P : Price // ∀ n κ, cP PL PT n κ ≤ P.unit n κ ∧ cH PL PT n κ ≤ P.unit n κ ∧ c1 PL PT n κ + 2 ≤ P.unit n κ ∧
    cB PL PT n κ ≤ P.unit n κ ∧ cV PL PT n κ ≤ P.unit n κ ∧ PL.unit n 0 ≤ P.unit n 0 ∧ 1 ≤ P.unit n 0} := by
  have h1 : Cheap (c1 PL PT) := by unfold c1 cF; cheap
  have hW : Cheap (cW PL PT) := by unfold cW cF; cheap
  have h2 : Cheap (c2 PL PT) := by unfold c2 cS cW cF; cheap
  have hG : Cheap (cG PL PT) := by
    have : Cheap fun n κ => 2 * (lg n * (cW PL PT n κ + 1) + 1) :=
      (Cheap.const 2).mul' ((Cheap.lg.mul' (hW.add (Cheap.const 1))).add (Cheap.const 1))
    exact this
  have hP : Cheap (cP PL PT) := by
    have : Cheap fun n κ => 2 * c2 PL PT n κ + 2 * cW PL PT n κ := ((Cheap.const 2).mul' h2).add ((Cheap.const 2).mul' hW)
    exact this
  have hH : Cheap (cH PL PT) := by
    have : Cheap fun n κ => 1 + 2 * κ + (6 * c1 PL PT n κ + cG PL PT n κ + 3 * c2 PL PT n κ) :=
      ((Cheap.const 1).add ((Cheap.const 2).mul' Cheap.kappa)).add ((((Cheap.const 6).mul' h1).add hG).add ((Cheap.const 3).mul' h2))
    exact this
  have hB : Cheap (cB PL PT) := by
    have : Cheap fun n κ => PL.unit n 0 + 2 * c1 PL PT n κ + c2 PL PT n κ + 5 :=
      (((Cheap.unit PL (Cheap.const 0)).add ((Cheap.const 2).mul' h1)).add h2).add (Cheap.const 5)
    exact this
  have hV : Cheap (cV PL PT) := by
    have : Cheap fun n κ => PL.unit n 0 + 3 * c1 PL PT n κ + c2 PL PT n κ + 8 * lg (2 * n) + 6 :=
      ((((Cheap.unit PL (Cheap.const 0)).add ((Cheap.const 3).mul' h1)).add h2).add ((Cheap.const 8).mul' (Cheap.lg_mul 2))).add (Cheap.const 6)
    exact this
  have hL : Cheap fun n _ => PL.unit n 0 := Cheap.unit PL (Cheap.const 0)
  obtain ⟨P, h⟩ := ((((((hP.add hH).add (h1.add (Cheap.const 2))).add hB).add hV).add hL).add (Cheap.const 1))
  refine ⟨P, fun n κ => ?_⟩
  have a := h n κ
  have b := h n 0
  beta_reduce at a b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- One kept layer of a window: its operations meet their contract, for constants that depend only on those of the two parts below. -/
def longGood (hE : EndsStmt) (hR : RowsStmt) (hS : SweepStmt) (hX : ExternalStmt) (hK : SkipStmt) (PL PT : Price) :
    {P : Price // ∀ {σ τ : Type} (O : LegOps σ) (linv : σ → Win → Grid → List Point → ℕ → Prop) (E : TreeOps τ)
      (einv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop) (T n : ℕ) (l r : ℤ), TreeGood E einv PT → LegsGoodS O linv PL T n l r →
      LongGood (layerOps O E) (half O) (LayerInv O linv einv PL n l r) P T n l r ∧ PivotReads pivot (LayerInv O linv einv PL n l r) P n} := by
  obtain ⟨P, hP⟩ := O3.price PL PT
  refine ⟨P, fun {σ τ} O linv E einv T n l r hT hL => ⟨⟨fun h1 => ⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · intro w Y D d κ vals ps hY hs hlow hD hd hp hn hv hm
    obtain ⟨a, b⟩ := build_ok hT hR hE hL h1 hY hs hlow hD hd hp.1 hp.2 hn hv hm
    exact ⟨a, b.trans (Nat.mul_le_mul_right _ (hP n κ).2.2.2.1)⟩
  · intro s S κ h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro X' hX' e
      refine ⟨hX', ?_, h.newA, h.nums, h.numA, h.age, ?_, ?_, ?_⟩
      · simp only [e]; exact h.scene
      · simp only [e]; exact h.legs
      · simp only [e]; exact h.sees
      · simp only [e]; exact h.second
    · intro d j hd hj
      obtain ⟨a, b⟩ := probe_ok hT hR hE hS h hd hj
      exact ⟨a, b.trans (hP n κ).1⟩
    · intro D' hi I hm
      refine ⟨fun a b => keep_ok hT hE h hm.2.1 (level hK hm a b), fun dhi dnew hdh hdn => ?_⟩
      obtain ⟨a, b⟩ := shift_ok hT hR hE hS hX h hm hdh hdn
      exact ⟨a, b.trans (hP n κ).2.1⟩
    · intro d y hd hA hy hf
      obtain ⟨a, b⟩ := admit_ok hT h hd hA hy hf
      exact ⟨a, b.trans (Nat.mul_le_mul_right _ (hP n κ).2.2.1)⟩
    · intro d X' lo hi z add hd hA hz hf hv hstep
      obtain ⟨a, b, c, e⟩ := event_ok hT hR hE hL h1 h hd hA hz hf hv hstep
      exact ⟨a, b, c, e.trans (Nat.mul_le_mul_right _ (hP n κ).2.2.2.2.1)⟩
  · intro s S h
    refine ⟨h.scene.rows, fun t p e j pj hc => ?_⟩
    have hp := h.scene.piv p (List.mem_of_getElem? e)
    obtain ⟨a, b⟩ := (h.sees.legs t p e).2 j pj hc
    refine ⟨?_, b.trans (hP n 0).2.2.2.2.2.1⟩
    rw [show (half O s t j).val = _ from a]
    exact score_pts hp.2.2.1 hc.1 le_rfl hc.2
  · intro s S h t p e
    have ht := (List.getElem?_eq_some_iff.1 e).1
    simp only [pivot, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    refine ⟨?_, by have := (hP n 0).2.2.2.2.2.2; omega⟩
    rw [Array.getD_eq_getD_getElem?, at_arr h.sees.arr, e, Option.getD_some]

end DynLIS.CubeOuter
