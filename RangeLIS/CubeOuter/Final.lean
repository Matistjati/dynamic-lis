module

public import RangeLIS.CubeOuter.Algorithm
public import RangeLIS.CubeBlock.BlockAssembly
public import RangeLIS.CubeBlock.FaceLegsMain
public import RangeLIS.CubeBlock.FaceShortMain
public import RangeLIS.CubeOuter.CalmGood
public import RangeLIS.CubeOuter.CutWin
public import RangeLIS.CubeOuter.CutGood
public import RangeLIS.CubeOuter.LayerGood
public import RangeLIS.CubeOuter.ShortGood
public import RangeLIS.CubeOuter.TreeGood
public import RangeLIS.CubeOuter.EventMain
public import RangeLIS.CubeOuter.ChainGood

/-!
# The program `cubeOps` satisfies the contract of the chain, without hypotheses

Here they are put together. The price `P` does not depend on `T`, `M`, `R`, `n` or the block.

Each such result is a definition and not a theorem `∃ P, …`: it gives the price together with the proof of the contract. So the price is a number
that can be computed: `cube_good_e`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open CubeBlock

/-- The scores inside a block, with values and steps. -/
def inner_good : Σ' PL : Price, {PS : Price // ∃ (linv : ℕ → ℕ → ℤ → ℤ → _ → Win → DirectLIS.Grid → List WaveLIS.Point → ℕ → Prop)
    (sinv : ℕ → ℕ → ℤ → ℤ → _ → Win → DirectLIS.Grid → ℕ → Prop), ∀ (T n : ℕ) (l r : ℤ),
    LegsGoodS (legsAt T n l r) (linv T n l r) PL T n l r ∧ ShortGoodS (shortsAt n l r) (sinv T n l r) PS T n l r} := by
  obtain ⟨R, hs⟩ := sideGood'
  obtain ⟨PL, hL⟩ := faceLegs _ R
  obtain ⟨_, hD⟩ := domGood
  obtain ⟨_, hT⟩ := stripGood hD (toggleStmt unitStmt)
  obtain ⟨PS, hS⟩ := faceShort hT unitStmt (toggleStmt unitStmt)
  refine ⟨PL, PS, ?_⟩
  obtain ⟨_, hs⟩ := hs
  exact ⟨_, _, fun T n l r => ⟨hL _ hs T n l r, hS T n l r⟩⟩

/-- A block, with its local events. -/
def block_good : Σ' P : Price, {Q : Price // ∀ M R T c : ℕ, ∃ inv : ℕ → ℤ → ℤ → BlockInv _ M R, ∀ (n : ℕ) (l r : ℤ),
    BlockCalm (blockAt M R T c n l r) (inv n l r) P T c n l r ∧ BlockEvent (blockAt M R T c n l r) (inv n l r) Q T c n l r} := by
  obtain ⟨PL, PS, hin⟩ := inner_good
  obtain ⟨PE, hE⟩ := treeGood
  obtain ⟨PC, hC⟩ := cutterGood
  obtain ⟨P₃, h₃⟩ := longGood endsStmt rowsStmt sweepStmt externalStmt skipStmt PL PE
  obtain ⟨P₄, h₄⟩ := shortPartGood hE skipStmt PS
  obtain ⟨P₂, h₂⟩ := tableGood hitStmt loadStmt
  obtain ⟨P₁, h₁⟩ := calmGood stripStmt hitStmt loadStmt pivotStmt PC P₃ P₃ P₄
  obtain ⟨Q, hQ⟩ := eventGood sweepStmt keyStmt floorStmt hitStmt loadStmt pivotStmt P₁ P₂ P₃ P₄
  refine ⟨P₁, Q, fun M R T c => ?_⟩
  obtain ⟨linv, sinv, hin⟩ := hin
  refine ⟨fun n l r => blockInv (tabInv M) (O3.LayerInv (legsAt T n l r) (linv T n l r) treeInv PL n l r)
    (shortInv (sinv T n l r) treeInv n l r) T c l r, fun n l r => ?_⟩
  obtain ⟨a, b⟩ := h₃ _ _ treeOps treeInv T n l r hE (hin T n l r).1
  have s := h₄ _ _ T n l r (hin T n l r).2
  have calm := fun ev => h₁ (M := M) (R := R) cutter (longAt T n l r) O3.pivot (shortAt n l r) (O3.half (legsAt T n l r)) _ _ ev T c n l r (hC M R) a b s
  exact ⟨calm _, hQ (kitAt M R T c n l r) _ _ _ T c n l r rfl (calm _) (h₂ _ _ T M l r) a s⟩

/-- **The program satisfies the contract of the chain.** -/
def cube_good : {P : Price // ∀ T M R : ℕ, ChainGood (cubeOps T M R) P T 1} := by
  obtain ⟨P, Q, h⟩ := block_good
  obtain ⟨S, hS⟩ := chainGood coverStmt P Q
  refine ⟨S, fun T M R => ?_⟩
  obtain ⟨inv, h⟩ := h M R T 1
  exact hS _ inv T 1 (fun n l r => (h n l r).1) fun n l r => (h n l r).2

/-- **The power of the logarithm in this price is 44.** The kernel computes it from the definition of `cube_good`. -/
theorem cube_good_e : cube_good.1.e = 44 := by decide +kernel

end DynLIS.CubeOuter
