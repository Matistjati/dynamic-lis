import RangeLIS.Machine.CubeFinalKept

/-!
# The whole state can be stored

`data_rep`: the last step of `CubeFinalKept.lean`, for the chain of blocks and for `cubeSpace`. The steps of a job that are not yet paid are a number that has to be at most `lim`; in a large setting it is.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

unseal RangeLIS.Machine.C.Ordnode.ty RangeLIS.Machine.C.Ordnode.R RangeLIS.Machine.C.DynLIS.CubeOuter.Jump.ty RangeLIS.Machine.C.DynLIS.CubeOuter.Jump.R
unseal RangeLIS.Machine.C.DynLIS.CubeOuter.Slow.Item.ty RangeLIS.Machine.C.DynLIS.CubeOuter.Slow.Item.R RangeLIS.Machine.C.DynLIS.CubeOuter.Slow.Row.ty RangeLIS.Machine.C.DynLIS.CubeOuter.Slow.Row.R
unseal RangeLIS.Machine.C.DynLIS.CubeOuter.Slow.Stage.ty RangeLIS.Machine.C.DynLIS.CubeOuter.Slow.Stage.R RangeLIS.Machine.C.DynLIS.CubeOuter.Slow.Job.ty RangeLIS.Machine.C.DynLIS.CubeOuter.Slow.Job.R
unseal RangeLIS.Machine.C.DynLIS.CubeOuter.Slow.Slot.ty RangeLIS.Machine.C.DynLIS.CubeOuter.Slow.Slot.R RangeLIS.Machine.C.DynLIS.CubeOuter.Slow.Chain.ty RangeLIS.Machine.C.DynLIS.CubeOuter.Slow.Chain.R
unseal RangeLIS.Machine.C.DynLIS.CubeOuter.Space.Next.ty RangeLIS.Machine.C.DynLIS.CubeOuter.Space.Next.R RangeLIS.Machine.C.DynLIS.CubeOuter.Space.State.ty RangeLIS.Machine.C.DynLIS.CubeOuter.Space.State.R

namespace RangeLIS.Machine.CubeFinal

open V Filter
open DynLIS.CubeOuter
open DynLIS.CubeOuter.Words (BlockT)

variable {B H A' : ℤ} {E J : ℕ}

theorem tails_rep : ∀ t : Ordnode ℤ, Rep (fun σ => C.Ordnode.ty σ (Ty.int σ)) t
  | .nil => constant _ fun _ _ => rfl
  | .node s l y r => by parts [Rep.nat s, tails_rep l, Rep.int y, tails_rep r]

theorem jump_rep : ∀ I : Jump, Rep C.DynLIS.CubeOuter.Jump.ty I
  | ⟨a, b⟩ => by parts [Rep.int a, into_rep b]

theorem item_rep : ∀ e : Slow.Item, Rep C.DynLIS.CubeOuter.Slow.Item.ty e
  | .inner t x v add => by parts [tails_rep t, Rep.nat x, Rep.int v, Rep.bool add]
  | .outer t t' I add => by parts [tails_rep t, tails_rep t', jump_rep I, Rep.bool add]

theorem row_rep : ∀ t : Slow.Row, Rep C.DynLIS.CubeOuter.Slow.Row.ty t
  | .cell o => by parts [into_rep o]
  | .pair h l r => by parts [Rep.nat h, row_rep l, row_rep r]

theorem stageS_rep : ∀ {g : Slow.Stage BlockT}, Words.stage B H A' g → Rep (fun σ => C.DynLIS.CubeOuter.Slow.Stage.ty σ (blockTy σ)) g
  | ⟨a, b⟩, h => by parts [block_rep h.1, Rep.list (l := b) fun x _ => item_rep x]

theorem job_rep : ∀ {j : Slow.Job BlockT}, Words.job B H A' j → Rep (fun σ => C.DynLIS.CubeOuter.Slow.Job.ty σ (blockTy σ) clK) j
  | ⟨a, b⟩, h => by parts [Rep.later clK (d := a) (stageS_rep h.1), Rep.list (l := b) fun x _ => item_rep x]

theorem slot_rep : ∀ {s : Slow.Slot BlockT}, Words.slot B H A' s → Rep (fun σ => C.DynLIS.CubeOuter.Slow.Slot.ty σ (blockTy σ) clK) s
  | ⟨a, b, c, d⟩, h => by parts [block_rep h.1, row_rep b, Rep.nat c, job_rep h.2.2.2]

theorem chain_rep : ∀ {g : SlowState}, Words.chain B H A' E g → Rep slowTy g
  | ⟨a, b, c, d, e⟩, h => by
    parts [Rep.nat a, Rep.nat b, Rep.array (a := c) fun o _ => into_rep o, Rep.array (a := d) fun t _ => tails_rep t, Rep.array (a := e) fun o m => Rep.opt fun s hs => slot_rep (h.2.2.2.2 o m s hs)]

theorem cellsL_rep (a : DynLIS.Arr) : Rep (fun σ => (Ty.int σ).opt.list) a := Rep.list fun o _ => into_rep o

theorem op_rep (o : ℕ × ℤ) : Rep (fun σ => (Ty.nat σ).prod (Ty.int σ)) o := (Rep.nat o.1).prod (Rep.int o.2)

theorem next_rep : ∀ {x : Space.Next SlowState}, Words.next B H A' E x → Rep (fun σ => C.DynLIS.CubeOuter.Space.Next.ty σ (slowTy σ) dlK) x
  | .making job a log, h => by
    have r : Rep (fun σ => (slowTy σ).prod (Ty.int σ).opt.list) job.result := (chain_rep h.1.1).prod (cellsL_rep _)
    parts [Rep.later dlK r, cellsL_rep a, Rep.list (l := log) fun o _ => op_rep o]
  | .running g a, h => by parts [chain_rep h.1, cellsL_rep a]

theorem state_rep : ∀ {W : CubeState}, Words.state B H A' E J W → Rep (fun σ => C.DynLIS.CubeOuter.Space.State.ty σ (slowTy σ) dlK) W
  | ⟨a, b, c, d, e, f, g⟩, h => by parts [Rep.nat a, Rep.nat b, chain_rep h.2.2.1, next_rep h.2.2.2.1, Rep.list (l := e) fun o _ => op_rep o, Rep.array (a := f) fun o _ => op_rep o, Rep.nat g]

/-- **The data between two assignments can be stored in every large setting.** -/
theorem data_rep (T R : ℕ) {W : CubeState} (h : Words.state B H A' E J W) : ∀ᶠ σ in big, ∃ v, DataR σ (T, R, W) v := by
  filter_upwards [(Rep.nat T).prod ((Rep.nat R).prod (state_rep h))] with σ ⟨v, hv⟩
  exact ⟨v, hv 0⟩

end RangeLIS.Machine.CubeFinal
