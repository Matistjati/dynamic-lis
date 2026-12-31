import RangeLIS.Machine.CubeTree
import RangeLIS.Headline.CubeSpace

/-!
# `cubeSpace` translated: jobs from small environments, block operations made at the last argument

`Blocks.of_late`: in `Blocks.of o` the operations of the block `(n, l, r)` are made when the LAST argument is there. Otherwise the translator asks for the conditions of `o n l r` at
all `n`, `l`, `r`, which no machine can meet (`blocks_never` in `CubeNever.lean`): then every integer would have to fit into a word.

A job that is ordered (`Later.defer`) keeps the environment in which it is made. In `roundS`, `Space.startS` and `Space.stepS` this would be the whole old
state with the job before. So each job is ordered by a function of its own, whose arguments are what the job reads: `orderItem`, `orderFlip`, `orderRenew`
(`Slow.orderS`, for the build of a block, has this form already). The programs do not change: `roundS_small`, `startS_small`, `stepS_small` hold by `rfl`,
and the translator reads them in place of the definitions.
-/

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open RangeLIS.Corridor (Later)
open O7 (Blocks)

@[cert_eqn] theorem O7.Blocks.of_late {β : Type} {M R : ℕ} (o : ℕ → ℤ → ℤ → BlockOps β M R) : Blocks.of o =
    ⟨fun n l r ω p Z => (o n l r).build ω p Z, fun n l r s p z => (o n l r).probe s p z, fun n l r s f p q I => (o n l r).external s f p q I,
      fun n l r s f p z add => (o n l r).event s f p z add⟩ := rfl

namespace Slow

variable {β : Type} {M R : ℕ}

/-- Order one logged event. -/
def orderItem (O : Blocks β M R) (N B k : ℕ) (s : β) (e : Item) (rest : List Item) : Later (Stage β) := .defer (itemS O N B k s e rest)

/-- Order the turning of the log. -/
def orderFlip (s : β) (back : List Item) : Later (Stage β) := .defer (flipS s back)

@[cert_eqn] theorem roundS_small (O : Blocks β M R) (N B k E : ℕ) (j : Job β) : roundS O N B k E j = (do
    tick
    let j' : Job β := match j.now.take? with
      | none => j
      | some g => match g.rest, j.back with
        | e :: rest, back => ⟨orderItem O N B k g.st e rest, back⟩
        | [], [] => j
        | [], e :: back => ⟨orderFlip g.st (e :: back), []⟩
    let now ← Later.work E j'.now
    return ⟨now, j'.back⟩) := rfl

end Slow

namespace Space

variable {γ : Type} {M R : ℕ}

/-- Order the next structure. -/
def orderRenew (O : ChainOps γ M R) (ω : Tape (Shared.Scale M) R) (B : ℕ) (a : Arr) (log : List Op) : Later (γ × Arr) := .defer (renewS O ω B a log)

@[cert_eqn] theorem startS_small (O : ChainOps γ M R) (Q : Price) (c B : ℕ) (ω : Tape (Shared.Scale M) R) (a : Arr) : startS O Q c B ω a = (do
    tick
    let N ← lenL a
    let E ← budgetS Q N M B R c
    let g ← O.start B ω a
    let l ← replicateL (2 * M) ((0, 0) : Op)
    let ring ← toArrayL l
    return ⟨B, E, g, .making (orderRenew O ω B a []) a [], [], ring, 0⟩) := rfl

@[cert_eqn] theorem stepS_small (O : ChainOps γ M R) (ω : Tape (Shared.Scale M) R) (W : State γ) (op : Op) : stepS O ω W op = (do
    tick
    let r ← O.step ω W.serve op
    let ring ← writeA W.ring W.age op
    let next ← nextS O ω W.B W.budget W.age ring W.next
    if W.age + 1 = 2 * M then
      match next with
      | .running g a => return (⟨W.B, W.budget, g, .making (orderRenew O ω W.B a (op :: W.log)) a (op :: W.log), [], ring, 0⟩, r.2)
      | .making job a log => return (⟨W.B, W.budget, r.1, .making job a log, op :: W.log, ring, W.age + 1⟩, r.2)
    else return (⟨W.B, W.budget, r.1, next, op :: W.log, ring, W.age + 1⟩, r.2)) := rfl

end Space

end DynLIS.CubeOuter

set_option maxHeartbeats 1000000
set_option Elab.async false
high_field DynLIS.CubeBlock.K8.Parts.sel DynLIS.CubeBlock.K8.Parts.wave
own_group DynLIS.CubeBlock.legsOps.S DynLIS.CubeBlock.legsOps.W
half_domains_all
auto DynLIS.CubeOuter.cubeSlow
auto DynLIS.CubeOuter.spaceOps
