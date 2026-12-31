import RangeLIS.Machine.CubeStartSafe
import RangeLIS.Machine.CubeSafeSlow

/-!
# The blocks of `cubeSpace` may be called where the chain calls them

**`slowStep_of`**: the condition of an assignment of `cubeSlow` follows from a theorem about `Slow.assignS` with abstract blocks, `ChainStep.assign_safe` (`CubeSafeAssign.lean`). What such a theorem may assume of the blocks is
`BlocksSafe.Chain`; it is shown here for the real blocks, for every tape, with the invariant `Keep` (`Held` for the block number `k`), from `Ground` and the statements about one block: `held_clocked` (`CubeSafeTidyBlock.lean`),
`block_build`, `block_external` (`CubeSafeCalm.lean`), `block_make`, `block_event` (`CubeSafeEvent.lean`).

NOT said here: that a state of the program has the invariants that `assign_safe` asks for.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.CubeSafe

open DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open DynLIS.CubeOuter.O7 (bd readS findS TailOk strip Blocks)
open BlocksSafe (Room Far)
open Words (BlockT whole)

variable {σ : Setting} {T M R N b : ℕ} {ω : Tape (Shared.Scale M) R}

/-- The invariant of the blocks. -/
abbrev Keep (T M R N b : ℕ) (k : ℕ) (X : Grid) (j : ℕ) (s : BlockT) : Prop := Held T M R (whole N M b) b (bd N M k) (bd N M (k + 1)) (5 * (whole N M b : ℤ)) X j s

theorem reads_tails {t : Ordnode ℤ} (ht : Words.Tails b t) : Reads (5 * (whole N M b : ℤ)) (readS t) := fun i => (Words.readS_small ht i).trans (by unfold whole; push_cast; omega)

theorem half_of (G : Ground σ T M R N b) {i : ℤ} (hi : |i| ≤ b) : σ.Half i := by
  have := G.room.lin.1
  have h := G.room.one
  refine BlocksSafe.half_in ?_
  have e : K9.cap (whole N M b + 1) (whole N M b) = 280 * ((whole N M b : ℤ) + 1) ^ 3 := Words.inner_eq _
  have p : ((whole N M b : ℤ) + 1) ≤ ((whole N M b : ℤ) + 1) ^ 3 := le_self_pow₀ (by omega) (by norm_num)
  have w : (b : ℤ) ≤ whole N M b := by unfold whole; push_cast; omega
  omega

/-- The condition of an assignment of `cubeSlow` is one of `Slow.assignS`, whose domains fit the statements about one block. -/
theorem slowStep_of (G : Ground σ T M R N b) {g : SlowState} {op : Op}
    (key : ∀ D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ D₉ E₀ E₁ E₂ E₃ Dω, BlocksSafe.Chain σ (Blocks.of (blockAt M R T 1)) ω T N b (Keep T M R N b) D₂ D₅ D₉ E₀ E₃ → (∀ x y, D₀ x y → Dω x y) →
      C.DynLIS.CubeOuter.Slow.assignS.Safe σ BlockT M R (Blocks.of (blockAt M R T 1)) T ω g op D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ D₉ E₀ E₁ E₂ E₃ Dω) : slowStep σ T M R ω g op := by
  unfold slowStep slowStepOf
  intros
  refine key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨held_clocked G.one G.le Ground.wide, ?_, ?_, ?_, ?_, ?_⟩ fun _ _ _ => trivial
  · intro _ _ _ _ i hi; exact half_of G hi
  · intro _ _ _ _ i hi; exact half_of G hi
  · intro k a t ha ht
    refine ⟨?_, ?_⟩
    · intros; exact block_make (G.spot k) G.steps
    · intros; exact block_start G ha k ht ω trivial trivial
  · intro k X j s t t' I h hj ht ht' hI
    refine ⟨?_, ?_⟩
    · intros; exact block_make (G.spot k) G.steps
    · intros; exact block_external (G.spot k) (reads_tails ht) (reads_tails ht') (Words.findS_near b) (Ground.wide.jump hI) h hj trivial trivial trivial trivial
  · intro k X X' j s t z add h hj ht hz st
    refine ⟨?_, ?_⟩
    · intros; exact block_make (G.spot k) G.steps
    · intros; exact block_event (G.spot k) (reads_tails ht) (Words.findS_near b) hj hz st h trivial trivial trivial trivial

end RangeLIS.Machine.CubeSafe
