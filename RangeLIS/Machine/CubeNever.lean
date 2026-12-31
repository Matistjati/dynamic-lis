import RangeLIS.Machine.CubeOrder
import RangeLIS.Machine.BlocksTest

/-!
# Two conditions that no machine satisfies, and how the translation avoids them

**`blocks_never`**: the operations of a block `(l, r]` of an array of length `n` cannot be right for ALL `n`, `l`, `r`: the width `r - l` has to fit into a word. In `Blocks.of` (`CubeOuter`) these operations are made as soon as
`n`, `l`, `r` are known, and then the translator asks for their conditions at all `n`, `l`, `r`. So `Blocks.of_late` (`CubeOrder.lean`) tells it to make them only when the last argument is there.

**`entry_never`**: why the entries of `treeOps` have a domain of their own (`Setting.At`, `CubeTree.lean`). The entry function of a short part (`O4.entryE`) asks the profile at `v - 1`. If the profile is known to be right only at
numbers of at most half a word, the entry cannot be right at ALL numbers `v`, `j` of at most half a word. If the translation asked for this whenever a short part is built, the condition of the preparation would be false on every
machine. With the domain `σ.At` it is not asked at the smallest of these numbers.

NOT said here: that the conditions with the right domains hold (they do: `block_make` in `CubeSafeEvent.lean`, `part_build` in `CubeSafePartReal.lean`). `entry_never` speaks of the entry alone; that `O4.build.Safe` with the larger
domain contains it is read off its definition.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open DynLIS.CubeOuter

theorem blocks_never {σ : Setting} {Mc : Final.Machine} (m : Sim.Matches σ Mc) {M R T c : ℕ} {D₀ D₁ D₂} : ¬ ∀ (n : ℕ) (l r : ℤ), C.DynLIS.CubeOuter.blockAt.Safe σ M R T c n l r D₀ D₁ D₂ := fun h => by
  have h1 := h 0 0 ((2 ^ Mc.L : ℕ) : ℤ)
  unfold C.DynLIS.CubeOuter.blockAt.Safe C.DynLIS.CubeOuter.kitAt.Safe C.DynLIS.CubeOuter.longAt.Safe C.DynLIS.CubeOuter.legsAt.Safe C.DynLIS.CubeBlock.legOps.Safe C.DynLIS.CubeBlock.K9.frame.Safe at h1
  have h2 := h1.1
  simp only [sub_zero] at h2
  have h3 : σ.fits ((2 ^ Mc.L : ℕ) : ℤ) := by tauto
  exact absurd (m.fits _ h3) (by rw [Int.natAbs_natCast]; exact lt_irrefl _)

theorem entry_never {σ : Setting} {M : Final.Machine} (m : Sim.Matches σ M) {τ : Type} (O : ShortOps τ) (d : ℤ → Steps ℤ) (s : τ) (D₀ : Win → List WaveLIS.Point → Prop) (D₁ : τ → ℤ → ℤ → Prop)
    (D₂ : τ → WaveLIS.Point → Bool → Prop) : ¬ ∀ v j : ℤ, σ.Half v ∧ σ.Half j → C.DynLIS.CubeOuter.O4.entryE.Safe σ τ O d s v j D₀ D₁ D₂ fun z => σ.Half z := fun h => by
  have b : σ.Half (-((2 ^ (σ.L / 2) : ℕ) : ℤ)) := Or.inl (by rw [Int.natAbs_neg, Int.natAbs_natCast])
  have := m.half_iff.1 ((h _ _ ⟨b, b⟩).2.1 le_rfl)
  omega

end RangeLIS.Machine
