import RangeLIS.Machine.CubeSafeEvent
import RangeLIS.Machine.CubeSafeChain

/-!
# The conditions of the preprocessing of `cubeSlow` hold

`Ground σ T M R N b`: the machine is large enough for `N` cells, values up to `b`, blocks of `M` cells and `R` repetitions. A fixed polynomial in the sizes is at most `Far σ = 2 ^ (L / 2)`, and `M` counted steps are allowed.
`Ground.spot`: then every block of the chain has the hypotheses `Spot` of the statements about one block.

**`slowStart_safe`**: the condition of the start of `cubeSlow`, for every array with values up to `b` and every tape. Its hypothesis `cost` says that each block that is ordered costs at most `lim` steps; on a good tape this is
`Jobs.make_cheap` (`CubeJobs.lean`), on a bad tape nothing is known about it. The start of `cubeSpace` (`StartSafe`) follows with `spaceStart_upto`; that is not done here.

The statements about one block that are used, `block_make` and `block_build`, are proved in `CubeSafeEvent.lean` and `CubeSafeCalm.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.CubeSafe

open DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open DynLIS.CubeOuter.O7 (bd readS TailOk strip Blocks)
open DynLIS.CubeOuter.Slow (Row cellsOf)
open BlocksSafe (Room Far)
open Words (BlockT whole)

variable {σ : Setting} {T M R N b : ℕ}

/-- **The machine is large enough** for `N` cells, values up to `b`, blocks of `M` cells and `R` repetitions. -/
structure Ground (σ : Setting) (T M R N b : ℕ) : Prop where
  one : 1 ≤ T
  le : T ≤ M
  room : Room σ (K9.cap (whole N M b + 1) (whole N M b)) (K9.grown (whole N M b + 1) (whole N M b) T)
  walk : 2 ^ 20 * ((R + 1 : ℤ) * (2 * M * (Nat.log 2 M + 1) + 1)) ≤ Far σ
  /-- `O6.fuelOf` computes a logarithm with counted steps, at most `M` of them -/
  steps : M ≤ σ.lim

namespace Ground

variable (G : Ground σ T M R N b)
include G

omit G in
theorem wide : Words.Wide N M b (5 * (whole N M b : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩ <;> (simp only [whole]; push_cast; omega)

theorem spot (k : ℕ) : Spot σ T M R (whole N M b) b (bd N M k) (bd N M (k + 1)) (5 * (whole N M b : ℤ)) := by
  have h1 := O7.bd_step N M k
  have h2 := O7.bd_range (N := N) (k := k) (G.one.trans G.le)
  have h3 := O7.bd_range (N := N) (k := k + 1) (G.one.trans G.le)
  exact ⟨Words.site G.one G.le wide k, ⟨by unfold whole; omega, h1.1, by unfold whole; omega, by unfold whole; omega⟩, le_rfl, G.room, G.walk⟩

end Ground

variable {X d : ℕ} {ω : Tape (Shared.Scale M) R} {a : DynLIS.Arr} {t : Ordnode ℤ}

/-- **The build of one block**, for every array and every tape. -/
theorem block_start (G : Ground σ T M R N b) (ha : Words.Okay N b a) (k : ℕ) (ht : Words.Tails b t) (ω : Tape (Shared.Scale M) R) :
    Own.blockBuild σ M R T 1 (whole N M b) (bd N M k) (bd N M (k + 1)) ω (readS t) (strip a (bd N M k) (bd N M (k + 1))) := by
  have hs : Sorted (strip a (bd N M k) (bd N M (k + 1))) := (point_sorted a 0).filter _
  have hv : Words.Vals b (bd N M k) (bd N M (k + 1)) (strip a (bd N M k) (bd N M (k + 1))) := fun z hz _ _ => ha.vals _ (O7.value_mem (List.mem_filter.1 hz).1)
  have hd : Reads (5 * (whole N M b : ℤ)) (readS t) := fun i => (Words.readS_small ht i).trans (by unfold whole; push_cast; omega)
  have e : (strip a (bd N M k) (bd N M (k + 1))).filter (fun z => decide (bd N M k < z.1 ∧ z.1 ≤ bd N M (k + 1))) = strip a (bd N M k) (bd N M (k + 1)) := by
    unfold strip; rw [List.filter_filter]; simp
  have := block_build (G.spot k) hd ω hs hv
  rwa [e] at this

/-- The profile before a block, as `Slow.startS` makes it, has values of the array. -/
theorem tails_of (ha : Words.Okay N b a) {y : ℤ} (ht : TailOk a y t) : Words.Tails b t :=
  ⟨ht.valid, fun v hv => ha.vals v (DynLIS.CubeOuter.O7.mem_tailsAt (ht.eq ▸ hv))⟩

/-- **Preprocessing of `cubeSlow`.** -/
theorem slowStart_safe (G : Ground σ T M R N b) (S : ChainRoom σ X a N M b (Nat.log 2 M + 1)) (ha : Words.Okay N b a)
    (hE : cubePrice.c * (Nat.log 2 (N + M + b + 3 + 2) + 1) ^ cubePrice.e * ((R + 1) * (R + 1) * (1 + 1)) ≤ X)
    (cost : ∀ k ≤ N / M, ∀ t, TailOk a (bd N M k) t → ∀ row, Row.Is (Nat.log 2 M + 1) row (k * M) (cellsOf a ((k + 1) * M)) → (Slow.makeS (Blocks.of (blockAt M R T 1)) ω N b k row t).cost ≤ σ.lim) :
    slowStart σ T M R b ω a := by
  unfold slowStart slowStartOf
  intros
  refine slowStart_upto S (by decide) hE (fun _ _ _ => trivial) fun k hk t ht => ⟨?_, cost k hk t ht⟩
  refine ⟨?_, ?_⟩
  · intros
    exact block_make (G.spot k) G.steps
  · intros
    exact block_start G ha k (tails_of ha ht) ω trivial trivial

end RangeLIS.Machine.CubeSafe
