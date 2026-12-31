import RangeLIS.Machine.CubeSafeCalmFound
import RangeLIS.Machine.BlocksTest

/-!
# An example for the calm operations of a block

On the machine `testMachine` (words of 1024 bits, `test_matches`): the block `(0, 4]` with four points, `T = 2`, `M = 4`, one repetition, `n = 12`, values up to 3, every tape. `TestO5.safe`: the hypotheses `Spot`, `Reads`, `Held` hold there, so build, probe
and a change of the profile are safe. The `#guard`: the block has two rooms, with two layers and one short window. It says nothing about other inputs.

`held_first`: a block that was just built is `Held`, for every tape; it uses `room_new` (`CubeSafeTidy.lean`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open BlocksSafe (Room Far)
open Words (BlockT)

theorem held_first {T M R n b : ℕ} {l r B : ℤ} {Y : Grid} (S : Words.Site T M n b l r B) (ω : Tape (Shared.Scale M) R) (d : ℤ → Run ℤ) (hY : Sorted Y) (hv : Words.Vals b l r Y) :
    Held T M R n b l r B Y 0 ((blockAt M R T 1 n l r).build ω d (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r))).val := by
  have f := Words.build_fine (K := (⟨cutter, longAt T n l r, O3.pivot, shortAt n l r, tableOps M _ _⟩ : Kit BlockT _ _ M R)) (c := 1) rfl rfl rfl rfl S ω d hY hv
  refine ⟨f, fun Q hQ ρ hρ => ?_⟩
  obtain ⟨c1, c2, -⟩ := Words.cut_strip (c := 1) S ω hY
  have room := fun x hx => (Words.mkRoom_fine (K := (⟨cutter, longAt T n l r, O3.pivot, shortAt n l r, tableOps M _ _⟩ : Kit BlockT _ _ M R)) (c := 1) S rfl rfl ω hY hv d (x := x) hx).1
  have new := room_new S ω hY d
  change Q ∈ (O5.build (⟨cutter, longAt T n l r, O3.pivot, shortAt n l r, tableOps M _ _⟩ : Kit BlockT _ _ M R) T 1 ω d (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r))).val at hQ
  simp only [O5.build, val_bind, val_traverseL] at hQ
  generalize (cutter T 1 ω (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r))).val = xs at *
  have ew : (xs.map fun x => (O5.mkRoom (⟨cutter, longAt T n l r, O3.pivot, shortAt n l r, tableOps M _ _⟩ : Kit BlockT _ _ M R) d x).val).map DynLIS.CubeOuter.Room.win = xs.map WinData.win := by
    rw [List.map_map]; exact List.map_congr_left room
  have t := ((Words.tableOk.2 _ _ T M l r Y _ hY S.one S.le S.lr S.width (ew ▸ c1) (ew ▸ c2)).1).1.1.2.2.2
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((t ρ).2 ⟨Q, hQ, hρ⟩)
  exact (new x hx).2.2.2.2

namespace TestO5

def pts : Grid := [(1, 1), (2, 3), (3, 2), (4, 3)]
def before : ℤ → Run ℤ := fun i => return if 0 ≤ i then 1 else 0
def after : ℤ → Run ℤ := fun _ => return 0
def tape : Tape (Shared.Scale 4) 1 := fun _ _ => 0

abbrev big : Setting := testSetting

theorem far : (2 : ℤ) ^ 200 ≤ Far big := pow_le_pow_right₀ (by norm_num) (by decide)

theorem spot : Spot big 2 4 1 12 3 0 4 20 := by
  have g : K9.cap ((12 : ℕ) + 1) 12 = 615160 := by norm_num [K9.cap]
  have g' : K9.grown ((12 : ℕ) + 1) 12 2 ≤ 2 ^ 30 ∧ 0 ≤ K9.grown ((12 : ℕ) + 1) 12 2 := by norm_num [K9.grown, K9.cap, K8.step]
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩, by decide, ⟨?_, ?_, g'.2, ?_⟩, ?_⟩
  · by_contra c
    exact test_top fun z => by
      by_contra h
      exact c ⟨z, by simpa using h⟩
  · rw [g]; norm_num
  · refine le_trans ?_ far
    rw [g]
    calc (2 : ℤ) ^ 20 * (615160 + 1) ^ 4 * (K9.grown ((12 : ℕ) + 1) 12 2 + 1) ≤ 2 ^ 20 * (615160 + 1) ^ 4 * (2 ^ 30 + 1) := mul_le_mul_of_nonneg_left (by have := g'.1; omega) (by norm_num)
      _ ≤ 2 ^ 200 := by norm_num
  · refine le_trans ?_ far
    have : Nat.log 2 4 = 2 := by decide
    rw [this]; norm_num

theorem before_reads : Reads 20 before := fun i => by unfold before; simp only [val_pure]; split_ifs <;> decide
theorem after_reads : Reads 20 after := fun _ => by unfold after; simp only [val_pure]; decide

/-- The block after its build. -/
def block : BlockT := ((blockAt 4 1 2 1 12 0 4).build tape before (pts.filter fun z => decide (0 < z.1 ∧ z.1 ≤ 4))).val

theorem sorted : Sorted pts := by unfold Sorted pts; decide
theorem vals : Words.Vals 3 0 4 pts := by unfold Words.Vals pts; decide
theorem held : Held 2 4 1 12 3 0 4 20 pts 0 block := held_first spot.site tape before sorted vals

/-- **Build, probe and a change of the profile are safe in the example**, and the profile does change. -/
theorem safe : Sim.Matches testSetting testMachine ∧ Own.blockBuild big 4 1 2 1 12 0 4 tape before (pts.filter fun z => decide (0 < z.1 ∧ z.1 ≤ 4)) ∧ Own.blockProbe big 4 1 2 1 12 0 4 block before (-2) ∧
    Own.blockExternal big 4 1 2 1 12 0 4 block (O7.findS 3) before after ⟨0, none⟩ ∧ (before 0).val ≠ (after 0).val :=
  ⟨test_matches, block_build spot before_reads tape sorted vals, block_probe spot before_reads held (Nat.zero_le _) (BlocksSafe.half_in ((by norm_num : |(-2 : ℤ)| ≤ 2 ^ 200).trans far)),
    block_external spot before_reads after_reads (Words.findS_near 3) (by constructor <;> simp [Words.opt]) held (Nat.zero_le _), by decide⟩

/-- Rooms, layers and short windows of the block. -/
def count : ℕ × ℕ × ℕ :=
  let rs := block.flatMap O5.rooms
  (rs.length, (rs.map fun ρ => ρ.layers.length).sum, (rs.filter fun ρ => ρ.short.isSome).length)

#guard count = (2, 2, 1)

end TestO5

end RangeLIS.Machine.CubeSafe
