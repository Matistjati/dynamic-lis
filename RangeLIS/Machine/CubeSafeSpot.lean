import RangeLIS.Machine.CubeSafeTidyBlock
import RangeLIS.Machine.BlocksTest

/-!
# The hypotheses `Spot`, `Reads`, `Near`, `Held` and a change of a point can all hold on a real machine

The theorems about the operations of a block assume `Spot σ …`, a reader with `Reads B d`, a search with `Words.Near b find`, a block with `Held …`, and a point that appears or disappears (`Edit`).
`spot_real`, `event_real`: all of them hold together for `testSetting`, which matches a machine with words of 1024 bits, and a block with three points of `(0, 4]`, windows of height 4 and two repetitions, where a fourth point appears.
So these theorems are not empty. It says nothing about other inputs. `spot_far` gives `Spot` in general: words with `2 ^ (L / 2)` above a fixed polynomial are enough.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open BlocksSafe (Room Far)
open Words (BlockT)

variable {σ : Setting} {T M R n b : ℕ} {l r B : ℤ}

/-- `Spot` from bounds on the block and one inequality for the length of a word. -/
theorem spot_far (real : ∃ y, σ.fits y = false) (site : Words.Site T M n b l r B) (strip : Words.Strip n l r) (low : B ≤ 5 * n)
    (far : 2 ^ 20 * (K9.cap (n + 1) n + 1) ^ 4 * (K9.grown (n + 1) n T + 1) ≤ Far σ) (walk : 2 ^ 20 * ((R + 1 : ℤ) * (2 * M * (Nat.log 2 M + 1) + 1)) ≤ Far σ) : Spot σ T M R n b l r B :=
  ⟨site, strip, low, ⟨real, by
    have h1 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    have h2 : (1 : ℤ) ≤ ((n : ℤ) + 1) ^ 2 := one_le_pow₀ (by omega)
    unfold K9.cap; nlinarith, by unfold K9.grown K8.step K9.cap; positivity, far⟩, walk⟩

/-- **A block of four cells on a machine with words of 1024 bits.** -/
theorem spot_real : Spot testSetting 4 4 2 9 3 0 4 20 := by
  have h : (2 : ℤ) ^ 200 ≤ Far testSetting := pow_le_pow_right₀ (by norm_num) (show 200 ≤ 512 by norm_num)
  refine spot_far (Classical.not_forall.1 test_top |>.imp fun y h => Bool.eq_false_iff.2 h) (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num) (le_trans ?_ h) (le_trans ?_ h)
  · norm_num [K9.cap, K9.grown, K8.step]
  · rw [show Nat.log 2 4 = 2 from rfl]; norm_num

/-- Every strip has a window of the smallest scale. -/
theorem wins_some {Y : Grid} (hY : Sorted Y) (hT : 0 < T) (hM : T ≤ M) : ∃ w ∈ winsOf T M Y l r, w.k = 0 := by
  have hc : 0 < 400 * (T * 2 ^ 0) := by omega
  obtain ⟨u, hu, _⟩ := (DirectLIS.Fixed.pairs_ok hY hc l r).2 (Fixed.bottom Y) (Fixed.bottom Y) le_rfl (Fixed.span Y) (by rw [slice_empty hY]; exact hc)
  exact ⟨_, O2.mem_wins.2 ⟨0, (mem_scales hT).2 (by simpa using hM), u, hu, rfl⟩, rfl⟩

/-- The points of the test, and the point that appears. -/
def before : Grid := [(1, 2), (3, 1), (4, 3)]
def after : Grid := [(1, 2), (2, -1), (3, 1), (4, 3)]

/-- **All hypotheses of a change of a point hold together** on this machine: the block, the reader of the profile, the search, the block with its rooms, the point. The block is the one that the program builds. -/
theorem event_real : ∃ (d : ℤ → Run ℤ) (s : BlockT), Spot testSetting 4 4 2 9 3 0 4 20 ∧ Reads 20 d ∧ Words.Near 3 (O7.findS 3) ∧ 0 < 4 ∧ |((2, -1) : Point).2| ≤ (3 : ℕ) ∧
    Edit true before after (2, -1) 0 4 ∧ Held 4 4 2 9 3 0 4 20 before 0 s ∧ ∃ S ∈ s, O5.rooms S ≠ [] := by
  have hv : Words.Vals 3 0 4 before := fun z hz _ _ => by
    have : ∀ z ∈ before, |z.2| ≤ 3 := by decide
    exact this z hz
  have hs : Sorted before := by unfold before Sorted; decide
  have h := held_new spot_real.site (R := 2) (fun _ _ => 0) (fun _ => return 7) hs hv
  rw [show before.filter (fun z => decide ((0 : ℤ) < z.1 ∧ z.1 ≤ 4)) = before by decide] at h
  refine ⟨fun _ => return 7, _, spot_real, fun _ => by simp only [val_pure]; norm_num, Words.findS_near 3, by norm_num, by norm_num, ?_, h, ?_⟩
  · exact ⟨by unfold after Sorted; decide, by decide, by decide, by norm_num, by norm_num⟩
  · obtain ⟨Y, hY, rs, ⟨⟨_, _, _, t⟩, _⟩, _, ws, _⟩ := h.fine
    obtain ⟨w, hw, _⟩ := wins_some (r := 4) (l := 0) (T := 4) (M := 4) hY (by norm_num) le_rfl
    obtain ⟨ρ, hρ, _⟩ := List.mem_map.1 (List.mem_toFinset.1 (ws ▸ hw))
    obtain ⟨S, h1, h2⟩ := (t ρ).1 hρ
    exact ⟨S, h1, List.ne_nil_of_mem h2⟩

end RangeLIS.Machine.CubeSafe
