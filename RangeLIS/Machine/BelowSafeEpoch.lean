import RangeLIS.Machine.BelowSafeRenew
import RangeLIS.Machine.BelowStartPart

/-!
# The conditions of an assignment, n^(4/9) structure: a new epoch from any points on the grid

* `epoch_of`: a new epoch (`eOpn`), if each of its terms can be built (`term`; this is `term_build` of `BelowStartEpoch.lean`, asked only of the terms of this partition). The partition is `part_safe` (`BelowStartPart.lean`), and its terms are in the grid (`part_new`, `SizeEpoch.lean`).
* `renew_term`: a new epoch from the mirror (`eRenew`), from the same hypothesis.

NOT said here: that a term can be built. The number of terms, which is the length of the array of an epoch, is not among the conditions of `eOpn`; it is at most `1 + 6 (2 n + 1) n ^ 2` (`PartSize.count`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 1100

namespace RangeLIS.Machine.BelowSafe

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Frame.Layers WaveLIS BlocksSafe
open RangeLIS.BelowHalf.Scale (side)

variable {σ : Setting}

/-- **A new epoch** from any points on the grid. -/
theorem epoch_of {env : Env} (P : BelowStart.Place σ env) {Z : List Point} (hs : Sorted Z) (hZ : ∀ z ∈ Z, OnGrid env z) (hn : Z.length ≤ env.n)
    (term : ∀ l ∈ (partS env.B env.S env.P (2 * env.n + 1) 0 (2 * env.n) 0 Z).val.1.entries, Seated env l → C.RangeLIS.BelowHalf.Frame.Layers.tBuild.Safe σ env l (Below.dom σ) (Below.dom σ)) :
    C.RangeLIS.BelowHalf.Frame.Layers.eOpn.Safe σ env Z (Below.dom σ) (Below.dom σ) := by
  have l := P.lin
  obtain ⟨p1, -, p3, -, -⟩ := P.pars
  have grid : ∀ z ∈ Z, |z.1| ≤ 2 * Far σ ∧ |z.2| ≤ 2 * (env.n : ℤ) := fun z hz => by
    obtain ⟨⟨a, b⟩, c, d⟩ := hZ z hz
    rw [abs_le, abs_le]; omega
  have count : ((0 + 1 + 6 * (2 * env.n + 1) * env.n ^ 2 : ℕ) : ℤ) ≤ Far σ := by
    have c := P.near (c := 2 ^ 10) (k := 3) (by norm_num) (by norm_num)
    have n0 : (0 : ℤ) ≤ env.n := Int.natCast_nonneg _
    have : 1 + 6 * (2 * (env.n : ℤ) + 1) * (env.n : ℤ) ^ 2 ≤ 2 ^ 10 * ((env.n : ℤ) + 2) ^ 3 := by nlinarith [mul_nonneg n0 n0, mul_nonneg n0 (mul_nonneg n0 n0)]
    push_cast; omega
  refine ⟨BelowStart.wd_fit (by rw [abs_le]; push_cast; omega), BelowStart.wd_fit (by rw [abs_le]; push_cast; omega), BelowStart.wd_fit (by rw [abs_le]; omega), ?_, ?_⟩
  · exact BelowStart.part_safe (m := env.n) (H := 2 * (env.n : ℤ)) (by have := P.bins.1; omega) P.bins.2 (by omega) (by omega) (by omega) (by omega) (by omega) grid hn count
  · rintro _ rfl _ rfl
    refine traverseL_safe σ fun e he => ?_
    rw [(listS_spec _ []).1, List.append_nil] at he
    exact term e he ((part_new P.bins.1 P.scale hs hZ hn).entries e he)

/-- **A new epoch from the mirror**, from a new term. -/
theorem renew_term {n Y : ℕ} {ws : List ℕ} (H : Place σ (Env.std n (side n) Y ws)) (P : BelowStart.Place σ (Env.std n (side n) Y ws)) (hY : Y ≤ 24 * n) {M : Array (Option ℕ)} (hM : Proper n M.toList) (hl : 2 * M.toList.length = Y)
    (term : ∀ {l : Entry}, Seated (Env.std n (side n) Y ws) l → C.RangeLIS.BelowHalf.Frame.Layers.tBuild.Safe σ (Env.std n (side n) Y ws) l (Below.dom σ) (Below.dom σ)) :
    C.RangeLIS.BelowHalf.Frame.Layers.eRenew.Safe σ (Env.std n (side n) Y ws) M (Below.dom σ) (Below.dom σ) :=
  renew_of H hY hM hl fun hs hZ hn => epoch_of P hs hZ hn fun _ _ => term

end RangeLIS.Machine.BelowSafe
