import RangeLIS.Machine.BelowSafeLowLeaf
import RangeLIS.BelowHalf.SizeLayersRun
import RangeLIS.Machine.BelowStartLeaf

/-!
# The conditions of an assignment, n^(4/9) structure: one event in a small piece of the upper level

`kit_event`: a version of a small piece of a low or a high term (`kitS env`) gets one event (`Own.kitEdit`), after `k < env.E` events. It is `piece_event` at the spot of that piece: width `gridN n`, coordinates up to `gridN n`.

* `VerL` (`SizeLayers.lean`): what the size theorems know of a version, with its lengths. An epoch has it for every tape and every legal array of phases (`SizeLayersRun.lean`).
* `kit_low`: from it, what one event needs (`Low`).
* `leaf_term`: `leaf_event` for a leaf as it stands in an epoch (`TermSize`, `TermLayers`); this is the first case of one phase at a term (`tEdit`). Also when its clock ends: the new installation is `leaf_install` (`BelowStartLeaf.lean`).

NOT said here: marks, patches and replay, and that the point is in the grid; both belong to the routes. Nothing is said about steps or right answers.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1100

namespace RangeLIS.Machine.BelowSafe

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame Steps WaveLIS BlocksSafe
open Piece (innerK span)
open Odds (gridN)

variable {σ : Setting} {env : Env} {k : ℕ}

/-- **The room of a small piece**, for all events of an epoch and one more. -/
theorem kit_room (P : BelowStart.Place σ env) {j : ℕ} (hj : j ≤ env.E + 1) :
    Room σ (DynLIS.CubeBlock.K9.cap (span (gridN env.n) (gridN env.n)) (2 * gridN env.n + 1)) (DynLIS.CubeBlock.K9.grown (span (gridN env.n) (gridN env.n)) (2 * gridN env.n + 1) j) := by
  have E' := P.pars.2.2.2.2
  have h : (gridN env.n : ℤ) = 2 ^ 6 * ((env.n : ℤ) + 2) := by unfold gridN; push_cast; ring
  have s0 : span (gridN env.n) (gridN env.n) = 2 * (gridN env.n : ℤ) + 2 + (gridN env.n : ℤ) := rfl
  have m0 : (0 : ℤ) ≤ ((2 * gridN env.n + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
  have m1 : ((2 * gridN env.n + 1 : ℕ) : ℤ) + 1 ≤ 2 ^ 8 * ((env.n : ℤ) + 2) := by push_cast; rw [h]; omega
  have p0 : 1 ≤ span (gridN env.n) (gridN env.n) := by rw [s0]; omega
  have p1 : span (gridN env.n) (gridN env.n) ≤ 2 ^ 8 * ((env.n : ℤ) + 2) := by rw [s0, h]; omega
  generalize span (gridN env.n) (gridN env.n) = p at *
  generalize (2 * gridN env.n + 1 : ℕ) = m at *
  have N1 : (1 : ℤ) ≤ (env.n : ℤ) + 2 := by omega
  have hj' : (j : ℤ) ≤ 2 ^ 10 * ((env.n : ℤ) + 2) := by omega
  have j0 : (0 : ℤ) ≤ j := Int.natCast_nonneg _
  generalize hN : (env.n : ℤ) + 2 = N at *
  have sq : p ^ 2 ≤ (2 ^ 8 * N) ^ 2 := pow_le_pow_left₀ (by omega) p1 2
  have c1 : DynLIS.CubeBlock.K9.cap p m ≤ 2 ^ 33 * N ^ 3 := by
    unfold DynLIS.CubeBlock.K9.cap
    calc 280 * ((m : ℤ) + 1) * p ^ 2 ≤ 280 * (2 ^ 8 * N) * (2 ^ 8 * N) ^ 2 := mul_le_mul (by omega) sq (by positivity) (by positivity)
      _ = (280 * 2 ^ 24) * N ^ 3 := by ring
      _ ≤ 2 ^ 33 * N ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have c0 : 1 ≤ DynLIS.CubeBlock.K9.cap p m := by
    unfold DynLIS.CubeBlock.K9.cap
    have : (1 : ℤ) ≤ p ^ 2 := one_le_pow₀ p0
    nlinarith
  have N3 : N ≤ N ^ 3 := le_self_pow₀ N1 (by norm_num)
  have g1 : DynLIS.CubeBlock.K9.grown p m j ≤ 2 ^ 48 * N ^ 4 := by
    unfold DynLIS.CubeBlock.K9.grown DynLIS.CubeBlock.K8.step
    have st : 4 * DynLIS.CubeBlock.K9.cap p m + 4 * (m : ℤ) + 4 ≤ 2 ^ 36 * N ^ 3 := by linarith
    have : (j : ℤ) * (4 * DynLIS.CubeBlock.K9.cap p m + 4 * (m : ℤ) + 4) ≤ (2 ^ 10 * N) * (2 ^ 36 * N ^ 3) := mul_le_mul hj' st (by positivity) (by positivity)
    have e : (2 ^ 10 * N) * (2 ^ 36 * N ^ 3) = 2 ^ 46 * N ^ 4 := by ring
    have N4 : N ≤ N ^ 4 := le_self_pow₀ N1 (by norm_num)
    rw [e] at this
    linarith
  have g0 : 0 ≤ DynLIS.CubeBlock.K9.grown p m j := by
    unfold DynLIS.CubeBlock.K9.grown DynLIS.CubeBlock.K8.step
    positivity
  subst hN
  exact P.room c0 c1 g0 g1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **A version of a small piece has what one event needs.** -/
theorem kit_low (P : BelowStart.Place σ env) (hk : k < env.E) {g : PieceI} (hg : VerL env env.E k g) : Low σ (gridN env.n) k g.q g.s g.g := by
  obtain ⟨⟨⟨⟨-, ⟨F, e, f⟩, -, -⟩, near, held, qn⟩, aged⟩, sh⟩ := hg
  obtain ⟨f1, f2, -, -, -, f6⟩ := f
  have x0 : g.q.x₀ = F.x₀ := by rw [e]; rfl
  have x1 : g.q.x₁ = F.x₁ := by rw [e]; rfl
  have s0 : span (gridN env.n) g.q.n = 2 * (gridN env.n : ℤ) + 2 + (gridN env.n : ℤ) := by rw [qn]; rfl
  refine ⟨by rw [qn]; exact kit_room P (by omega), ⟨?_, ?_, ?_⟩, near, held.slim, by rw [qn]; exact aged, _, P.words.1, sh.layers⟩
  · rw [s0, qn]; omega
  · rw [s0, x0, abs_le]; omega
  · rw [s0, x0, x1, abs_le]; omega

/-- **One event in a small piece of the program.** -/
theorem kit_event (P : BelowStart.Place σ env) (hk : k < env.E) {g : PieceI} (hg : VerL env env.E k g) {z : Point} (h1 : |z.1| ≤ gridN env.n) (h2 : |z.2| ≤ gridN env.n) (up : Bool) : Own.kitEdit σ env g z up := by
  have low := kit_low P hk hg
  have w : (gridN env.n : ℤ) ≤ span (gridN env.n) g.q.n := by change _ ≤ 2 * (gridN env.n : ℤ) + 2 + (g.q.n : ℤ); omega
  have ev := piece_event low ⟨h1.trans w, h2.trans w⟩ up
  intro _ _
  unfold C.RangeLIS.BelowHalf.Route.OfPiece.edit.Safe
  exact fun _ _ _ _ => ev

/-- **One phase of a leaf of an epoch**, also the one that ends its clock. -/
theorem leaf_term (P : BelowStart.Place σ env) (hk : k + 1 ≤ env.E) {x : LeafSt ShortI LegI} (h : TermSize env k (.leaf x)) (hl : TermLayers env k (.leaf x)) {z : Point} (hz : OnGrid env z) (up : Bool) : Own.leafEdit σ env x z up := by
  obtain ⟨j, hj, s⟩ := h
  obtain ⟨t, q, t1, t2⟩ := s.spot
  exact leaf_event P (by omega) s hl.1.layers hz up fun _ Z hZ hZl => q ▸ BelowStart.leaf_install P t1 t2 hZ hZl

end RangeLIS.Machine.BelowSafe
