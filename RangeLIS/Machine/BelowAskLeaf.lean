import RangeLIS.Machine.BelowPlace
import RangeLIS.Machine.BelowSafeTicketEyes

/-!
# A query of the n^(4/9) structure fits into words (8): the indices of a leaf

A leaf of the outer partition is one small piece with positions up to `2 leafH n + 2`. `leaf_views`: after fewer than `E` events all readings of its indices are safe, and at most `bigV env`. `space`: there is room for a piece with
such numbers. Both follow from `Place` alone, for every `n ≥ 1`.

Not said: that a reading is right, and anything about steps.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1100

namespace RangeLIS.Machine.Below.Ask

open RangeLIS RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.Steps
open BlocksSafe (Far Room far_pos)
open BelowSafe (Place Lam)
open BelowTicket (innerD eyeV eyeV_le views_of)
open Piece (innerK span)
open DynLIS.CubeBlock.K9 (cap grown)
open scoped Scale

variable {σ : Setting} {env : Env}

/-- The bound for all values inside a small piece. -/
def bigV (env : Env) : ℤ := 2 ^ 10 * Lam env.n ^ 3 + env.ws.length

/-- There is room for pieces whose numbers are at most `Y`. -/
theorem space (H : Place σ env) {Y : ℤ} (h1 : 1 ≤ Y) (h2 : 6 * Y ^ 3 + 2 ≤ Lam env.n) : Space σ Y (bigV env) := by
  obtain ⟨l, l1⟩ := H.lin
  have v := H.votes
  have f := BlocksSafe.far_big σ
  have c : 2 ^ 100 * Lam env.n ^ 3 ≤ Far σ := by
    have e : (2 : ℤ) ^ 100 * Lam env.n ^ 3 = 2 ^ (100 + 64 * 3) * ((env.n : ℤ) + 2) ^ (5 * 3) := by
      unfold Lam; rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
    rw [e]
    exact BelowSafe.poly_le (by omega) (100 + 64 * 3) 708 (5 * 3) 45 H.far
  have y : Y ≤ Y ^ 3 := le_self_pow₀ h1 (by norm_num)
  have l3 : Lam env.n ≤ Lam env.n ^ 3 := le_self_pow₀ l1 (by norm_num)
  have w : (0 : ℤ) ≤ env.ws.length := by positivity
  exact ⟨h1, by unfold bigV; omega, by omega, by unfold bigV; omega⟩

/-- The strip of a leaf. -/
theorem leaf_strip {n k : ℕ} {x : leafTerms.State} (s : LeafSize env n k x) :
    x.q.n = env.X + 2 * env.n + T⟮env.R⟯ ∧ DynLIS.CubeBlock.K9.Room (span (leafH env.n) x.q.n) x.q.n x.q.x₀ x.q.x₁ := by
  obtain ⟨t, e, -, -⟩ := s.spot
  have qn : x.q.n = env.X + 2 * env.n + T⟮env.R⟯ := by rw [e, leafSpot_eq]
  have x0 : x.q.x₀ = 0 := by rw [e, leafSpot_eq]
  have x1 : x.q.x₁ = env.X := by rw [e, leafSpot_eq]
  refine ⟨qn, ?_, ?_, ?_⟩
  · unfold span; omega
  · rw [x0, abs_zero]; unfold span; omega
  · rw [x0, x1, abs_le]; unfold span; omega

theorem cap_one (H n : ℕ) : 0 < DynLIS.CubeBlock.K9.cap (span H n) (2 * H + 1) := by
  have : 0 < span H n := by unfold span; omega
  unfold DynLIS.CubeBlock.K9.cap; positivity

/-- **The indices of a leaf can be read.** -/
theorem leaf_views (H : Place σ env) {k : ℕ} (hk : k < env.E) {x : leafTerms.State} (h : TermSize env k (.leaf x)) :
    Views σ innerK x.q (innerD σ) (bigV env) x.s x.g := by
  obtain ⟨n, nk, s⟩ := h
  obtain ⟨qn, r⟩ := leaf_strip s
  obtain ⟨d1, d2⟩ := H.words.deep
  rw [← qn] at d1 d2
  have g1 := (DynLIS.CubeBlock.K9.grown_mono (P := span (leafH env.n) x.q.n) (m := 2 * leafH env.n + 1) hk.le).trans d2
  have one := H.lin.2
  have l := BelowSafe.lam_le env.n
  have c0 := cap_one (leafH env.n) x.q.n
  have g0 := DynLIS.CubeBlock.K9.grown_pos (P := span (leafH env.n) x.q.n) (m := 2 * leafH env.n + 1) (k := k)
  have L3 : 0 ≤ Lam env.n ^ 3 := pow_nonneg (by omega) 3
  exact views_of (H.room.mono (by omega) (d1.trans l) g0 (g1.trans l)) r ((eyeV_le d1 g1 one).trans (by unfold bigV; omega)) (s.inside.mono nk)

end RangeLIS.Machine.Below.Ask
