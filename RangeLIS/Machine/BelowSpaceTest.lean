import RangeLIS.Machine.BelowSpaceOf
import RangeLIS.Machine.BelowJoinWide
import RangeLIS.Machine.BelowRoomTest

/-!
# `BelowSpaceOf.lean`: on a real machine, for real pieces, and against the older bound

* `views_real`: with words of `W bits n B` bits, for every `n ≥ 1`, there are `Place`, both rooms (`V = viewV env`), and `Views` of every new small piece of the program.
* `bound_new`, `bound_old`: the greatest `V` of `Wide.space` (`BelowJoinWide.lean`) is `2 ^ 100 (n + 2) ^ 20 + 2 ^ 40 #words`. For `n = 1` and up to `2 ^ 80` words it is at least the bound `40 (cap + 1) ^ 2 (grown k + 1)` of a leaf for `k = 0`,
  and less than it for every `k ≥ 1`.

This is about the bound that is proved for a reading (`eyes_of`), NOT about readings: no reading is shown that is more than the older `V`. A bound with the depths of the trees in place of `cap` would be much smaller.
-/

set_option autoImplicit false

open RangeLIS RangeLIS.Machine RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.Machine.BelowRoom RangeLIS.Machine.BelowJoin RangeLIS.Machine.BelowViews RangeLIS.Machine.Below.Ask
open Odds (gridN drawS)
open Scale (side)
open Piece (innerK span)
open DynLIS.CubeBlock.K9 (grown)

/-- **On a real machine**, for real pieces. -/
theorem views_real (K e a c : ℕ) : ∃ W₀, ∀ W ≥ W₀, ∀ n B : ℕ, 1 ≤ n → ∃ σ, Sim.Matches σ ⟨W * RangeLIS.Final.bits n B, []⟩ ∧ ∀ (ω : List Bool) (X : ℕ), X ≤ 24 * n → let env := Env.std n (side n) X (drawS a c n ω).val
    BelowSafe.Place σ env ∧ Space σ (coordN n) (viewV env) ∧ Space σ (2 * leafH n + 2) (viewV env) ∧
      ∀ F ins Z, Route.Fits (gridN n) F Z → ins.length ≤ gridN n → (∀ p ∈ ins, |p.1| ≤ (gridN n : ℤ) ∧ VecK n env.E p.2) → let g := ((kitS env).build F ins Z).val.1; Views σ innerK g.q (geoD σ) (viewV env) g.s g.g := by
  obtain ⟨W₀, h⟩ := wide_exists K e a c (2 * roomG K e a c)
  refine ⟨W₀, fun W hW n B hn => ?_⟩
  obtain ⟨σ, m, w⟩ := h W hW n B
  refine ⟨σ, m, fun ω X hX => ?_⟩
  intro env
  have P : BelowSafe.Place σ env := w.place hn ω hX
  have v0 : viewV env ≤ 2 ^ 40 * viewV env := by have := lam_cube env; unfold viewV; omega
  refine ⟨P, P.space_kit le_rfl v0, P.space_leaf le_rfl v0, fun F ins Z hF hl hi => ?_⟩
  have v := ((layer_meter env env.E).build F ins Z hF hl hi).1
  exact kit_views P (Nat.zero_le _) le_rfl v v.1.2

/-- **Two other bounds** (`bigV`, `eyeN`) are allowed. -/
theorem big_ok (env : Env) : viewV env ≤ 2 ^ 10 * BelowSafe.Lam env.n ^ 3 + env.ws.length ∧ 2 ^ 10 * BelowSafe.Lam env.n ^ 3 + env.ws.length ≤ 2 ^ 40 * viewV env := by
  have := lam_cube env; unfold viewV; omega

theorem leaf_one : leafH 1 = 3072 := by unfold leafH; norm_num

/-- For a new leaf the older `V` is enough. -/
theorem bound_old {q : ℕ} (hq : q ≤ 1000) (N : ℕ) : 40 * (DynLIS.CubeBlock.K9.cap (span (leafH 1) q) (2 * leafH 1 + 1) + 1) ^ 2 * (grown (span (leafH 1) q) (2 * leafH 1 + 1) 0 + 1) ≤ 2 ^ 100 * ((1 : ℤ) + 2) ^ 20 + 2 ^ 40 * N := by
  have g : grown (span (leafH 1) q) (2 * leafH 1 + 1) 0 = 24580 := by unfold grown; rw [leaf_one]; norm_num
  have c0 := DynLIS.CubeBlock.K9.cap_pos (P := span (leafH 1) q) (m := 2 * leafH 1 + 1)
  have p : span (leafH 1) q ≤ 7146 ∧ 0 ≤ span (leafH 1) q := by unfold span; rw [leaf_one]; push_cast; omega
  have c : DynLIS.CubeBlock.K9.cap (span (leafH 1) q) (2 * leafH 1 + 1) ≤ 280 * 6146 * 7146 ^ 2 := by
    unfold DynLIS.CubeBlock.K9.cap
    have := pow_le_pow_left₀ p.2 p.1 2
    rw [leaf_one] at this ⊢; push_cast; linarith
  rw [g]
  have s := pow_le_pow_left₀ (by omega) (add_le_add_right c 1) 2
  have n0 : (0 : ℤ) ≤ N := Int.natCast_nonneg _
  norm_num at s ⊢
  linarith

/-- **From the first event on it is less than the bound.** -/
theorem bound_new {q k N : ℕ} (hk : 1 ≤ k) (hN : N ≤ 2 ^ 80) :
    2 ^ 100 * ((1 : ℤ) + 2) ^ 20 + 2 ^ 40 * N < 40 * (DynLIS.CubeBlock.K9.cap (span (leafH 1) q) (2 * leafH 1 + 1) + 1) ^ 2 * (grown (span (leafH 1) q) (2 * leafH 1 + 1) k + 1) := by
  have p : 6146 ≤ span (leafH 1) q := by unfold span; rw [leaf_one]; push_cast; omega
  have c : 280 * 6146 * 6146 ^ 2 ≤ DynLIS.CubeBlock.K9.cap (span (leafH 1) q) (2 * leafH 1 + 1) := by
    unfold DynLIS.CubeBlock.K9.cap
    have := pow_le_pow_left₀ (by norm_num) p 2
    rw [leaf_one] at this ⊢; push_cast; linarith
  have g : 4 * (280 * 6146 * 6146 ^ 2) ≤ grown (span (leafH 1) q) (2 * leafH 1 + 1) k := by
    unfold grown DynLIS.CubeBlock.K8.step
    generalize DynLIS.CubeBlock.K9.cap (span (leafH 1) q) (2 * leafH 1 + 1) = x at *
    have k1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have : 1 * (4 * x + 4 * ((2 * leafH 1 + 1 : ℕ) : ℤ) + 4) ≤ k * (4 * x + 4 * ((2 * leafH 1 + 1 : ℕ) : ℤ) + 4) := mul_le_mul_of_nonneg_right k1 (by positivity)
    have : (0 : ℤ) ≤ ((2 * leafH 1 + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
    linarith
  have s := pow_le_pow_left₀ (by norm_num) (add_le_add_right c 1) 2
  have m := mul_le_mul s (add_le_add_right g 1) (by norm_num) (by positivity)
  have n0 : (N : ℤ) ≤ 2 ^ 80 := by exact_mod_cast hN
  norm_num at m n0 ⊢
  linarith
