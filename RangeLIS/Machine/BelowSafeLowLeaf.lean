import RangeLIS.Machine.BelowSafeLow

/-!
# The conditions of an assignment, n^(4/9) structure: one own phase of a leaf

`leaf_event`: a leaf of the outer partition gets one of its phases (`leafEdit`): the point is put into the log (`ins`, `outs`), the clock (`age`) goes on, and its small piece gets the event (`piece_event`).
When the clock ends, the log is merged into the points (`mergeS`) and the piece is installed again.

* `leaf_low`: the piece of a leaf has what one event needs (`Low`), from `Place σ env` (the word and the parameters), `LeafSize` (`SizeLeaf.lean`) and `Layered` (`SizeLayers.lean`; `TermLayers` has it for the leaves of an epoch).
* `leafTerms.edit` keeps `LeafSize` (`leaf_push`) and the layers (`SizeLayersRun.lean`), so the theorem goes on for all phases of an epoch.

NOT said here: that the new installation is possible (`hnew`; it is the building of a small piece, for all points that the leaf can have then). Nothing is said about steps or right answers.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1100

namespace RangeLIS.Machine.BelowSafe

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame Steps WaveLIS BlocksSafe
open scoped Scale
open Piece (innerK span)
open DynLIS.CubeBlock.Nums (pt)
open BelowStart (Place)

variable {σ : Setting} {env : Env} {k : ℕ}

/-- The numbers of a leaf against one power of `n + 2`. -/
theorem leaf_nums (P : Place σ env) : (T⟮env.R⟯ : ℤ) ≤ 2 ^ 36 * ((env.n : ℤ) + 2) ^ 4 ∧ 2 * (leafH env.n : ℤ) + 2 + ((env.X + 2 * env.n + T⟮env.R⟯ : ℕ) : ℤ) ≤ 2 ^ 37 * ((env.n : ℤ) + 2) ^ 4 := by
  obtain ⟨a, b, -⟩ := P.pars
  have one : (env.n : ℤ) + 2 ≤ ((env.n : ℤ) + 2) ^ 4 := le_self_pow₀ (by omega) (by norm_num)
  have b' : (T⟮env.R⟯ : ℤ) ≤ 2 ^ 9 * env.n := by exact_mod_cast b
  have T4 : (T⟮env.R⟯ : ℤ) ≤ 2 ^ 36 * ((env.n : ℤ) + 2) ^ 4 := by omega
  have h : (leafH env.n : ℤ) = 2 ^ 10 * ((env.n : ℤ) + 2) := by unfold leafH; push_cast; ring
  refine ⟨T4, ?_⟩
  rw [h, Nat.cast_add]
  push_cast at T4 ⊢
  generalize ((env.n : ℤ) + 2) ^ 4 = N at *
  omega

/-- **The room of a leaf**, for all events of an epoch and one more. -/
theorem leaf_room (P : Place σ env) {q : Piece.Spot} (hq : q.n = env.X + 2 * env.n + T⟮env.R⟯) {j : ℕ} (hj : j ≤ env.E + 1) :
    Room σ (DynLIS.CubeBlock.K9.cap (span (leafH env.n) q.n) (2 * leafH env.n + 1)) (DynLIS.CubeBlock.K9.grown (span (leafH env.n) q.n) (2 * leafH env.n + 1) j) := by
  obtain ⟨-, w⟩ := leaf_nums P
  have E' := P.pars.2.2.2.2
  have h : (leafH env.n : ℤ) = 2 ^ 10 * ((env.n : ℤ) + 2) := by unfold leafH; push_cast; ring
  have s0 : span (leafH env.n) q.n = 2 * (leafH env.n : ℤ) + 2 + (q.n : ℤ) := rfl
  have w' : span (leafH env.n) q.n ≤ 2 ^ 37 * ((env.n : ℤ) + 2) ^ 4 := by rw [s0, hq]; exact w
  have p0 : 1 ≤ span (leafH env.n) q.n := by rw [s0]; omega
  generalize span (leafH env.n) q.n = p at *
  have m1 : ((2 * leafH env.n + 1 : ℕ) : ℤ) + 1 ≤ 2 ^ 12 * ((env.n : ℤ) + 2) := by push_cast; rw [h]; omega
  have m0 : (0 : ℤ) ≤ ((2 * leafH env.n + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
  generalize ((2 * leafH env.n + 1 : ℕ)) = m at *
  have N1 : (1 : ℤ) ≤ (env.n : ℤ) + 2 := by omega
  have hj' : (j : ℤ) ≤ 2 ^ 10 * ((env.n : ℤ) + 2) := by omega
  have j0 : (0 : ℤ) ≤ j := Int.natCast_nonneg _
  generalize hN : (env.n : ℤ) + 2 = N at *
  have sq : p ^ 2 ≤ (2 ^ 37 * N ^ 4) ^ 2 := pow_le_pow_left₀ (by omega) w' 2
  have c1 : DynLIS.CubeBlock.K9.cap p m ≤ 2 ^ 95 * N ^ 9 := by
    unfold DynLIS.CubeBlock.K9.cap
    calc 280 * ((m : ℤ) + 1) * p ^ 2 ≤ 280 * (2 ^ 12 * N) * (2 ^ 37 * N ^ 4) ^ 2 := mul_le_mul (by omega) sq (by positivity) (by positivity)
      _ = (280 * 2 ^ 86) * N ^ 9 := by ring
      _ ≤ 2 ^ 95 * N ^ 9 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have c0 : 1 ≤ DynLIS.CubeBlock.K9.cap p m := by
    unfold DynLIS.CubeBlock.K9.cap
    have : (1 : ℤ) ≤ p ^ 2 := one_le_pow₀ p0
    nlinarith
  have N9 : N ≤ N ^ 9 := le_self_pow₀ N1 (by norm_num)
  have g1 : DynLIS.CubeBlock.K9.grown p m j ≤ 2 ^ 110 * N ^ 10 := by
    unfold DynLIS.CubeBlock.K9.grown DynLIS.CubeBlock.K8.step
    have st : 4 * DynLIS.CubeBlock.K9.cap p m + 4 * (m : ℤ) + 4 ≤ 2 ^ 98 * N ^ 9 := by linarith
    have : (j : ℤ) * (4 * DynLIS.CubeBlock.K9.cap p m + 4 * (m : ℤ) + 4) ≤ (2 ^ 10 * N) * (2 ^ 98 * N ^ 9) := mul_le_mul hj' st (by positivity) (by positivity)
    have e : (2 ^ 10 * N) * (2 ^ 98 * N ^ 9) = 2 ^ 108 * N ^ 10 := by ring
    have N10 : N ≤ N ^ 10 := le_self_pow₀ N1 (by norm_num)
    rw [e] at this
    linarith
  have g0 : 0 ≤ DynLIS.CubeBlock.K9.grown p m j := by
    unfold DynLIS.CubeBlock.K9.grown DynLIS.CubeBlock.K8.step
    positivity
  subst hN
  exact P.room c0 c1 g0 g1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The piece of a leaf has what one event needs.** -/
theorem leaf_low (P : Place σ env) {x : LeafSt ShortI LegI} (hk : k + 1 ≤ env.E) (h : LeafSize env env.n k x) (hl : Piece.Layered env.ws.length x.s) : Low σ (leafH env.n) k x.q x.s x.g := by
  obtain ⟨t, q, -, -⟩ := h.spot
  have qn : x.q.n = env.X + 2 * env.n + T⟮env.R⟯ := by rw [q, leafSpot_eq]
  refine ⟨leaf_room P qn (by omega), ⟨?_, ?_, ?_⟩, h.near, h.table, h.inside, _, P.words.1, hl⟩
  · change _ ≤ 2 * (leafH env.n : ℤ) + 2 + (x.q.n : ℤ); omega
  · rw [q, leafSpot_eq]; change |(0 : ℤ)| ≤ 2 * (leafH env.n : ℤ) + 2 + _; rw [abs_zero]; positivity
  · change _ ≤ 2 * (leafH env.n : ℤ) + 2 + (x.q.n : ℤ)
    rw [qn, q, leafSpot_eq, abs_le]; dsimp only; push_cast; have : (0 : ℤ) ≤ (env.R : ℤ) ^ 4 := by positivity
    omega

/-- **One own phase of a leaf**, with its log and its clock. `hnew`: if the clock ends now, the new installation is possible, for all points that the leaf can have then. -/
theorem leaf_event (P : Place σ env) {x : LeafSt ShortI LegI} (hk : k + 1 ≤ env.E) (h : LeafSize env env.n k x) (hl : Piece.Layered env.ws.length x.s) {z : Point} (hz : OnGrid env z) (up : Bool)
    (hnew : ¬ x.age + 1 < x.q.T → ∀ Z, Spread (leafH env.n) Z → Z.length ≤ env.n + env.E → Own.leafNew σ x.q Z) : Own.leafEdit σ env x z up := by
  have low := leaf_low P hk h hl
  have far := P.lin
  have top := far_top σ
  obtain ⟨p1, -, -, -, p5⟩ := P.pars
  have T4 := (leaf_nums P).1
  have near := P.near (c := 2 ^ 40) (k := 4) (by norm_num) (by norm_num)
  have H : (leafH env.n : ℤ) = 2 ^ 10 * ((env.n : ℤ) + 2) := by unfold leafH; push_cast; ring
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz
  have hz' : |z.1| ≤ leafH env.n ∧ |z.2| ≤ leafH env.n := by rw [H, abs_le, abs_le]; omega
  have pz : pt (span (leafH env.n) x.q.n) z := by
    have : (leafH env.n : ℤ) ≤ span (leafH env.n) x.q.n := by change _ ≤ 2 * (leafH env.n : ℤ) + 2 + (x.q.n : ℤ); omega
    exact ⟨hz'.1.trans this, hz'.2.trans this⟩
  have one : ∀ {Z : List Point}, Spread (leafH env.n) Z → Spread (leafH env.n) (z :: Z) := fun hZ p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ hz') (hZ p)
  have i1 : Spread (leafH env.n) (if up then z :: x.ins else x.ins) := by split_ifs <;> first | exact one h.ins | exact h.ins
  have i2 : (if up then z :: x.ins else x.ins).length ≤ x.ins.length + 1 := by split_ifs <;> simp
  have o2 : (if up then x.outs else z :: x.outs).length ≤ x.outs.length + 1 := by split_ifs <;> simp
  have f1 := h.few.1
  have f2 := h.few.2
  have clock : σ.fits ((x.age + 1 : ℕ) : ℤ) = true := by
    have : (x.age : ℤ) ≤ (T⟮env.R⟯ : ℤ) := by exact_mod_cast h.age
    refine BelowStart.wd_fit ?_
    have pos : (0 : ℤ) < ((env.n : ℤ) + 2) ^ 4 := by positivity
    rw [Nat.cast_add, Nat.cast_one, abs_of_nonneg (by positivity)]
    generalize ((env.n : ℤ) + 2) ^ 4 = N at *
    omega
  have len : ∀ (Z : List Point), (Z.length : ℤ) ≤ 2 ^ 20 * ((env.n : ℤ) + 2) → C.RangeLIS.Steps.lenL.Safe σ Point Z := fun Z hZ => lenL_safe σ (by
    have t : (Z.length : ℤ) ≤ BlocksSafe.Top σ := by omega
    unfold BlocksSafe.Top at t; exact_mod_cast t)
  refine ⟨clock, fun _ => piece_event low pz up, fun _ => clock, ?_, ?_⟩
  · rintro _ rfl _ rfl _
    refine ⟨?_, len _ (by omega)⟩
    rintro _ rfl
    exact len _ (by rw [val_appendL, List.length_append]; omega)
  · rintro _ rfl _ rfl stop _ rfl
    obtain ⟨m1, m2⟩ := merge_sub x.base (if up then z :: x.ins else x.ins) (if up then x.outs else z :: x.outs)
    exact hnew stop _ (fun p hp => (m1 p hp).elim (i1 p) (h.base p)) (by omega)

end RangeLIS.Machine.BelowSafe
