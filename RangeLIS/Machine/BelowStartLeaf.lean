import RangeLIS.Machine.BelowStartPiece

/-!
# Start of the n^(4/9) structure: a new leaf, at any moment

* `Place.spot`: in a place (`Place σ env`) every spot with coordinates of the size of the grid is a place for a small piece.
* `leaf_install`: **the installation of a leaf** at the spot of a term, from any points in the box `leafH n = 2^10 (n + 2)`, at most `n + E` of them (or `2 leafH n + 1`). This is the case when the clock of the leaf ends as well as the first build.
* `leaf_build`: the first build, with the computation of the spot.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1100

namespace RangeLIS.Machine.BelowStart

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece RangeLIS.BelowHalf.Frame Steps WaveLIS BlocksSafe

variable {σ : Setting} {env : Env} {H : ℕ} {q : Spot}

/-- The span is below the bound for the numbers of an index. -/
theorem span_cap (H n : ℕ) : 256 * span H n ≤ DynLIS.CubeBlock.K9.cap (span H n) (2 * H + 1) := by
  have h1 : (1 : ℤ) ≤ span H n := by unfold span; omega
  unfold DynLIS.CubeBlock.K9.cap
  have p : span H n ≤ span H n ^ 2 := by nlinarith
  have : (0 : ℤ) ≤ ((2 * H + 1 : ℕ) : ℤ) * span H n ^ 2 := by positivity
  nlinarith

/-- **A spot in the grid.** -/
theorem Place.spot (P : Place σ env) (hH : H ≤ 2 ^ 12 * (env.n + 2)) (hn : q.n ≤ 2 ^ 12 * (env.n + 2)) (hT : q.T ≤ 256 * (2 * H + 2 + q.n)) (hB : 1 ≤ q.B ∧ q.B ≤ 2 ^ 10) (hw : q.ws = env.ws) (x0 : |q.x₀| ≤ 2 * H + 2)
    (x1 : |q.x₁ - q.x₀| ≤ 2 * H + 2) (a : |q.a| ≤ H) (b : |q.b| ≤ H) (n0 : |q.n0| ≤ 2 * H + 2) (n1 : |q.n1| ≤ 2 * H + 2) : SpotOk σ H q := by
  have hH : (H : ℤ) ≤ 2 ^ 12 * ((env.n : ℤ) + 2) := by exact_mod_cast hH
  have hn : (q.n : ℤ) ≤ 2 ^ 12 * ((env.n : ℤ) + 2) := by exact_mod_cast hn
  have s0 : 0 ≤ span H q.n := by unfold span; omega
  have s1 : span H q.n ≤ 2 ^ 14 * ((env.n : ℤ) + 2) := by unfold span; omega
  refine ⟨P.room (b := 2 ^ 53) (a := 2 ^ 16) (i := 3) (j := 1) ?_ ?_ (by positivity) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ⟨?_, ?_, ?_⟩, a, b, n0, n1, hB, ?_, by rw [hw]; exact P.words⟩
  · exact le_trans (by unfold span; omega) (span_cap H q.n)
  · unfold DynLIS.CubeBlock.K9.cap
    calc 280 * (((2 * H + 1 : ℕ) : ℤ) + 1) * span H q.n ^ 2 ≤ 280 * (2 ^ 14 * ((env.n : ℤ) + 2)) * (2 ^ 14 * ((env.n : ℤ) + 2)) ^ 2 := by gcongr; push_cast; omega
      _ = 280 * 2 ^ 42 * ((env.n : ℤ) + 2) ^ 3 := by ring
      _ ≤ 2 ^ 53 * ((env.n : ℤ) + 2) ^ 3 := by gcongr; norm_num
  · rw [pow_one]; push_cast; omega
  · unfold span; omega
  · unfold span; omega
  · unfold span; omega
  · have := span_cap H q.n
    have : (q.T : ℤ) ≤ 256 * span H q.n := by unfold span; exact_mod_cast hT
    omega

/-- Readers without conditions. -/
theorem noInk_ok (H : ℕ) (q : Spot) : InkOk σ H (noInk q) (fun _ _ => True) (fun _ => True) :=
  ⟨fun _ _ => by have := far_pos (σ := σ); simp only [noInk, val_pure, abs_zero]; omega, fun _ _ _ _ => trivial, fun _ _ => trivial⟩

theorem leafSpot_ok (P : Place σ env) {t : Term} (h1 : |t.l| ≤ leafH env.n) (h2 : |t.w| ≤ leafH env.n) : SpotOk σ (leafH env.n) (leafSpot env t) := by
  have x := P.pars.1; have s := P.side.1
  have l : leafH env.n = 2 ^ 10 * (env.n + 2) := rfl
  exact P.spot (by omega) (by simp only [leafSpot]; omega) (by simp only [leafSpot]; omega) ⟨by have := P.bins.1; simp only [leafSpot]; omega, P.bins.2⟩ rfl (by simp [leafSpot]; omega) (by simp only [leafSpot]; rw [abs_le]; omega) h1 h2
    (by simp [leafSpot]; omega) (by simp [leafSpot]; omega)

/-- **The installation of a leaf**, at the first build and whenever its clock ends. -/
theorem leaf_install (P : Place σ env) {t : Term} (h1 : |t.l| ≤ leafH env.n) (h2 : |t.w| ≤ leafH env.n) {Z : List Point} (hz : Spread (leafH env.n) Z) (hl : Z.length ≤ env.n + env.E) :
    C.RangeLIS.BelowHalf.Frame.install.Safe σ _ _ innerK (leafSpot env t) Z (Own.geo0 σ) (Own.geo1 σ) (Own.geo2 σ) (Own.geo3 σ) (Own.geo4 σ) (Own.geo5 σ) (Own.geo6 σ) (Own.geo7 σ) (Own.geo8 σ) :=
  piece_build (leafSpot_ok P h1 h2) (noInk_ok _ _) (fun z hz' => by have := hz z hz'; omega) (hl.trans P.large.short)

/-- **A new leaf.** -/
theorem leaf_build (P : Place σ env) {e : RangeLIS.BelowHalf.Entry} (h1 : |e.term.l| ≤ leafH env.n) (h2 : |e.term.w| ≤ leafH env.n) (hz : Spread (leafH env.n) e.pts) (hl : e.pts.length ≤ env.n + env.E) :
    Own.leafBuild σ env e := by
  have x := P.pars.1; have s := P.side
  have n4 : env.R * env.R * (env.R * env.R) = env.R ^ 4 := by ring
  have r := P.pars.2.1
  have f : ∀ {a : ℕ}, a ≤ 2 ^ 100 * (env.n + 2) → σ.fits (a : ℤ) = true := fun h => nat_fit (by have := P.small h; have := far_pos (σ := σ); omega)
  refine ⟨⟨⟨f (by omega), ?_⟩, f (by omega), f (by omega), ?_⟩, leaf_install P h1 h2 hz hl⟩
  · rintro _ rfl; exact f (by omega)
  · rintro _ rfl; exact f (by omega)

end RangeLIS.Machine.BelowStart
