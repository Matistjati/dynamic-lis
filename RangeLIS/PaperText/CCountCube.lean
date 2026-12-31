import RangeLIS.PaperText.CCountRun

/-! # Counts, 9: `thm:cube-amortised` for the procedures of the text, with counts in place of the time -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

theorem natLog_le {x : ℕ} (hx : x ≠ 0) {N : ℝ} (hN : 2 ≤ N) {k : ℕ} (h : (x : ℝ) ≤ N ^ k) : ((Nat.log 2 x : ℕ) : ℝ) + 1 ≤ 3 / 2 * (k + 1) * Real.log N := by
  have h1 : (2 : ℝ) ^ Nat.log 2 x ≤ N ^ k := le_trans (by exact_mod_cast Nat.pow_log_le_self 2 hx) h
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at h2
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_le_log (by norm_num) hN
  have h5 : (0 : ℝ) ≤ (Nat.log 2 x : ℕ) := Nat.cast_nonneg _
  have h6 : (0 : ℝ) ≤ k * Real.log N := by have : 0 ≤ Real.log N := by linarith
                                           positivity
  nlinarith

/-- All logarithms are `O(log(n+U))`. -/
theorem logs_le {n U : ℕ} (hn : 2 ≤ n) : (lgY (cubePar n U).Y : ℝ) + (Nat.log 2 (cubePar n U).M + 1) ≤ 15 * Real.log (n + U) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hU : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have hN : (2 : ℝ) ≤ n + U := by linarith
  set N : ℝ := n + U
  have c1 : ((cubePar n U).Y + 1 : ℕ) ≤ N ^ 5 := by
    have e : (((cubePar n U).Y + 1 : ℕ) : ℝ) = (2 * U + 1) * (n + 1) + 1 := by change (((2 * U + 1) * (n + 1) + 1 : ℕ) : ℝ) = _; push_cast; ring
    rw [e]
    have h3 : (8 : ℝ) ≤ N ^ 3 := by have := pow_le_pow_left₀ (by norm_num) hN 3; linarith
    have h4 : (2 * (U : ℝ) + 1) * (n + 1) ≤ (2 * N) * (2 * N) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h5 : 4 ≤ N ^ 2 := by nlinarith
    have h6 : N ^ 5 = N ^ 3 * N ^ 2 := by ring
    have h7 : 8 * N ^ 2 ≤ N ^ 3 * N ^ 2 := mul_le_mul_of_nonneg_right h3 (by linarith)
    rw [h6]; nlinarith
  have M0 : (cubePar n U).M ≠ 0 := by have := (cubePar_S (U := U) hn).1; exact pow_ne_zero _ (by omega)
  have c2 : ((cubePar n U).M : ℝ) ≤ N ^ 3 := by
    refine (cubePar_sum (U := U) hn).1.trans ?_
    have h1 : (n : ℝ) ^ (2/3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h1
    have h5 : 4 ≤ N ^ 2 := by nlinarith
    have h6 : N ^ 3 = N ^ 2 * N := by ring
    have h7 : 4 * N ≤ N ^ 2 * N := mul_le_mul_of_nonneg_right h5 (by linarith)
    linarith
  have a := natLog_le (by omega) hN c1
  have b := natLog_le M0 hN c2
  unfold lgY; push_cast at a b ⊢; linarith

end RangeLIS.PaperText.Cube

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube

/-- **`thm:cube-amortised` for the procedures of the text, with counts in place of the time.** "With probability at least `1-n^{-B}`" all `t` reports are right,
and "for every `t' ≤ t` the first `t'` assignments" ask at most `t'·O(n^{1/3} log²(n+U))` probes; the trees of the copies have at most so many seams at the changes;
the trees that are built again (companions and second trees) have at most so many rows; and `e ≤ 2t'`, where `e` is the number of events (calls of `Local`),
and the `b` builds have at most `b M ≤ 3 e S = t'·O(n^{1/3})` positions (the list of pairs gets one pair for each event and one more for each build, so `b` is
the number of builds after the first `n'`; `builds_exact`). `Call.probes` counts the probes that the procedures ask (`callA_val`: the counted procedures return
the same); `Call.seams` and `Call.rows` are defined by the values of the trees before and after the change. So they count seams that exist, not repairs.

**Not here:** this is the sum in the proof of the theorem, and not a running time. No price: one probe, one seam (`lem:switch`), one row and one position of a
build, all `Õ(1)` in the text, with the single values and the search for `i` in the walk; and the changes of the scores, (F1) and (F2). **Four more kinds of work
have no count; none breaks the bound of the text:**
(a) `External`: the binary search for `[i₁,i₂]` in the first tree of each layer: `Õ(1)` for each of `O(Q log M)` layers, as much as one probe;
(b) seams that are repaired although nothing changes there (always at `x₁` and `x₂+1`; the whole list of (F1); two for each pivot): the proofs of `loc_counts`
and `ext_counts` bound these places, so the same bounds hold; (c) preprocessing: the first `n'` builds, `Õ(n'M) = Õ(n)`, and the tails; it is part (b)
of the theorem, outside of "the first `t'` assignments"; (d) `Õ(1)` for each call: finding the block and the windows, `k*` into `𝒦`, one moving tail, the array, the
report; there are at most `2t'n'` calls. -/
theorem thm_cube_counts {B : ℝ} (hB : 1 ≤ B) : ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    ∀ A, Small n U A → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B →
      1 - (n : ℝ) ^ (-B) ≤ Pr fun χ : Rnd (cubePar n U).M Q =>
        let c := cubePar n U
        let run := c.run (textOps c.S c.M c.Y Q) (fun q => (χ q : ℕ)) A adv
        let count := fun (g : (Fin Q → ℕ) → Call → ℕ) (t' : ℕ) => (total (g fun q => (χ q : ℕ)) (run t').1.calls : ℝ)
        let bound := fun t' : ℕ => (t' : ℝ) * (K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ 2)
        ((run t).2.length = t ∧ ∀ i < t, (run t).2[i]? = some (lisArr n (arrAt A adv (run t).2 (i+1)))) ∧
        ∀ t' ≤ t, count (Call.probes c.S c.M c.Y) t' ≤ bound t' ∧ count (Call.seams c.S c.M c.Y) t' ≤ bound t' ∧ count (Call.rows c.S c.M c.Y) t' ≤ bound t' ∧
          let e := total Call.isLoc (run t').1.calls
          e ≤ 2 * t' ∧ ∃ b, (run t').1.pairs.length = c.n' + e + b ∧ b * c.M ≤ 3 * e * c.S := by
  obtain ⟨K, hK⟩ := error_bound hB
  refine ⟨max K (1200000 * (|K| + 2)), fun n U hn => ?_⟩
  obtain ⟨Q, h1, h1', h2⟩ := hK n U hn
  refine ⟨Q, h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)), fun A hA adv hadv t ht => ?_⟩
  obtain ⟨hS, -, hS', x1⟩ := cubePar_S (U := U) hn
  have H := lem_true_history (cubePar n U) hS hA hadv t Q
  have h3 := h2 t ht
  refine le_trans (b := 1 - ((cubePar n U).n' + 4 * t : ℝ) * (2 * (cubePar n U).M) ^ 2 * (31 / 32) ^ Q) (by linarith) (H.1.trans (Pr_mono fun χ hχ => ?_))
  have T := true_right (c := cubePar n U) hS hA hadv t
  intro c run count bound
  have rt : (run t).2 = (c.true A adv t).2 := (lem_true_history_text c hS hA hadv t Q _ hχ t le_rfl).1
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ln : 1 / 2 ≤ Real.log n := by have := Real.log_two_gt_d9; have := Real.log_le_log (by norm_num) hn'; linarith
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have lN : Real.log n ≤ Real.log (n + U) := Real.log_le_log (by linarith) (by linarith)
  have X : 20000 * (Q + 1) * (c.S + c.n') * (lgY c.Y + (Nat.log 2 c.M + 1)) ≤
      max K (1200000 * (|K| + 2)) * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ 2 := by
    have a1 : (Q : ℝ) + 1 ≤ (|K| + 2) * Real.log (n + U) := by
      have : K * Real.log n ≤ |K| * Real.log (n + U) := mul_le_mul (le_abs_self K) lN (by linarith) (abs_nonneg _)
      linarith
    have a2 : (c.S : ℝ) + c.n' ≤ 4 * (n : ℝ) ^ (1/3 : ℝ) := by have := (cubePar_sum (U := U) hn).2.1; linarith
    have a3 := logs_le (U := U) hn
    have a4 : 0 ≤ (|K| + 2) * Real.log (n + U) := mul_nonneg (by have := abs_nonneg K; linarith) (by linarith)
    calc 20000 * (Q + 1) * (c.S + c.n') * (lgY c.Y + (Nat.log 2 c.M + 1))
        ≤ 20000 * ((|K| + 2) * Real.log (n + U)) * (4 * (n : ℝ) ^ (1/3 : ℝ)) * (15 * Real.log (n + U)) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left a1 (by norm_num)) a2 (by positivity) (by linarith)) a3 (by positivity) (mul_nonneg (by linarith) (by linarith))
      _ = 1200000 * (|K| + 2) * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) (sq_nonneg _)
  refine ⟨by rw [rt]; exact ⟨T.1, T.2.2.2⟩, fun t' ht' => ?_⟩
  obtain ⟨r1, r2, r3, r4⟩ := run_counts hS hA hadv hχ ht'
  have X' := mul_le_mul_of_nonneg_left X (Nat.cast_nonneg (α := ℝ) t')
  exact ⟨r1.trans X', r2.trans X', r3.trans X', r4⟩

end RangeLIS.PaperText
