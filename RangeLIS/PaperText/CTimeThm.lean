import RangeLIS.PaperText.CTimeInit

/-! # Time, 34: `thm:cube-amortised` for the algorithm of the text, with steps -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps

/-- **`thm:cube-amortised` for the algorithm of the text, with steps, in the prices of three black boxes.** One counted program: `initT` (preprocessing) and `textRun` (`Local`,
`External`, `Event`, the builds after `⌊S/2⌋` local events, the reports), with stored copies, trees of tails and the array as its state. With `O(log² n)` random bits, and with
probability at least `1-n^{-B₀}`: (1) all `t` reports are right, and they are those of the run of `thm_cube_a`; (2) preprocessing takes at most `n'(β+M(3τ+1)+8)+9` steps; (3) for
every `t' ≤ t` the first `t'` assignments, with their reports, take at most `t'·K·(log⁶(n+U)·(τ+1)·(n^{1/3}+B) + β/n^{1/3})` steps together; (4) after every `t' ≤ t` assignments
the stored state is right (`RepT`): the array, the tails at all boundaries, and for each block all trees, companions, pivots and layers of all windows equal their definitions.

**Hypotheses, visible as arguments (not proved here):** `Sc` is (F1) and (F2) of §"The scores": the structures with the values `T(x,z)` and with the legs of the pivots,
`τ` steps for a value and at most `B` steps for the change by one point; `Dc` is a balanced search tree, `τ` steps for an operation; `Bd` is `Build` of one copy from the array and
the tails, `β` steps. The text has `τ = Õ(1)`, `B = Õ(S+M/S)`, `β = Õ(M)`; `thm_cube_steps_text` (`CTimeText.lean`) puts this in, uses the search tree of the library for `Dc` (`treeDict`),
and has less of `Build` as a hypothesis. Programs that fulfil the contracts with these prices: `cubeScores`, `cubeDict`, `cubeBuilder` in `CPlanThm.lean`, and with them `thm_cube_amortised_program`.

**Proved here:** everything between them: the probes, the binary searches, the walk of `Local` with its bands and lists `H_p`, the repair of every tree by seams, the new rows for
`k*`, the search for `I` in `External`, the loop with the moving tails, the order of the two events, the amortisation, the tails in preprocessing; and that every
stored object equals its definition after every event (`RepT`).

**Not counted:** the adversary and its list of reports, drawing the random numbers (`O(log² n)` bits), and, as in all of the library, the arithmetic and array reads between two ticks
(`COST_MODEL.md`). Old versions of trees and arrays stay readable: a changed copy is a new one, and `writeA` changes only arrays with one present state. The cap `4SQ+S+2`
for the rounds of the walk is part of the program. -/
theorem thm_cube_steps {B0 : ℝ} (hB0 : 1 ≤ B0) : ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
    let c := cubePar n U
    ∀ (τ b1 B β : ℕ) (b2 : ℕ → ℕ → ℕ) (Sc : Scores c.S c.M c.Y τ b1 b2) (Dc : Dict c.Y τ) (Bd : Builder c Q Sc Dc (lgY c.Y) β), b1 ≤ B →
    (∀ D r, IsScale c.S c.M D → 2 * c.S ≤ D → r * D ≤ c.M → b2 D r ≤ B) →
    ∀ A, Small n U A → ∀ a, Cells c A a → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun χ : Rnd c.M Q =>
        let r : Fin Q → ℕ := fun q => (χ q : ℕ)
        let pre := initT Bd r a
        let run := textRun Bd r (4 * c.S * Q + c.S + 2) pre.val adv
        ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAt A adv (run t).val.2 (i+1)))) ∧
        pre.cost ≤ c.n' * (β + c.M * (3 * τ + 1) + 8) + 9 ∧
        ∀ t' ≤ t, RepT c r Sc Dc (lgY c.Y) (c.true A adv t').1 (run t').val.1 ∧ (run t').val.2 = (c.run (textOps c.S c.M c.Y Q) r A adv t').2 ∧
          ((run t').cost : ℝ) ≤ t' * (K * (Real.log (n + U) ^ 6 * ((τ + 1) * ((n : ℝ) ^ (1/3 : ℝ) + B)) + β / (n : ℝ) ^ (1/3 : ℝ))) := by
  obtain ⟨K, hK⟩ := error_bound hB0
  refine ⟨max K (20000000000 * (|K| + 2) ^ 2), fun n U hn => ?_⟩
  obtain ⟨Q, h1, h1', h2⟩ := hK n U hn
  refine ⟨Q, h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    h1'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_natCast_nonneg _)), ?_⟩
  intro c τ b1 B β b2 Sc Dc Bd hb1 hb2 A hA a ha adv hadv t ht
  obtain ⟨hS, -, -, x1⟩ := cubePar_S (U := U) hn
  have hS' : 2 ≤ c.S := hS
  have H := lem_true_history c hS hA hadv t Q
  have h3 := h2 t ht
  refine le_trans (b := 1 - (c.n' + 4 * t : ℝ) * (2 * c.M) ^ 2 * (31 / 32) ^ Q) (by linarith) (H.1.trans (Pr_mono fun χ hχ => ?_))
  intro r pre run
  have T := true_right (c := c) hS hA hadv t
  have hlam : c.Y + 1 ≤ 2 ^ lgY c.Y := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  obtain ⟨p1, p2⟩ := initT_spec (χ := r) Bd (by omega) hA ha
  have R := textRun_spec (B := B) Bd hS (Nat.succ_pos _) hlam hb1 hb2 hA hadv hχ p1
  have rt : (run t).val.2 = (c.true A adv t).2 := (R t le_rfl).2.1
  refine ⟨by rw [rt]; exact ⟨T.1, T.2.2.2⟩, p2, fun t' ht' => ?_⟩
  obtain ⟨r1, r2, e, b, r3, r4, r5⟩ := R t' ht'
  refine ⟨r1, r2.trans (lem_true_history_text c hS hA hadv t Q _ hχ t' ht').1.symm, ?_⟩
  refine (steps_le hS (Nat.succ_pos _) r3 r4 r5).trans (mul_le_mul_of_nonneg_left ((price_le (U := U) hn h1').trans ?_) (Nat.cast_nonneg _))
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ Real.log (n + U) := Real.log_nonneg (by linarith)
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The prices of the text in the bound of `thm_cube_steps`: `L` is the logarithm, `x = n^{1/3}`. -/
theorem Cube.log_sum {L x D τ B β m M : ℝ} {C : ℕ} (hL : 1 / 2 ≤ L) (hx : 1 ≤ x) (hD : 0 ≤ D) (τ0 : 0 ≤ τ) (B0 : 0 ≤ B) (β0 : 0 ≤ β) (M0 : 0 ≤ M) (h1 : τ ≤ D * L ^ C)
    (h2 : B ≤ D * x * L ^ C) (h3 : β ≤ D * x ^ 2 * L ^ C) (h4 : m ≤ 2 * x) (h5 : M ≤ 4 * x ^ 2) :
    L ^ 6 * ((τ + 1) * (x + B)) + β / x ≤ ((D + 2 ^ C) ^ 2 + D * 2 ^ (C + 6)) * x * L ^ (2 * C + 6) ∧
    m * (β + M * (3 * τ + 1) + 8) + 9 ≤ (26 * D * 2 ^ (C + 6) + 33 * 2 ^ (2 * C + 6)) * x ^ 3 * L ^ (2 * C + 6) := by
  have L0 : 0 < L := by linarith
  have one : ∀ k : ℕ, 1 ≤ 2 ^ k * L ^ k := fun k => by rw [← mul_pow]; exact one_le_pow₀ (by linarith)
  have x0 : 0 < x := by linarith
  have pC : 0 ≤ L ^ C := by positivity
  have e1 : L ^ (2 * C + 6) = L ^ C * L ^ (C + 6) := by rw [← pow_add]; congr 1; omega
  have a1 : τ + 1 ≤ (D + 2 ^ C) * L ^ C := by have := one C; rw [add_mul]; linarith
  have a2 : x + B ≤ x * ((D + 2 ^ C) * L ^ C) := by
    have := mul_le_mul_of_nonneg_left (one C) x0.le
    have e : x * ((D + 2 ^ C) * L ^ C) = D * x * L ^ C + x * (2 ^ C * L ^ C) := by ring
    rw [e]; linarith
  have a3 : β / x ≤ D * x * L ^ C := by
    rw [div_le_iff₀ x0]; have e : D * x * L ^ C * x = D * x ^ 2 * L ^ C := by ring
    rw [e]; exact h3
  have a4 : D * L ^ C ≤ D * L ^ C * (2 ^ (C + 6) * L ^ (C + 6)) := le_mul_of_one_le_right (by positivity) (one _)
  constructor
  · have b1 : (τ + 1) * (x + B) ≤ (D + 2 ^ C) * L ^ C * (x * ((D + 2 ^ C) * L ^ C)) := mul_le_mul a1 a2 (by linarith) (by positivity)
    have b2 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ L ^ 6)
    have b3 := mul_le_mul_of_nonneg_left a4 x0.le
    have e2 : L ^ 6 * ((D + 2 ^ C) * L ^ C * (x * ((D + 2 ^ C) * L ^ C))) = (D + 2 ^ C) ^ 2 * x * L ^ (2 * C + 6) := by ring
    have e3 : x * (D * L ^ C * (2 ^ (C + 6) * L ^ (C + 6))) = D * 2 ^ (C + 6) * x * L ^ (2 * C + 6) := by rw [e1]; ring
    have e4 : ((D + 2 ^ C) ^ 2 + D * 2 ^ (C + 6)) * x * L ^ (2 * C + 6) = (D + 2 ^ C) ^ 2 * x * L ^ (2 * C + 6) + D * 2 ^ (C + 6) * x * L ^ (2 * C + 6) := by ring
    rw [e2] at b2; rw [e3] at b3; rw [e4]
    have : D * x * L ^ C = x * (D * L ^ C) := by ring
    linarith
  · have x2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
    have x3 : 1 ≤ x ^ 3 := one_le_pow₀ hx
    have c1 : M * (3 * τ + 1) ≤ 4 * x ^ 2 * (3 * (D * L ^ C) + 1) := mul_le_mul h5 (by linarith) (by linarith) (by positivity)
    have c2 : β + M * (3 * τ + 1) + 8 ≤ x ^ 2 * (13 * (D * L ^ C) + 12) := by
      have e : x ^ 2 * (13 * (D * L ^ C) + 12) = D * x ^ 2 * L ^ C + 4 * x ^ 2 * (3 * (D * L ^ C) + 1) + 8 * x ^ 2 := by ring
      rw [e]; linarith
    have c3 : m * (β + M * (3 * τ + 1) + 8) ≤ 2 * x * (x ^ 2 * (13 * (D * L ^ C) + 12)) := mul_le_mul h4 c2 (by positivity) (by positivity)
    have e5 : 2 * x * (x ^ 2 * (13 * (D * L ^ C) + 12)) = x ^ 3 * (26 * (D * L ^ C)) + 24 * x ^ 3 := by ring
    have c4 := mul_le_mul_of_nonneg_left a4 (by positivity : 0 ≤ 26 * x ^ 3)
    have c5 := mul_le_mul_of_nonneg_left (one (2 * C + 6)) (by positivity : 0 ≤ 33 * x ^ 3)
    have e6 : (26 * D * 2 ^ (C + 6) + 33 * 2 ^ (2 * C + 6)) * x ^ 3 * L ^ (2 * C + 6) = 26 * x ^ 3 * (D * L ^ C * (2 ^ (C + 6) * L ^ (C + 6))) + 33 * x ^ 3 * (2 ^ (2 * C + 6) * L ^ (2 * C + 6)) := by
      rw [e1]; ring
    rw [e5] at c3; rw [e6]; linarith

end RangeLIS.PaperText
