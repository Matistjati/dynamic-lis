import RangeLIS.Curve.DRun
import RangeLIS.PaperText.EAnswersRun
import RangeLIS.PaperText.FExamples

/-!
# Letter D: B3 for the actual file, and that its conditions can hold

**Paper:** `lem:dense`.

`Whole.world n A` is the file of paper 2 for the array `A[1..n]`: operations are assignments and reports, the events are the points that disappear and appear, the answers are `LIS(A[l..r])`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Sample

open RangeLIS.PaperText.Below
open RangeLIS.Gap (slotN)

/-- **B3 for the file.**  No hypothesis on the world is left: for every array, every adversary that sees only the answers and every number `t ≤ n^B` of operations, with probability at least `1 - n^(-B)` the sample is dense for all cells at all dates. -/
theorem file_dense (B n : ℕ) (hn : 1 ≤ n) (A : ℕ → ℤ) (adv : List (Option ℕ) → {o : PaperText.E.Op // o.In n}) (t : ℕ) (ht : t ≤ n ^ B) :
    1 - (n : ℝ) ^ (-(B : ℝ)) ≤ Pr {χ : Omega (draws B n) (bits n) |
      AllDense (bins n) (bits n) (slotN n) n ((Whole.world n A).pts (Whole.world n A).init) ((Whole.world n A).events adv t) (num χ)} :=
  all_dense B n (slotN n) hn (Whole.file_facts hn A).1.2.1 (Whole.world n A) (Whole.world_ok hn A) adv t ht

/-- **The run of a program on the file.**  If the program answers right whenever the sample is dense on the events so far, then with probability at least `1 - n^(-B)` all its answers are right and the sample is dense in the actual run. -/
theorem file_run_dense (B n : ℕ) (hn : 1 ≤ n) (A : ℕ → ℤ) (adv : List (Option ℕ) → {o : PaperText.E.Op // o.In n}) (t : ℕ) (ht : t ≤ n ^ B)
    (alg : Omega (draws B n) (bits n) → List {o : PaperText.E.Op // o.In n} → {o : PaperText.E.Op // o.In n} → Option ℕ)
    (right : ∀ χ ops o, AllDense (bins n) (bits n) (slotN n) n ((Whole.world n A).pts (Whole.world n A).init) ((Whole.world n A).play (ops ++ [o])).2 (num χ) →
      alg χ ops o = (Whole.world n A).ans ((Whole.world n A).play ops).1 o) :
    1 - (n : ℝ) ^ (-(B : ℝ)) ≤ Pr {χ : Omega (draws B n) (bits n) |
      (∀ s ≤ t, runOf alg adv χ s = (trueOps (Whole.world n A) adv s, ((Whole.world n A).hist adv s).2)) ∧
        AllDense (bins n) (bits n) (slotN n) n ((Whole.world n A).pts (Whole.world n A).init) ((Whole.world n A).play (runOf alg adv χ t).1).2 (num χ)} :=
  run_dense B n (slotN n) hn (Whole.file_facts hn A).1.2.1 (Whole.world n A) (Whole.world_ok hn A) adv t ht alg right

/-! ### The conditions can hold -/

/-- **For `B ≥ 1`, `n ≥ 2` some outcome is dense**, in every world and against every adversary. -/
theorem dense_exists {Op Ans : Type} (B n X : ℕ) (hB : 1 ≤ B) (hn : 2 ≤ n) (hX : X ≤ 12 * n) (W : World Op Ans) (hW : W.Ok X) (adv : List Ans → Op) (t : ℕ) (ht : t ≤ n ^ B) :
    ∃ χ : Omega (draws B n) (bits n), AllDense (bins n) (bits n) X n (W.pts W.init) (W.events adv t) (num χ) := by
  by_contra hno
  push Not at hno
  have h := all_dense B n X (by omega) hX W hW adv t ht
  rw [show {χ : Omega (draws B n) (bits n) | AllDense (bins n) (bits n) X n (W.pts W.init) (W.events adv t) (num χ)} = ∅ from Set.eq_empty_of_forall_notMem fun χ k => hno χ k, Pr_empty] at h
  have : (n : ℝ) ^ (-(B : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn) (by simp; omega)
  linarith

/-- The same for the file. -/
theorem file_dense_exists (B n : ℕ) (hB : 1 ≤ B) (hn : 2 ≤ n) (A : ℕ → ℤ) (adv : List (Option ℕ) → {o : PaperText.E.Op // o.In n}) (t : ℕ) (ht : t ≤ n ^ B) :
    ∃ χ : Omega (draws B n) (bits n), AllDense (bins n) (bits n) (slotN n) n ((Whole.world n A).pts (Whole.world n A).init) ((Whole.world n A).events adv t) (num χ) :=
  dense_exists B n (slotN n) hB hn (Whole.file_facts (by omega) A).1.2.1 (Whole.world n A) (Whole.world_ok (by omega) A) adv t ht

/-- For `n = 2^50` the text's constants allow a cell to live through an event: `M ≤ n`. -/
theorem bins_le : bins (2 ^ 50) ≤ 2 ^ 50 := by
  have h : bits (2 ^ 50) ≤ 57 := by unfold bits NN; exact Nat.clog_le_of_le_pow (by norm_num)
  unfold bins
  calc 256 * bits (2 ^ 50) ^ 6 ≤ 256 * 57 ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 6)
    _ ≤ 2 ^ 50 := by norm_num

/-- **`Use.Ok` with an event inside the span.**  The points `(1,1), …, (n,n)` with `n = 2^50`, and the event that `(1,1)` disappears: the cell with all slots and all heights is still in use after it, and at birth this crossing has a high cell. -/
theorem use_exists : ∃ (u : Use) (es : List Ev), Use.Ok (bins (2 ^ 50)) (2 ^ 50) (2 ^ 50) (diag (2 ^ 50)) es u ∧ u.d₀ < u.d ∧
    ((evsAt (2 ^ 50) (2 ^ 50) es u.g u.d₀ u.d).filter fun e => decide (e.InBox u.a u.b u.x₁ u.z₂)).length = 1 ∧
    (Node.mk 0 (2 ^ 50 : ℕ) (diag (2 ^ 50)) 0 (2 ^ 50 : ℕ) (bins (2 ^ 50)) 1).highs.Nonempty := by
  have hb := bins_le
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ 50 := ⟨_, rfl⟩
  have n2 : 2 ≤ n := by rw [hn]; norm_num
  rw [← hn] at hb ⊢
  have full : n ≤ tr (diag n) 0 n 0 n := diag_tr le_rfl
  have box : Ev.InBox 0 n 0 n ⟨(1, 1), false⟩ := ⟨by norm_num, by push_cast; omega, by norm_num, by push_cast; omega⟩
  have one : ((evsAt n n [⟨(1, 1), false⟩] false 0 1).filter fun e => decide (e.InBox 0 n 0 n)).length = 1 := by
    change ([(⟨(1, 1), false⟩ : Ev)].filter fun e => decide (e.InBox 0 n 0 n)).length = 1
    rw [List.filter_cons, if_pos (decide_eq_true box)]; rfl
  refine ⟨⟨false, 0, 1, 0, n, 0, n⟩, [⟨(1, 1), false⟩], ⟨⟨Nat.zero_le _, le_rfl⟩, ⟨le_rfl, Int.natCast_nonneg _, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ?_, ?_⟩, Nat.zero_lt_one, one, ?_⟩
  · change 1 ≤ tr (diag n) 0 n 0 n
    omega
  · change bins n * ((evsAt n n [⟨(1, 1), false⟩] false 0 1).filter fun e => decide (e.InBox 0 n 0 n)).length ≤ tr (diag n) 0 n 0 n
    rw [one]; omega
  · obtain ⟨k, hk, k1, k2⟩ : ∃ k : ℕ, mid 0 n = k ∧ 1 ≤ k ∧ k ≤ n := ⟨(n + 1) / 2, by unfold mid; push_cast; rw [zero_add], by omega, by omega⟩
    have h1 : k ≤ tr (diag n) 0 n 0 k := diag_tr k2
    refine ⟨_, Node.mem_highs.2 ⟨0, n, ⟨⟨le_rfl, ?_⟩, ?_, le_rfl⟩, fun low => ?_, rfl⟩⟩
    · change 0 < mid 0 n; rw [hk]; exact_mod_cast k1
    · change mid 0 n ≤ n; rw [hk]; exact_mod_cast k2
    · have h2 : tr (diag n) 0 n 0 (mid 0 n) < 1 := low.1
      rw [hk] at h2
      omega

end RangeLIS.Curve.Sample
