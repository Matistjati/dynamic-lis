import RangeLIS.PaperText.XGapSingle
import RangeLIS.PaperText.XGapMemory

/-!
# Deterministic structures for arrays of cells, and the sizes for cor:line

A theorem of paper 1 speaks of the structure after any list `ops` of assignments (`afterV`).  `det_right`, `det_edits`: from there to the runs of `XGapDefs.lean`, with one single "outcome of the random bits".  `line_sizes`: "the factor `lg² n` goes into `ε`".
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.Headline (prob)

section det
variable (V : Dyn Unit Arr (ℕ × Option ℤ))

/-- The state after the assignments `ops`. -/
def afterV (a : Arr) (ops : List (ℕ × Option ℤ)) : V.State := ops.foldl (fun σ o => (V.edit σ o).val) (V.start () a).val

theorem afterV_snoc (a : Arr) (ops : List (ℕ × Option ℤ)) (o : ℕ × Option ℤ) : afterV V a (ops ++ [o]) = (V.edit (afterV V a ops) o).val := by
  rw [afterV, List.foldl_append]; rfl

theorem opsApply_snoc (a : Arr) (ops : List (ℕ × Option ℤ)) (o : ℕ × Option ℤ) : opsApply a (ops ++ [o]) = (opsApply a ops).set o.1 o.2 := by
  rw [opsApply, List.foldl_append]; rfl

theorem det_right {a : Arr} {Q : ℝ} (h : ∀ ops l r, (V.ask (afterV V a ops) l r).val = rangeLis (opsApply a ops) l r ∧ ((V.ask (afterV V a ops) l r).cost : ℝ) ≤ Q) : ∀ (qs : List (Op (ℕ × Option ℤ))) (ops : List (ℕ × Option ℤ)),
    AllRight cellsW (playOn V cellsW (afterV V a ops) (opsApply a ops) qs) ∧ AsksLe (playOn V cellsW (afterV V a ops) (opsApply a ops) qs) Q
  | [], _ => ⟨fun _ he => by (cases he), fun _ he => by (cases he)⟩
  | .edit o :: qs, ops => by
    have ih := det_right h qs (ops ++ [o])
    rw [afterV_snoc, opsApply_snoc] at ih
    exact ⟨right_edit.2 ih.1, asks_edit.2 ih.2⟩
  | .ask l r :: qs, ops => by
    have ih := det_right h qs ops
    exact ⟨right_ask.2 ⟨congrArg some (h ops l r).1, ih.1⟩, asks_ask.2 ⟨(h ops l r).2, ih.2⟩⟩

theorem det_single {a : Arr} {U : ℝ} (h : ∀ ops o, ((V.edit (afterV V a ops) o).cost : ℝ) ≤ U) : ∀ (qs : List (Op (ℕ × Option ℤ))) (ops : List (ℕ × Option ℤ)), EditsLe (playOn V cellsW (afterV V a ops) (opsApply a ops) qs) U
  | [], _ => fun _ he => by (cases he)
  | .edit o :: qs, ops => fun e he hh => by
    have ih := det_single h qs (ops ++ [o])
    rw [afterV_snoc, opsApply_snoc] at ih
    rcases List.mem_cons.1 he with rfl | he
    · exact h ops o
    · exact ih e he hh
  | .ask l r :: qs, ops => fun e he hh => by
    rcases List.mem_cons.1 he with rfl | he
    · cases hh
    · exact det_single h qs ops e he hh

/-- `total ops`: the steps of the assignments `ops` together. -/
theorem det_total {a : Arr} {total : List (ℕ × Option ℤ) → ℕ} (h : ∀ ops o, total (ops ++ [o]) = total ops + (V.edit (afterV V a ops) o).cost) : ∀ (qs : List (Op (ℕ × Option ℤ))) (ops : List (ℕ × Option ℤ)),
    total ops + (editTimes (playOn V cellsW (afterV V a ops) (opsApply a ops) qs)).sum = total (ops ++ editsOf qs) ∧ (editTimes (playOn V cellsW (afterV V a ops) (opsApply a ops) qs)).length = (editsOf qs).length
  | [], ops => ⟨congrArg total (List.append_nil ops).symm, rfl⟩
  | .edit o :: qs, ops => by
    have ih := det_total h qs (ops ++ [o])
    rw [afterV_snoc, opsApply_snoc, h, List.append_assoc] at ih
    have e : editTimes (playOn V cellsW (afterV V a ops) (opsApply a ops) (.edit o :: qs)) = (V.edit (afterV V a ops) o).cost :: editTimes (playOn V cellsW (V.edit (afterV V a ops) o).val ((opsApply a ops).set o.1 o.2) qs) := rfl
    have e' : editsOf (.edit o :: qs) = o :: editsOf qs := rfl
    rw [e, e', List.sum_cons, List.length_cons, List.length_cons, ih.2]
    exact ⟨by rw [← Nat.add_assoc]; exact ih.1, rfl⟩
  | .ask l r :: qs, ops => det_total h qs ops

end det

/-- With one outcome, a probability of `1` is certainty. -/
theorem prob_unit {p : Unit → Prop} (h : 1 - (0 : ℝ) ≤ prob {()} p) : p () := by
  classical
  by_contra c
  have : prob {()} p = 0 := by
    unfold prob
    rw [Finset.filter_false_of_mem fun x _ => c, Finset.card_empty, Nat.cast_zero, zero_div]
  rw [this] at h; norm_num at h

/-! ### Sizes -/

theorem slot_pow {ε x : ℝ} {n : ℕ} (hn : 1 ≤ n) (h0 : 0 ≤ x) (h1 : x ≤ 1 + ε) : ((slotN n : ℝ) + 1) ^ x ≤ 12 ^ (1 + ε) * ((n : ℝ) + 1) ^ x := by
  have s1 : (slotN n : ℝ) ≤ 12 * n := by exact_mod_cast slotN_le' hn
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ((slotN n : ℝ) + 1) ^ x ≤ (12 * ((n : ℝ) + 1)) ^ x := Real.rpow_le_rpow (by positivity) (by linarith) h0
    _ = 12 ^ x * ((n : ℝ) + 1) ^ x := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1) (by positivity)

theorem lg_eps {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, (lg n : ℝ) ^ 2 ≤ K * ((n : ℝ) + 1) ^ ε := by
  obtain ⟨K, h⟩ := Corridor.phiStmt 8 ε hε
  refine ⟨|K|, abs_nonneg K, fun n => ?_⟩
  have h1 : lg n ^ 2 * Corridor.Phi 0 n ≤ Corridor.Phi (0 + 4 * 2) n := Corridor.lg_pow_mul_phi 2 0 n
  have h2 : Corridor.Phi 0 n = 1 := by rw [Corridor.Phi, Nat.zero_mul, pow_zero]
  rw [h2, Nat.mul_one] at h1
  have h3 : (lg n : ℝ) ^ 2 ≤ Corridor.Phi 8 n := by exact_mod_cast h1
  exact h3.trans ((h n).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)))

/-- "The factor `lg² n` goes into `ε`": from the constant `K` of cor:line with `ε/2` for the array to one constant for the list. -/
theorem line_sizes (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ (a : ℝ) (n : ℕ), 0 ≤ a → a ≤ 1 → 1 ≤ n → let N := ((slotN n : ℝ) + 1); let M := ((n : ℝ) + 1); let U := |K| * N ^ (1 - a + ε / 2)
    |K| * N ^ (1 + ε / 2) + 240 * n ≤ R * M ^ (1 + ε) ∧ |K| * N ^ (a + ε / 2) + 2 * lg n + 4 ≤ R * M ^ (a + ε) ∧ 5 * lg n ^ 2 * (U + 20) ≤ R * M ^ (1 - a + ε) ∧
      U + 4 * lg n + 23 ≤ R * M ^ (1 - a + ε) ∧ 5 * lg n ^ 2 * (U + 17) + 4 * lg n + 6 ≤ R * M ^ (1 - a + ε) := by
  obtain ⟨G, G0, hG⟩ := lg_eps (ε := ε / 2) (by linarith)
  set c : ℝ := 12 ^ (1 + ε)
  have c0 : 0 ≤ c := by positivity
  have k0 := abs_nonneg K
  refine ⟨|K| * c + 240 + 3 * G + 5 * G * (|K| * c + 20), fun a n h0 h1 hn => ?_⟩
  intro N M U
  have M1 : 1 ≤ M := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                        change 1 ≤ (n : ℝ) + 1; linarith
  have Mpos : 0 < M := by linarith
  have mono : ∀ x y : ℝ, x ≤ y → M ^ x ≤ M ^ y := fun x y h => Real.rpow_le_rpow_of_exponent_le M1 h
  have l2 : (2 : ℝ) ≤ lg n := by exact_mod_cast two_le_lg n
  have hG' : (lg n : ℝ) ^ 2 ≤ G * M ^ (ε / 2) := hG n
  have Kc : 0 ≤ |K| * c := mul_nonneg k0 c0
  have kc : 0 ≤ 5 * G * (|K| * c + 20) := mul_nonneg (by linarith) (by linarith)
  have grow : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 + ε → x ≤ y → |K| * N ^ x ≤ |K| * c * M ^ y := fun x y hx hx' hy => by
    calc |K| * N ^ x ≤ |K| * (c * M ^ x) := mul_le_mul_of_nonneg_left (slot_pow hn hx hx') k0
      _ ≤ |K| * (c * M ^ y) := by gcongr
      _ = _ := by ring
  have upd : 5 * (lg n : ℝ) ^ 2 * (U + 20) ≤ 5 * G * (|K| * c + 20) * M ^ (1 - a + ε) := by
    have u1 : U + 20 ≤ (|K| * c + 20) * M ^ (1 - a + ε / 2) := by
      have := grow (1 - a + ε / 2) (1 - a + ε / 2) (by linarith) (by linarith) le_rfl
      have one : 1 ≤ M ^ (1 - a + ε / 2) := Real.one_le_rpow M1 (by linarith)
      linarith
    have u0 : 0 ≤ U + 20 := by positivity
    calc 5 * (lg n : ℝ) ^ 2 * (U + 20) ≤ 5 * (G * M ^ (ε / 2)) * ((|K| * c + 20) * M ^ (1 - a + ε / 2)) := by gcongr
      _ = 5 * G * (|K| * c + 20) * (M ^ (ε / 2) * M ^ (1 - a + ε / 2)) := by ring
      _ = _ := by rw [← Real.rpow_add Mpos]; congr 2; ring
  have U0 : 0 ≤ U := by positivity
  have upd' : 5 * (lg n : ℝ) ^ 2 * (U + 20) ≤ (|K| * c + 240 + 3 * G + 5 * G * (|K| * c + 20)) * M ^ (1 - a + ε) :=
    upd.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  refine ⟨?_, ?_, upd', le_trans ?_ upd', le_trans ?_ upd'⟩
  · have g1 := grow (1 + ε / 2) (1 + ε) (by linarith) (by linarith) (by linarith)
    have g2 : (n : ℝ) ≤ M ^ (1 + ε) := by
      calc (n : ℝ) ≤ M := by change (n : ℝ) ≤ n + 1; linarith
        _ = M ^ (1 : ℝ) := (Real.rpow_one M).symm
        _ ≤ _ := mono _ _ (by linarith)
    calc _ ≤ (|K| * c + 240) * M ^ (1 + ε) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have g1 := grow (a + ε / 2) (a + ε) (by linarith) (by linarith) (by linarith)
    have g2 : 2 * (lg n : ℝ) + 4 ≤ 3 * lg n ^ 2 := by nlinarith
    have g3 : G * M ^ (ε / 2) ≤ G * M ^ (a + ε) := mul_le_mul_of_nonneg_left (mono _ _ (by linarith)) G0
    calc _ ≤ (|K| * c + 3 * G) * M ^ (a + ε) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · nlinarith [mul_nonneg U0 (by nlinarith : (0 : ℝ) ≤ 5 * lg n ^ 2 - 1)]
  · nlinarith

end RangeLIS.PaperText.XGap
