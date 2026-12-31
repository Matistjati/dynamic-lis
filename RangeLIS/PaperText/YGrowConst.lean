import RangeLIS.PaperText.YGrowPr
import RangeLIS.PaperText.YGapListGrow

/-!
# Lists of any length: the constants

The structures for `N` places have the bounds `K₀ N log^C(N+U)` for preprocessing, `K₀ N^{1/3} log^C(N+U)` for an operation, and `K₀ log² N` for the random bits. Then every insertion and deletion pays `R ℓ = O(log^C(ℓ+U))` for the next build, and the bounds for a list of `m` places hold with `max(n, m)` in place of `N` and `growK` in place of `K₀` (`laws`).
`good_out`: a good outcome in the words of the theorems.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube.GrowList

open RangeLIS.PaperText Steps RangeLIS.Gap
open RangeLIS.PaperText.XGap (Edit Near startG)
open RangeLIS.PaperText.Cube.GapList (isSet IsAdvL)

/-- `Q b` bits in a row as `Q` numbers of `b` bits each. -/
def rows (Q b : ℕ) : (Fin (Q * b) → Fin 2) ≃ (Fin Q → Fin b → Fin 2) := (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)

/-- The constant for lists of any length. -/
noncomputable def growK (K₀ : ℝ) (C : ℕ) : ℝ := (10 * K₀ + 247) * 4 ^ C

/-- The bound for one operation, on a list of `m` places. -/
noncomputable def opB (K : ℝ) (C U n m : ℕ) : ℝ := K * ((max n m : ℕ) : ℝ) ^ (1/3 : ℝ) * Real.log ((max n m : ℕ) + U) ^ C

/-- What an insertion or deletion pays for the next build. -/
noncomputable def payB (K₀ : ℝ) (C U ℓ : ℕ) : ℝ := 8 * K₀ * Real.log (4 * ℓ + U) ^ C + 246

/-- `log(8M + U) ≤ 4 log(M + U)`, and `1 ≤ (4 log(M + U))^C`. -/
theorem log_eight {M : ℕ} (hM : 2 ≤ M) (U C : ℕ) {y : ℝ} (h0 : 1 ≤ y) (hy : y ≤ 8 * M) : Real.log (y + U) ^ C ≤ 4 ^ C * Real.log (M + U) ^ C ∧ 1 ≤ 4 ^ C * Real.log (M + U) ^ C ∧ 0 ≤ Real.log (y + U) := by
  have h1 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hU : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have h2 := Real.log_two_gt_d9
  have h3 : Real.log 2 ≤ Real.log (M + U) := Real.log_le_log (by norm_num) (by linarith)
  have h4 : 0 ≤ Real.log (y + U) := Real.log_nonneg (by linarith)
  have h5 : Real.log (y + U) ≤ 4 * Real.log (M + U) := by
    rw [show 4 * Real.log (M + U) = Real.log (((M : ℝ) + U) ^ 4) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by linarith) ?_
    have h6 : (2 : ℝ) ^ 3 ≤ ((M : ℝ) + U) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    calc y + U ≤ 2 ^ 3 * ((M : ℝ) + U) := by linarith
      _ ≤ ((M : ℝ) + U) ^ 3 * ((M : ℝ) + U) := mul_le_mul_of_nonneg_right h6 (by linarith)
      _ = _ := by ring
  rw [← mul_pow]
  exact ⟨pow_le_pow_left₀ h4 h5 C, one_le_pow₀ (by linarith), h4⟩

theorem upd_bound {K₀ : ℝ} (hK : 0 ≤ K₀) {n : ℕ} (hn : 2 ≤ n) (C U : ℕ) {ℓ m : ℕ} (h : Near n ℓ m) :
    K₀ * ((2 * ℓ : ℕ) : ℝ) ^ (1/3 : ℝ) * Real.log ((2 * ℓ : ℕ) + U) ^ C + 1 + payB K₀ C U ℓ ≤ opB (growK K₀ C) C U n m := by
  obtain ⟨h1, h2⟩ := h
  unfold opB payB growK
  have hM : 2 ≤ max n m := hn.trans (le_max_left _ _)
  generalize max n m = M at *
  have r1 : (ℓ : ℝ) ≤ 2 * M := by exact_mod_cast h2
  have r2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hn.trans h1
  have r3 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨a1, a2, a3⟩ := log_eight hM U C (y := ((2 * ℓ : ℕ) : ℝ)) (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨b1, -, b3⟩ := log_eight hM U C (y := 4 * (ℓ : ℝ)) (by linarith) (by linarith)
  have c1 : ((2 * ℓ : ℕ) : ℝ) ^ (1/3 : ℝ) ≤ 2 * (M : ℝ) ^ (1/3 : ℝ) := by
    calc ((2 * ℓ : ℕ) : ℝ) ^ (1/3 : ℝ) ≤ (8 * (M : ℝ)) ^ (1/3 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) (by push_cast; linarith) (by norm_num)
      _ = 2 * (M : ℝ) ^ (1/3 : ℝ) := by rw [Real.mul_rpow (by norm_num) (by linarith), show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have c2 : 1 ≤ (M : ℝ) ^ (1/3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  set x : ℝ := (M : ℝ) ^ (1/3 : ℝ)
  set L : ℝ := 4 ^ C * Real.log (M + U) ^ C
  have d1 : K₀ * ((2 * ℓ : ℕ) : ℝ) ^ (1/3 : ℝ) * Real.log ((2 * ℓ : ℕ) + U) ^ C ≤ K₀ * (2 * x) * L := by gcongr
  have d2 : 8 * K₀ * Real.log (4 * ℓ + U) ^ C ≤ 8 * K₀ * L := by gcongr
  have d3 : K₀ * L ≤ K₀ * L * x := le_mul_of_one_le_right (by positivity) c2
  have d4 : 1 ≤ L * x := one_le_mul_of_one_le_of_one_le a2 c2
  calc _ ≤ K₀ * (2 * x) * L + 1 + (8 * K₀ * L + 246) := by linarith
    _ ≤ (10 * K₀ + 247) * (L * x) := by nlinarith
    _ = _ := by ring

theorem pay_bound {K₀ : ℝ} (hK : 0 ≤ K₀) {n : ℕ} (hn : 2 ≤ n) (C U : ℕ) {ℓ ℓ' : ℕ} (h : n ≤ ℓ) (h1 : n ≤ ℓ') (h2 : ℓ' ≤ 2 * ℓ) :
    120 * ℓ + (K₀ * (2 * ℓ' : ℕ) * Real.log ((2 * ℓ' : ℕ) + U) ^ C + ℓ' + 2) ≤ ((ℓ / 2 + 1 : ℕ) : ℝ) * payB K₀ C U ℓ := by
  have r1 : (ℓ' : ℝ) ≤ 2 * ℓ := by exact_mod_cast h2
  have r2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hn.trans h
  have r3 : (2 : ℝ) ≤ ℓ' := by exact_mod_cast hn.trans h1
  have hU : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have r4 : (ℓ : ℝ) / 2 ≤ ((ℓ / 2 + 1 : ℕ) : ℝ) := by
    have : (ℓ : ℝ) ≤ 2 * ((ℓ / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ℓ ≤ 2 * (ℓ / 2 + 1))
    linarith
  have l0 : 0 ≤ Real.log ((2 * ℓ' : ℕ) + U) := Real.log_nonneg (by push_cast; linarith)
  have l1 : Real.log ((2 * ℓ' : ℕ) + U) ≤ Real.log (4 * ℓ + U) := Real.log_le_log (by push_cast; linarith) (by push_cast; linarith)
  have p0 : 0 ≤ Real.log (4 * ℓ + U) ^ C := pow_nonneg (l0.trans l1) C
  have d1 : K₀ * (2 * ℓ' : ℕ) * Real.log ((2 * ℓ' : ℕ) + U) ^ C ≤ K₀ * (4 * ℓ) * Real.log (4 * ℓ + U) ^ C := by
    have : ((2 * ℓ' : ℕ) : ℝ) ≤ 4 * ℓ := by push_cast; linarith
    gcongr
  have d2 : 0 ≤ payB K₀ C U ℓ := by unfold payB; positivity
  calc _ ≤ (ℓ : ℝ) / 2 * payB K₀ C U ℓ := by unfold payB; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right r4 d2

variable {F : Fam} {U n : ℕ} {J₁ : (N : ℕ) → F.Mem N → GapSt × F.St N → Prop} {J₂ : (N : ℕ) → F.Mem N → GapSt × F.St N → Edit → Prop}

/-- **The laws**, from bounds for each `N`. -/
theorem laws {K₀ δ : ℝ} {C T : ℕ} (hn : 2 ≤ n) (hK : 0 ≤ K₀) (lay : ∀ N u xs, xs.length ≤ N → (F.start N u xs).val.2.1 = (startG N xs).val)
    (fine : ∀ N, 2 * n ≤ N → ∀ xs : List (Option ℤ), xs.length ≤ N → (∀ v, some v ∈ xs → |v| ≤ (U : ℤ)) → ∀ adv, IsAdvL U adv → ∀ t ≤ T,
      1 - δ ≤ Pr fun u => Fine F U N (J₁ _) (J₂ _) (K₀ * N * Real.log (N + U) ^ C) (K₀ * (N : ℝ) ^ (1/3 : ℝ) * Real.log (N + U) ^ C) xs adv t u)
    (bits : ∀ N, 2 ≤ N → (F.need N : ℝ) ≤ K₀ * Real.log N ^ 2) :
    Laws F U n J₁ J₂ (n + T) T ⌊4 * K₀ * Real.log (n + T) ^ 2⌋₊ δ (fun ℓ => K₀ * (2 * ℓ : ℕ) * Real.log ((2 * ℓ : ℕ) + U) ^ C) (fun ℓ => K₀ * ((2 * ℓ : ℕ) : ℝ) ^ (1/3 : ℝ) * Real.log ((2 * ℓ : ℕ) + U) ^ C) (payB K₀ C U)
      (opB (growK K₀ C) C U n) where
  pos := by omega
  lay := lay
  fine := fun ℓ h _ xs hx => fine (2 * ℓ) (by omega) xs hx
  bits := fun ℓ h h' => by
    refine Nat.le_floor ((bits (2 * ℓ) (by omega)).trans ?_)
    have r1 : (ℓ : ℝ) ≤ n + T := by exact_mod_cast h'
    have r2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hn.trans h
    have l0 : 0 ≤ Real.log ((2 * ℓ : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
    have l1 : Real.log ((2 * ℓ : ℕ) : ℝ) ≤ 2 * Real.log (n + T) := by
      rw [show 2 * Real.log (n + T) = Real.log (((n : ℝ) + T) ^ 2) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by push_cast; linarith) (by push_cast; nlinarith)
    calc K₀ * Real.log ((2 * ℓ : ℕ) : ℝ) ^ 2 ≤ K₀ * (2 * Real.log (n + T)) ^ 2 := by gcongr
      _ = _ := by ring
  R0 := fun ℓ => by
    have : 0 ≤ Real.log (4 * (ℓ : ℝ) + U) := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | h
      · rw [Nat.cast_zero, mul_zero, zero_add]; exact Real.log_natCast_nonneg _
      · have : (1 : ℝ) ≤ ℓ := by exact_mod_cast h
        have hU : (0 : ℝ) ≤ U := Nat.cast_nonneg _
        exact Real.log_nonneg (by linarith)
    unfold payB; positivity
  pay := fun ℓ ℓ' h h1 h2 => pay_bound hK hn C U h h1 h2
  upd := fun ℓ m h => upd_bound hK hn C U h

/-- The first build. -/
theorem start_bound {K₀ : ℝ} (hK : 0 ≤ K₀) (hn : 2 ≤ n) (C U : ℕ) : K₀ * (2 * n : ℕ) * Real.log ((2 * n : ℕ) + U) ^ C + (n : ℕ) + 2 ≤ growK K₀ C * n * Real.log (n + U) ^ C := by
  have r1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨a1, a2, -⟩ := log_eight hn U C (y := ((2 * n : ℕ) : ℝ)) (by push_cast; linarith) (by push_cast; linarith)
  unfold growK
  set L : ℝ := 4 ^ C * Real.log (n + U) ^ C
  have d1 : K₀ * (2 * n : ℕ) * Real.log ((2 * n : ℕ) + U) ^ C ≤ K₀ * (2 * n) * L := by push_cast at a1 ⊢; gcongr
  have d2 : (n : ℝ) ≤ n * L := le_mul_of_one_le_right (by linarith) a2
  have d3 : 0 ≤ K₀ * (n * L) := by positivity
  calc _ ≤ K₀ * (2 * n) * L + n + 2 := by linarith
    _ ≤ (10 * K₀ + 247) * (n * L) := by nlinarith
    _ = _ := by ring

/-- The insertions and deletions among the first `t'` operations. -/
def movesG (F : Fam) (U n : ℕ) (σ0 : GrowSt F) (adv : List ℕ → Edit) (t' : ℕ) : Finset ℕ := (range t').filter fun i => ¬ isSet (ged F U n σ0 adv i)

/-- **A good outcome** in the words of the theorems. -/
theorem good_out {P R FU : ℕ → ℝ} {xs : List (Option ℤ)} {adv : List ℕ → Edit} {t : ℕ} {w : Bits} (h : Good F U n J₁ J₂ P R FU xs adv t w) : let σ0 := (buildS F n w xs).val; let r := (runG F U n σ0 adv t).val.2
    (r.length = t ∧ ∀ i < t, r[i]? = some (lis (vals (freeAt xs adv r (i+1))))) ∧
    (∀ i < t, isSet (ged F U n σ0 adv i) → (gct F U n σ0 adv i : ℝ) ≤ FU (freeAt xs adv r i).length) ∧
    (∀ t' ≤ t, ∑ i ∈ movesG F U n σ0 adv t', (gct F U n σ0 adv i : ℝ) ≤ ∑ i ∈ movesG F U n σ0 adv t', FU (freeAt xs adv r i).length) ∧
    ∀ i ≤ t, gls F U n σ0 xs adv i = freeAt xs adv r i := by
  intro σ0 r
  have ls : ∀ i ≤ t, gls F U n σ0 xs adv i = freeAt xs adv r i := fun i hi => by
    have e := grp_take F U n σ0 adv t hi
    exact freeAt_congr i ((List.take_of_length_le (grp_length F U n σ0 adv i).le).trans e.symm)
  refine ⟨⟨grp_length F U n σ0 adv t, fun i hi => ?_⟩, fun i hi hs => ?_, fun t' ht => ?_, ls⟩
  · have e := grp_take F U n σ0 adv t (Nat.succ_le_of_lt hi)
    have h1 : r[i]? = (grp F U n σ0 adv (i+1))[i]? := by rw [← e, List.getElem?_take_of_lt (Nat.lt_succ_self i)]; rfl
    have h2 := grp_length F U n σ0 adv i
    rw [h1, (run_next F U n σ0 adv i).2, List.getElem?_append_right h2.le, h2, Nat.sub_self, h.run.rep i hi, ls (i+1) hi]; rfl
  · rw [← ls i hi.le]; exact h.run.set i hi hs
  · have h1 := h.run.sum t' ht
    have e : ∀ f : ℕ → ℝ, ∑ i ∈ movesG F U n σ0 adv t', f i = ∑ i ∈ range t', if isSet (ged F U n σ0 adv i) then 0 else f i := fun f => by
      rw [movesG, sum_filter]
      exact sum_congr rfl fun i _ => by split_ifs <;> trivial
    rw [e, e]
    refine h1.trans (le_of_eq (sum_congr rfl fun i hi => ?_))
    rw [ls i ((mem_range.1 hi).le.trans ht)]

end RangeLIS.PaperText.Cube.GrowList
