import RangeLIS.Machine.BlocksSafeK6b

/-!
# The numbers of an operation fit: the kernels of a strip, the steps of a table

For any two tables `C`, `U` that are safe and bounded (`Reads`): the rows where a function steps up (`climb6_safe`, `climb6_near`), the first row that has a step (`firstRow_safe`), and the columns where a step beats the
earlier ones (`beat_safe`, `beat_near`). A list of steps can be as long as the values in the tables, not only as the grid: nothing is known here about the tables but their bound.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS RangeLIS.Steps
open C.DynLIS.CubeBlock

variable {σ : Setting} {A B E N V W : ℤ}

/-! ### The places where a function steps up -/

theorem climb6_safe {f : ℤ → Run ℤ} {D : ℤ → Prop} (hD : ∀ x, |x| ≤ N → D x) (hN : 2 * N + 1 ≤ Top σ) (hW : W ≤ Top σ) {top lo x : ℤ} {m : ℕ} (ht : |top| + 2 ≤ N) (hl : |lo| ≤ N) (h1 : -W ≤ x) (h2 : x + m ≤ W) :
    K6.climb.Safe σ f top m x lo D := by
  have t' := abs_le.1 (show |top| ≤ N - 2 by omega)
  refine ⟨fun top' m x lo => top' = top ∧ |lo| ≤ N ∧ -W ≤ x ∧ x + m ≤ W, ⟨rfl, hl, h1, h2⟩, ?_⟩
  rintro top m x lo ⟨rfl, hl, h1, h2⟩
  have l' := abs_le.1 hl
  have near := DynLIS.CubeBlock.K3.first_near (fun k => do let y ← f k; pure (decide (x < y))) lo top
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro m rfl; exact first_safe (σ := σ) (B := N) hN hl (by omega) fun k a b => hD k (abs_le.2 (by omega))
  · rintro m rfl _ rfl; push_cast at h2; exact ⟨rfl, abs_le.2 (by omega), by omega, by omega⟩
  · rintro m rfl; push_cast at h2; fits
  · rintro m rfl _ rfl; fits

theorem climb6_near (f : ℤ → Run ℤ) (top L : ℤ) (hL : L ≤ top + 1) : ∀ (m : ℕ) (x lo : ℤ), L ≤ lo → (∀ r ∈ (DynLIS.CubeBlock.K6.climb f top m x lo).val, L ≤ r ∧ r ≤ top + 1) ∧ (DynLIS.CubeBlock.K6.climb f top m x lo).val.length = m
  | 0, x, lo, h => by simp [DynLIS.CubeBlock.K6.climb]
  | m + 1, x, lo, h => by
    have near := DynLIS.CubeBlock.K3.first_near (fun k => do let y ← f k; return decide (x < y)) lo top
    simp only [DynLIS.CubeBlock.K6.climb, val_bind, val_pure, List.mem_cons, List.length_cons]
    obtain ⟨a, b⟩ := climb6_near f top L hL m (x + 1) ((DynLIS.CubeBlock.K3.first lo top fun k => do let y ← f k; return decide (x < y)).val + 1) (by omega)
    refine ⟨?_, by rw [b]⟩
    rintro r (rfl | hr)
    · omega
    · exact a r hr

variable {C U : ℤ → ℤ → Run ℤ} {ok : ℤ → ℤ → Run Bool} {DC DU DK : ℤ → ℤ → Prop}

theorem firstRow_safe (hC : Reads N V C DC) (hN : 2 * N + 1 ≤ Top σ) {a b r : ℤ} (ha : |a| ≤ N) (hb : |b| + 1 ≤ N) (hr : |r| + 1 ≤ N) : K6.firstRow.Safe σ C a b r DC := by
  have a' := abs_le.1 ha
  have b' := abs_le.1 (show |b| ≤ N - 1 by omega)
  have r' := abs_le.1 (show |r| ≤ N - 1 by omega)
  refine ⟨by fits, first_safe (σ := σ) (B := N) hN ha (abs_le.2 (by omega)) fun s h1 h2 => ?_⟩
  have hs : |s| ≤ N := abs_le.2 (by omega)
  exact ⟨by fits, hC.ok _ _ hs (abs_le.2 (by omega)), hC.ok _ _ hs (by omega)⟩

theorem firstRow_near (C : ℤ → ℤ → Run ℤ) {a b : ℤ} (ha : |a| ≤ N) (hb : |b| ≤ N) (r : ℤ) : |(DynLIS.CubeBlock.K6.firstRow C a b r).val| ≤ N := by
  have := DynLIS.CubeBlock.K3.first_near (fun s => do let x ← C s (r - 1); let y ← C s r; return decide (x < y)) a (b - 1)
  rw [abs_le] at *
  unfold DynLIS.CubeBlock.K6.firstRow; omega

/-! ### The columns where a step beats the earlier ones -/

theorem beat_safe (hU : Reads N V U DU) (hK : ∀ k t, |k| ≤ N → |t| ≤ N → DK k t) (hN : 2 * N + 1 ≤ Top σ) (hB : 2 * B + 1 ≤ Top σ) (b0 : 0 ≤ B) (hW : (B + 1) ^ 2 * W + V ≤ Top σ) (hW' : W + 1 + V ≤ Top σ) {K c d : ℤ}
    (k1 : |K| ≤ N) (hc : |c| ≤ N) (hd : |d| ≤ N) {rs : List ℤ} (hr : ∀ r ∈ rs, |r| ≤ N) {i : ℤ} (h1 : 0 ≤ i) (h2 : i + rs.length ≤ W) {w : CellSum} (hw : Nums.cellSum B i w) :
    Own.K6.beatCols σ U ok K c d rs i w DU DK := by
  refine ⟨fun K' c' d' rs i w => K' = K ∧ c' = c ∧ d' = d ∧ (∀ r ∈ rs, |r| ≤ N) ∧ 0 ≤ i ∧ i + rs.length ≤ W ∧ Nums.cellSum B i w, ⟨rfl, rfl, rfl, hr, h1, h2, hw⟩, ?_⟩
  rintro K c d rs i w ⟨rfl, rfl, rfl, hr, h1, h2, hw⟩
  have c' := abs_le.1 hc
  have d' := abs_le.1 hd
  have big := top_big σ
  have mul : (B + 1) ^ 2 * i ≤ (B + 1) ^ 2 * W := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have pos : 0 ≤ (B + 1) ^ 2 * i := by positivity
  have V0 : 0 ≤ V := (abs_nonneg _).trans (hU.near K c k1 hc)
  have len : ∀ {r rs'}, rs = r :: rs' → i + rs'.length + 1 ≤ W := by rintro r rs' rfl; rw [List.length_cons] at h2; push_cast at h2; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro r rs' e
    have l := len e
    have r1 : |r| ≤ N := hr r (e ▸ List.mem_cons_self)
    refine first_safe (σ := σ) (B := N) hN hc hd fun t a b => ?_
    have t1 : |t| ≤ N := abs_le.2 (by omega)
    refine ⟨hK _ _ r1 t1, hU.ok _ _ k1 t1, by fits, fun _ _ => sum_safe h1 hB (by omega) hw _ _, hU.ok _ _ r1 t1, ?_, by fits, ?_⟩
    · rintro _ rfl _ rfl
      exact fit_abs ((abs_add_le _ _).trans (by have := hU.near K t k1 t1; have := sum_near h1 hw (t + 1) 1; change _ + |(w.sum (t + 1) 1).val| ≤ _; omega))
    · rintro _ rfl
      have := abs_le.1 (hU.near r t r1 t1)
      fits
  · rintro r rs' e _ rfl _ _ _
    have l := len e
    exact add_safe h1 hB hw _ _ (by rw [abs_one]; omega)
  · rintro r rs' e _ rfl _ rfl
    have l := len e
    have a := Nums.add_cells h1 hw ((DynLIS.CubeBlock.K3.first c d fun t => do
      let g ← ok r t
      let x ← U K t
      let m ← domOps.sum w (t + 1) 1
      let y ← U r t
      return g && decide (x + m < i + 1 + y)).val) 0 1
    rw [abs_one] at a
    exact ⟨rfl, rfl, rfl, fun x hx => hr x (e ▸ List.mem_cons_of_mem _ hx), by omega, by omega, a⟩
  · rintro r rs' e
    have l := len e
    fits

theorem beat_near (U : ℤ → ℤ → Run ℤ) (ok : ℤ → ℤ → Run Bool) (K : ℤ) {c d : ℤ} (hc : |c| ≤ N) (hd : |d| + 1 ≤ N) : ∀ (rs : List ℤ) (i : ℤ) (w : CellSum),
    (∀ x ∈ (DynLIS.CubeBlock.K6.beatCols domOps U ok K c d rs i w).val, |x| ≤ N) ∧ (DynLIS.CubeBlock.K6.beatCols domOps U ok K c d rs i w).val.length = rs.length
  | [], i, w => by simp [DynLIS.CubeBlock.K6.beatCols]
  | r :: rs, i, w => by
    simp only [DynLIS.CubeBlock.K6.beatCols, val_bind, val_pure, List.mem_cons, List.length_cons]
    obtain ⟨a, b⟩ := beat_near U ok K hc hd rs (i + 1) (domOps.add w (DynLIS.CubeBlock.K3.first c d fun t => do
      let g ← ok r t
      let x ← U K t
      let m ← domOps.sum w (t + 1) 1
      let y ← U r t
      return g && decide (x + m < i + 1 + y)).val 0 1).val
    refine ⟨?_, by rw [b]⟩
    rintro x (rfl | hx)
    · have near := fun p => DynLIS.CubeBlock.K3.first_near p c d
      have c' := abs_le.1 hc
      have d' := abs_le.1 (show |d| ≤ N - 1 by omega)
      rw [abs_le]
      exact ⟨le_trans (by omega) (near _).1, (near _).2.trans (by omega)⟩
    · exact a x hx

end RangeLIS.Machine.BlocksSafe
