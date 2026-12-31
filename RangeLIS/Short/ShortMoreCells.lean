import RangeLIS.Short.ShortMore

/-!
# Short proof: the curve for arrays with empty cells, and in elementary words

**Paper:** `lem:two-cells`, `cor:lists` (the updates "assign to a place" and "empty a place"), Theorem 1.1 of paper 2.

* `CellsShort`, **`short_cells`**: the counterpart of `curve_cells`.
* **`short_plain`**: the counterpart of `curve_plain`: only `lisT`, `Op`, `play`, `Adversary`, `Service` and the program.

**Difference to `CurveCells`.**  There "at most `M` words" is said of the state.  For `a > 1/2` the program is that of paper 2, whose memory is described by the tape and the run (`TradeStores`).  So `CellMemory` speaks of the run of the structure for `2n` integers against the translated adversary (`downAdv`).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (tapes)
open RangeLIS.PaperText.Below.Trade (Stored)
open RangeLIS.PaperText.E (Adversary arr play lisT)
open RangeLIS.PaperText.XGap (Arr Adv botV ofService Vals)
open RangeLIS.Curve
open RangeLIS.Curve.Top

/-- At every date at most `D X` words are stored, on every tape. -/
def CellMemory (St : Stored) (z : ℤ) (D : ℝ) (nbits n : ℕ) (X : ℝ) : Prop :=
  ∀ xs : Arr, xs.length = n → Vals (z < ·) xs → ∀ adv : Adv (ℕ × Option ℤ), (∀ seen, PaperText.XGap.CellsOk (z < ·) n (adv seen)) → ∀ w ∈ tapes nbits, ∀ t : ℕ,
    ∃ M : ℕ, (M : ℝ) ≤ D * X ∧ St w (arr (2 * n) (Curve.Top.flat z xs)) (PaperText.E.policy (downAdv z adv)) t M

/-- **The same with empty cells**, from the structure for `2n` integers, with a given number `z` below all values: one update is one assignment. -/
def CellsShort (O : Nums → Outer) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (N : Consts) (D : ℝ), (1 / 2 < a → 1 / 2 ≤ a - N.c) ∧ ∀ n : ℕ, 2 ≤ n →
  (shortBits N a (2 * n) : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
    CellBounds (botV (ofService (shortText O N a (2 * n))) z) (fun _ _ => True) z B D (shortBits N a (2 * n)) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε)) ∧
    CellMemory (ShortStores O N a (2 * n)) z D (shortBits N a (2 * n)) n ((n : ℝ) ^ (1 + ε))

/-- For any programs `S n` for arrays with `n` places. -/
theorem cells_from {S : ℕ → Service (List Bool)} {St : ℕ → Stored} {nb : ℕ → ℕ} {a ε B D : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 < ε) (hB : 1 ≤ B)
    (h : ∀ n : ℕ, 2 ≤ n → (nb n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ SharpBounds (S n) (St n) B D (nb n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε))) :
    ∃ D' : ℝ, ∀ n : ℕ, 2 ≤ n → (nb (2 * n) : ℝ) ≤ D' * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
      CellBounds (botV (ofService (S (2 * n))) z) (fun _ _ => True) z B D' (nb (2 * n)) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε)) ∧
      CellMemory (St (2 * n)) z D' (nb (2 * n)) n ((n : ℝ) ^ (1 + ε)) := by
  have D0 : 0 ≤ max D 0 := le_max_right _ _
  have c0 := curve_nonneg ha'
  have c1 : Rates.curve a ≤ 1 := max_le (by linarith) (by linarith)
  have p0 : 0 ≤ max D 0 * 2 ^ (1 + ε) := by positivity
  refine ⟨max D 0 * 2 ^ (1 + ε) + 3 + 64 * max D 0, fun n hn => ?_⟩
  obtain ⟨t, H⟩ := h (2 * n) (by omega)
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have l1 : 1 ≤ Real.logb 2 n := by rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact n2
  have l2 : Real.logb 2 ((2 * n : ℕ) : ℝ) = 1 + Real.logb 2 n := by push_cast; rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
  have H' := H.1.more (le_max_left D 0) (by positivity) (by positivity) (by positivity)
  refine ⟨?_, fun z => ⟨?_, fun xs hl hv adv hA w hw t => ?_⟩⟩
  · calc (nb (2 * n) : ℝ) ≤ D * Real.logb 2 ((2 * n : ℕ) : ℝ) ^ 6 := t
      _ ≤ max D 0 * (2 * Real.logb 2 n) ^ 6 := by
        rw [l2]
        exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by linarith) (by linarith) 6) (by positivity) D0
      _ = 64 * max D 0 * Real.logb 2 n ^ 6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine cells_of (Z := ⟨S (2 * n), fun _ _ => True⟩) (by omega) (by linarith) D0 ha.le (by linarith) hε.le (by linarith) (by linarith) z (fun A adv valid => ?_) (by linarith)
    obtain ⟨h1, h2⟩ := H' A adv valid
    exact ⟨h1, fun w hw => ⟨(h2 w hw).1, fun t => ⟨let ⟨M, m1, _⟩ := ((h2 w hw).2 t).1; ⟨M, m1, trivial⟩, ((h2 w hw).2 t).2⟩⟩⟩
  · obtain ⟨M, m1, m2⟩ := (((H' (Curve.Top.flat z xs) (downAdv z adv) (down_in hA)).2 w hw).2 t).1
    refine ⟨M, m1.trans ?_, m2⟩
    have two : (((2 * n : ℕ) : ℝ)) ^ (1 + ε) = 2 ^ (1 + ε) * (n : ℝ) ^ (1 + ε) := by push_cast; exact Real.mul_rpow (by norm_num) (by linarith)
    rw [two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem cells_short_of {O : Nums → Outer} (h : CurveShort O) : CellsShort O := by
  intro a ε B ha ha' hε hB
  obtain ⟨N, D, root, h⟩ := h a ε B ha ha' hε hB
  obtain ⟨D', F⟩ := cells_from (S := shortText O N a) (St := ShortStores O N a) (nb := shortBits N a) ha ha' hε hB h
  exact ⟨N, D', root, F⟩

variable {P : Pieces}

/-- **The curve for arrays with empty cells.** -/
theorem short_cells (h : P.Ok) : CellsShort P.all.outer := cells_short_of (short_curve h)

open Classical in
/-- `bounds_plain` with `Prompt`. -/
theorem sharp_plain {S : Service (List Bool)} {St : Stored} {a ε B D : ℝ} {k n : ℕ} (h : SharpBounds S St B D k n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε))) :
    ∀ (A : ℕ → ℤ) (adversary : Adversary), (∀ seen, match adversary seen with | .assign h _ => 1 ≤ h ∧ h ≤ n | .report l r => 1 ≤ l ∧ l ≤ r ∧ r ≤ n) → ∀ t : ℕ,
      let start := fun w : Fin k → Bool => S.start (List.ofFn w) ((List.range n).map fun i => A (i + 1))
      let run := fun w => play S adversary t (start w).val A []
      ((t : ℝ) ≤ (n : ℝ) ^ B → (1 - (n : ℝ) ^ (-B)) * 2 ^ k ≤ (Finset.univ.filter fun w => ∀ e ∈ run w, ∀ l r, e.op = .report l r → e.ans = some (lisT e.arr l r)).card) ∧
      ∀ w, ((start w).cost : ℝ) ≤ D * (n : ℝ) ^ (1 + ε) ∧
        (∀ e ∈ run w, ∀ l r, e.op = .report l r → (e.steps : ℝ) ≤ D * (n : ℝ) ^ (max (1 - 2 * a) ((1 - a) / 2) + ε)) ∧
        ∀ m : ℕ, (((((run w).filter fun e => e.op.isAssign).map fun e => e.steps).take m).sum : ℕ) ≤ (D : ℝ) * (m * (n : ℝ) ^ a) := by
  intro A adversary valid t
  obtain ⟨h1, h2⟩ := bounds_plain h.1 A adversary valid t
  refine ⟨h1, fun w => ⟨(h2 w).1, (h2 w).2.1, fun m => ?_⟩⟩
  exact h.2 A adversary (fun seen => by have := valid seen; revert this; cases adversary seen <;> exact id) (List.ofFn w) (BelowHalf.Odds.mem_tapes.2 (List.length_ofFn ..)) t m

open Classical in
/-- **thm:main, written out.**  For all real numbers `0 < a ≤ 1`, `ε > 0`, `B ≥ 1` there are a program for each `n`, a number `R n ≤ D (log₂ n)^6` of fair bits and a constant `D`, so that for every `n ≥ 2`, every array `A[1..n]` of integers, every adversary that chooses each operation from the answers so far, and every number `t` of operations:
* if `t ≤ n^B`: for at least the part `1 - n^(-B)` of all `2^(R n)` bit strings all answers are right;
* for **every** bit string: preprocessing takes at most `D n^(1+ε)` steps, each query at most `D n^(max(1-2a, (1-a)/2) + ε)`, and the first `m` assignments together at most `D m n^a`, for every `m`. -/
theorem short_plain (h : P.Ok) (a ε B : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 < ε) (hB : 1 ≤ B) :
    ∃ (program : ℕ → Service (List Bool)) (R : ℕ → ℕ) (D : ℝ),
      (∃ N : Consts, (1 / 2 < a → 1 / 2 ≤ a - N.c) ∧ ∀ n, program n = shortText P.all.outer N a n ∧ R n = shortBits N a n) ∧
      ∀ n : ℕ, 2 ≤ n → (R n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
        ∀ (A : ℕ → ℤ) (adversary : Adversary), (∀ seen, match adversary seen with | .assign h _ => 1 ≤ h ∧ h ≤ n | .report l r => 1 ≤ l ∧ l ≤ r ∧ r ≤ n) → ∀ t : ℕ,
          let start := fun w : Fin (R n) → Bool => (program n).start (List.ofFn w) ((List.range n).map fun i => A (i + 1))
          let run := fun w => play (program n) adversary t (start w).val A []
          ((t : ℝ) ≤ (n : ℝ) ^ B → (1 - (n : ℝ) ^ (-B)) * 2 ^ (R n) ≤ (Finset.univ.filter fun w => ∀ e ∈ run w, ∀ l r, e.op = .report l r → e.ans = some (lisT e.arr l r)).card) ∧
          ∀ w, ((start w).cost : ℝ) ≤ D * (n : ℝ) ^ (1 + ε) ∧
            (∀ e ∈ run w, ∀ l r, e.op = .report l r → (e.steps : ℝ) ≤ D * (n : ℝ) ^ (max (1 - 2 * a) ((1 - a) / 2) + ε)) ∧
            ∀ m : ℕ, (((((run w).filter fun e => e.op.isAssign).map fun e => e.steps).take m).sum : ℕ) ≤ (D : ℝ) * (m * (n : ℝ) ^ a) := by
  obtain ⟨N, D, root, h⟩ := short_curve h a ε B ha ha' hε hB
  exact ⟨shortText P.all.outer N a, shortBits N a, D, ⟨N, root, fun n => ⟨rfl, rfl⟩⟩, fun n hn => ⟨(h n hn).1, sharp_plain (h n hn).2⟩⟩

end RangeLIS.Short
