import RangeLIS.Short.ShortListsPad

/-!
# Short proof, lists 2: insertions and deletions

**Paper:** `cor:lists`, `cor:growth`.

The counterparts of `curve_lists`, `third_lists`, `curve_grow` of the finished proof (`Curve/AGrowMain.lean`), from `P.Ok`.  Programs, bounds (`ListsBounds`, `GrowBounds`) and lemmas are those of `Curve/AGrow*.lean`; only the structure for arrays is another.

| text | here |
|---|---|
| cor:lists for thm:main: "lists that never have more than `n` places, with the updates assign, empty, insert, delete" | `ListsShort`, **`short_lists`** |
| cor:lists for cor:third: "is the case `α = 1/3`" | `ThirdListsShort`, **`short_third_lists`** |
| cor:lists for thm:one-level | `PaperText.XGap.list_trade`, a theorem of paper 2 without a hypothesis |
| cor:lists for thm:above-third | `ShortListsAbove.lean` |
| cor:growth | `GrowShort`, **`short_grow`** |
| "`α' = α - min(α/2, ε/4)`", "`ε/2`", "we may assume `ε ≤ α`" | `lessA`, `halfE`, with `min ε a` for `ε` |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.PaperText.XGap
open RangeLIS.Gap (slotN)
open RangeLIS.Curve
open RangeLIS.Curve.Top

/-- **cor:lists for thm:main.** -/
def ListsShort (O : Nums → Outer) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (N : Consts) (D : ℝ), let a' := lessA a ε; let bits := fun n => tapeBits (padB N a') (2 * slotN n)
  (1 / 2 < a' → 1 / 2 ≤ a' - N.c) ∧ ∀ n : ℕ, 2 ≤ n → (bits n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
    ListsBounds (listOf (padText O N a') n z) (listMem (PadStores O N a') n z) z B D (bits n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε))

/-- **cor:lists for cor:third**: each query in `n^(1/3+ε)`, the first `m` updates in `n^(1+ε) + m n^(1/3)` together. -/
def ThirdListsShort (O : Nums → Outer) : Prop := ∀ ε B : ℝ, 0 < ε → 1 ≤ B → ∃ (N : Consts) (D : ℝ), let a' := lessA (1 / 3) ε; let bits := fun n => tapeBits (padB N a') (2 * slotN n)
  ∀ n : ℕ, 2 ≤ n → (bits n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
    ListsBounds (listOf (padText O N a') n z) (listMem (PadStores O N a') n z) z B D (bits n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ (1 / 3 : ℝ)) ((n : ℝ) ^ (1 / 3 + ε : ℝ))

/-- **cor:growth.** -/
def GrowShort (O : Nums → Outer) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (N : Consts) (D : ℝ), let a' := lessA a ε
  (1 / 2 < a' → 1 / 2 ≤ a' - N.c) ∧ ∀ n : ℕ, 2 ≤ n → ∀ z : ℤ, GrowBounds (growOf (padText O N a') (padB N a') n z) (growMem (padText O N a') (PadStores O N a') (padB N a') n z) z B D n (1 + ε) a (Rates.curve a + ε)

/-- The exponents of the text and the number `B + 3`: what the lists do on fixed requests, for any programs `S n` for arrays. -/
theorem facts_from {S : ℕ → BelowHalf.Service (List Bool)} {St : ℕ → PaperText.Below.Trade.Stored} {b : ℕ} {a ε B D : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 < ε) (hB : 1 ≤ B) (d0 : 0 ≤ D)
    (H : ∀ n : ℕ, 2 ≤ n → (tapeBits b n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      CurveBounds (S n) (St n) (B + 3) D (tapeBits b n) n ((n : ℝ) ^ (1 + halfE a ε)) ((n : ℝ) ^ lessA a ε) ((n : ℝ) ^ (Rates.curve (lessA a ε) + halfE a ε))) :
    ∃ D' : ℝ, 0 ≤ D' ∧ ∀ n : ℕ, 2 ≤ n → (tapeBits b (2 * slotN n) : ℝ) ≤ D' * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
      Facts (listOf S n z) (listMem St n z) z (tapeBits b (2 * slotN n)) ⌊(n : ℝ) ^ B⌋₊ n ((n : ℝ) ^ (-B)) (D' * (n : ℝ) ^ (1 + halfE a ε)) (D' * (n : ℝ) ^ a) (D' * (n : ℝ) ^ (Rates.curve (lessA a ε) + halfE a ε)) := by
  obtain ⟨x1, x2, x3, x4, -, -, x7, x8, x9, -⟩ := exps ha ha' hε
  obtain ⟨D', d1, F⟩ := lists_facts (S := S) (St := St) (b := b) hB d0 x1.le (by linarith) x3.le x4 (η := min ε a / 4) (by have := lt_min hε ha; linarith) x8 x9 H
  rw [x7] at F
  exact ⟨D', d1, F⟩

/-- **cor:lists** from the bounds for arrays. -/
theorem lists_from {S : ℕ → BelowHalf.Service (List Bool)} {St : ℕ → PaperText.Below.Trade.Stored} {b : ℕ} {a ε B D : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 < ε) (hB : 1 ≤ B) (d0 : 0 ≤ D)
    (H : ∀ n : ℕ, 2 ≤ n → (tapeBits b n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      CurveBounds (S n) (St n) (B + 3) D (tapeBits b n) n ((n : ℝ) ^ (1 + halfE a ε)) ((n : ℝ) ^ lessA a ε) ((n : ℝ) ^ (Rates.curve (lessA a ε) + halfE a ε))) :
    ∃ D' : ℝ, ∀ n : ℕ, 2 ≤ n → (tapeBits b (2 * slotN n) : ℝ) ≤ D' * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
      ListsBounds (listOf S n z) (listMem St n z) z B D' (tapeBits b (2 * slotN n)) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε)) := by
  obtain ⟨D', d1, F⟩ := facts_from ha ha' hε hB d0 H
  obtain ⟨-, -, -, -, -, x6, -, -, -, x10⟩ := exps ha ha' hε
  refine ⟨D', fun n hn => ⟨(F n hn).1, fun z => ?_⟩⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  exact ListsBounds.mono d1 (((F n hn).2 z).lists (by positivity)) (Real.rpow_le_rpow_of_exponent_le n1 (by linarith)) (Real.rpow_le_rpow_of_exponent_le n1 x10)

/-- **cor:growth** from the bounds for arrays with the number `2 B`. -/
theorem grow_from {S : ℕ → BelowHalf.Service (List Bool)} {St : ℕ → PaperText.Below.Trade.Stored} {b : ℕ} {a ε B D : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 < ε) (hB : 1 ≤ B) (d0 : 0 ≤ D)
    (H : ∀ n : ℕ, 2 ≤ n → (tapeBits b n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      CurveBounds (S n) (St n) (2 * B + 3) D (tapeBits b n) n ((n : ℝ) ^ (1 + halfE a ε)) ((n : ℝ) ^ lessA a ε) ((n : ℝ) ^ (Rates.curve (lessA a ε) + halfE a ε))) :
    ∃ D' : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ z : ℤ, GrowBounds (growOf S b n z) (growMem S St b n z) z B D' n (1 + ε) a (Rates.curve a + ε) := by
  obtain ⟨D', d1, F⟩ := facts_from ha ha' hε (B := 2 * B) (by linarith) d0 H
  obtain ⟨-, -, x3, x4, x5, x6, -, x8, x9, x10⟩ := exps ha ha' hε
  obtain ⟨c₆, c0, log6⟩ := log_pow_le (k := 6) (by norm_num) one_pos
  have pc := payC_nonneg d1 c0 x3.le x4
  refine ⟨growC D' c₆, fun n hn z => ?_⟩
  exact GrowBounds.mono (by unfold growC; linarith) (by omega) (grow_facts hB d1 c0 log6 x3.le x4 x5 ha' (le_trans (by have := lt_min hε ha; linarith) x8) x9 hn z fun m hm => ⟨(F m hm).1, (F m hm).2 z⟩) (by linarith) x10

theorem lists_of {O : Nums → Outer} (h : CurveShort O) : ListsShort O := by
  intro a ε B ha ha' hε hB
  obtain ⟨x1, x2, x3, -⟩ := exps ha ha' hε
  obtain ⟨N, D, d0, root, H⟩ := pad_of h (lessA a ε) (halfE a ε) (B + 3) x1 x2 x3 (by linarith)
  obtain ⟨D', F⟩ := lists_from ha ha' hε hB d0 H
  exact ⟨N, D', root, F⟩

theorem third_lists_of {O : Nums → Outer} (h : CurveShort O) : ThirdListsShort O := by
  intro ε B hε hB
  have e : Rates.curve (1 / 3) = 1 / 3 := by unfold Rates.curve; norm_num
  obtain ⟨N, D, -, F⟩ := lists_of h (1 / 3) ε B (by norm_num) (by norm_num) hε hB
  rw [e] at F
  exact ⟨N, D, F⟩

theorem grow_of {O : Nums → Outer} (h : CurveShort O) : GrowShort O := by
  intro a ε B ha ha' hε hB
  obtain ⟨x1, x2, x3, -⟩ := exps ha ha' hε
  obtain ⟨N, D, d0, root, H⟩ := pad_of h (lessA a ε) (halfE a ε) (2 * B + 3) x1 x2 x3 (by linarith)
  obtain ⟨D', F⟩ := grow_from ha ha' hε hB d0 H
  exact ⟨N, D', root, F⟩

variable {P : Pieces}

/-- **cor:lists for thm:main.** -/
theorem short_lists (h : P.Ok) : ListsShort P.all.outer := lists_of (short_curve h)
/-- **cor:lists for cor:third.** -/
theorem short_third_lists (h : P.Ok) : ThirdListsShort P.all.outer := third_lists_of (short_curve h)
/-- **cor:growth.** -/
theorem short_grow (h : P.Ok) : GrowShort P.all.outer := grow_of (short_curve h)

end RangeLIS.Short
