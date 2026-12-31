import RangeLIS.Short.TheMore

/-!
# Short proof, lists 4: thm:main and cor:third for lists, without the build in the time of the updates

**Paper:** `cor:lists` for Theorem 1.1 of paper 2 and `cor:third`: "The first `t` updates are `Õ(t)` assignments.  They take `Õ(t n^α') = O(t n^α)` time", for every outcome of the random bits and every `t`.

`ListsShort` (ShortLists.lean) has `n^(1+ε) + m n^α` for the first `m` updates.  Here is the same program with `m n^α` (`ListsPrompt`), as `AboveListsShort` has it above one third.

* `cut_prompt`, **`pad_sharp`**: `pad_of` with `Prompt`.  (The numbers `N` of `pad_of` are hidden in its `∃`, so its proof is repeated.)
* `scale_prompt`: from arrays of `2 slotN n` cells to lists of `n` places.
* **`ListsSharp`, `the_lists_sharp`; `ThirdListsSharp`, `the_third_lists_sharp`**.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.PivotAlg (lg)
open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (numBits tapes mem_tapes)
open RangeLIS.PaperText.E (Adversary arr play)
open RangeLIS.PaperText.XGap
open RangeLIS.Gap (slotN)
open RangeLIS.Curve
open RangeLIS.Curve.Top

theorem cut_prompt {S : Service (List Bool)} {D U : ℝ} {k k' n : ℕ} (h : Prompt S D k n U) (hk : k ≤ k') : Prompt (cutS k S) D k' n U := fun A adv valid w hw t m => by
  have hv : w.take k ∈ tapes k := mem_tapes.2 (by rw [List.length_take, mem_tapes.1 hw]; omega)
  have e : ((cutS k S).start w (arr n A)).val = (S.start (w.take k) (arr n A)).val := by
    have e1 : ((cutS k S).start w (arr n A)).val = (S.start (takeT k w).val (arr n A)).val := rfl
    rw [e1, (takeT_spec k w).1]
  have run : play (cutS k S) adv t ((cutS k S).start w (arr n A)).val A [] = play S adv t (S.start (w.take k) (arr n A)).val A [] := by
    rw [e]; exact cut_play k S adv t _ A []
  rw [run]
  exact h A adv valid _ hv t m

/-- `pad_of` with the sharp bound for the assignments. -/
theorem pad_sharp {O : Nums → Outer} (H : CurveShort O) (a ε B : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 < ε) (hB : 1 ≤ B) : ∃ (N : Consts) (D : ℝ), 0 ≤ D ∧ (1 / 2 < a → 1 / 2 ≤ a - N.c) ∧ ∀ n : ℕ, 2 ≤ n →
    (tapeBits (padB N a) n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      SharpBounds (padText O N a n) (PadStores O N a n) B D (tapeBits (padB N a) n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε)) := by
  obtain ⟨N, D, root, h⟩ := H a ε B ha ha' hε hB
  obtain ⟨c, c0, hc⟩ := log_pow_le (k := 6) (by norm_num) one_pos
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 7 * drawC (padB N a) * 3 ^ 6 := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  have a0 := abs_nonneg D
  have dd := le_abs_self D
  have Tc : 0 ≤ T * c := mul_nonneg T0 c0
  refine ⟨N, |D| + T + T * c + 1, by positivity, root, fun n hn => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have t : (tapeBits (padB N a) n : ℝ) ≤ T * Real.logb 2 n ^ 6 := by rw [hT]; exact tape_len hn
  have X1 : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by simpa using Real.rpow_le_rpow_of_exponent_le n1 (by linarith : (1 : ℝ) ≤ 1 + ε)
  have p1 : (0 : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by positivity
  have p2 : (0 : ℝ) ≤ (n : ℝ) ^ a := by positivity
  have p3 : (0 : ℝ) ≤ (n : ℝ) ^ (Rates.curve a + ε) := by positivity
  refine ⟨t.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), ?_⟩
  obtain ⟨-, g⟩ := h n hn
  by_cases c2 : a ≤ 1 / 2
  · have e1 : padText O N a n = shortText O N a n := if_pos c2
    have e2 : PadStores O N a n = ShortStores O N a n := if_pos c2
    have e3 : padB N a = N.b := if_pos c2
    have e4 : shortBits N a n = tapeBits N.b n := if_pos c2
    rw [e1, e2, e3, ← e4]
    exact g.more (by linarith) p1 p2 p3
  · have e1 : padText O N a n = cutS (shortBits N a n) (shortText O N a n) := if_neg c2
    have e2 : PadStores O N a n = cutStores (shortBits N a n) (ShortStores O N a n) := if_neg c2
    have e3 : padB N a = N.q := if_neg c2
    have e4 : shortBits N a n = numBits N.q N.q n := if_neg c2
    have le : shortBits N a n ≤ tapeBits (padB N a) n := by rw [e3, e4]; exact num_le_tape _ _
    rw [e1, e2]
    refine ⟨cut_bounds g.1 le p1 p2 p3 (by linarith) ?_, (cut_prompt g.2 le).more (by linarith) p2⟩
    have b1 : (shortBits N a n : ℝ) ≤ T * c * n := by
      have := hc n n1
      rw [Real.rpow_one] at this
      calc (shortBits N a n : ℝ) ≤ tapeBits (padB N a) n := by exact_mod_cast le
        _ ≤ T * (c * n) := t.trans (mul_le_mul_of_nonneg_left this T0)
        _ = _ := by ring
    have b2 : T * c * n ≤ T * c * (n : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_left X1 Tc
    have b3 : D * (n : ℝ) ^ (1 + ε) ≤ |D| * (n : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_right dd p1
    have b4 := mul_nonneg T0 p1
    have b5 : (|D| + T + T * c + 1) * (n : ℝ) ^ (1 + ε) = |D| * (n : ℝ) ^ (1 + ε) + T * (n : ℝ) ^ (1 + ε) + T * c * (n : ℝ) ^ (1 + ε) + (n : ℝ) ^ (1 + ε) := by ring
    linarith

/-- "The first `t` updates are `Õ(t)` assignments": the logarithms go into `n^η`. -/
theorem scale_prompt {S : ℕ → Service (List Bool)} {nb : ℕ → ℕ} {D a η : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (ha' : a ≤ 2) (hη : 0 < η) (H : ∀ N : ℕ, 2 ≤ N → Prompt (S N) D (nb N) N ((N : ℝ) ^ a)) :
    ∃ D' : ℝ, 0 ≤ D' ∧ ∀ n : ℕ, 2 ≤ n → ∀ z : ℤ, ListsPrompt (listOf S n z) z D' (nb (2 * slotN n)) n ((n : ℝ) ^ (a + η)) := by
  obtain ⟨c, c0, hc⟩ := log_pow_le (k := 2) (by norm_num) hη
  refine ⟨45 * c * (576 * D + 21), by positivity, fun n hn z => ?_⟩
  obtain ⟨N2, -, N24, -⟩ := slots_facts hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have lgs : (lg n : ℝ) ^ 2 ≤ 9 * c * (n : ℝ) ^ η := by
    have h1 : (lg n : ℝ) ≤ 3 * Real.logb 2 n := (PaperText.E.lg_le_log hn).1
    calc _ ≤ (3 * Real.logb 2 (n : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      _ = 9 * Real.logb 2 (n : ℝ) ^ 2 := by ring
      _ ≤ _ := by linarith [hc n n1]
  have h1 := mul_le_mul_of_nonneg_left (pow_scale (s := 24) (by norm_num) ha ha' (Nat.cast_nonneg (α := ℝ) (2 * slotN n)) N24 (by linarith)) hD
  have h2 : 1 ≤ (n : ℝ) ^ a := Real.one_le_rpow n1 ha
  have h3 : D * ((2 * slotN n : ℕ) : ℝ) ^ a + 21 ≤ (576 * D + 21) * (n : ℝ) ^ a := by linarith
  refine lists_prompt z (by omega) (by positivity) (H _ N2) ?_
  calc 5 * (lg n : ℝ) ^ 2 * (D * ((2 * slotN n : ℕ) : ℝ) ^ a + 21) ≤ 5 * (9 * c * (n : ℝ) ^ η) * ((576 * D + 21) * (n : ℝ) ^ a) := mul_le_mul (by linarith) h3 (by positivity) (by positivity)
    _ = 45 * c * (576 * D + 21) * (n : ℝ) ^ (a + η) := by rw [Real.rpow_add (by linarith)]; ring

/-- **cor:lists for thm:main**, as in the text: `ListsShort`, and the first `m` updates take `D m n^a` steps together. -/
def ListsSharp (O : Nums → Outer) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (N : Consts) (D : ℝ), let a' := lessA a ε; let bits := fun n => tapeBits (padB N a') (2 * slotN n)
  (1 / 2 < a' → 1 / 2 ≤ a' - N.c) ∧ ∀ n : ℕ, 2 ≤ n → (bits n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
    ListsBounds (listOf (padText O N a') n z) (listMem (PadStores O N a') n z) z B D (bits n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε)) ∧
    ListsPrompt (listOf (padText O N a') n z) z D (bits n) n ((n : ℝ) ^ a)

/-- **cor:lists for cor:third**, as in the text. -/
def ThirdListsSharp (O : Nums → Outer) : Prop := ∀ ε B : ℝ, 0 < ε → 1 ≤ B → ∃ (N : Consts) (D : ℝ), let a' := lessA (1 / 3) ε; let bits := fun n => tapeBits (padB N a') (2 * slotN n)
  ∀ n : ℕ, 2 ≤ n → (bits n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
    ListsBounds (listOf (padText O N a') n z) (listMem (PadStores O N a') n z) z B D (bits n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ (1 / 3 : ℝ)) ((n : ℝ) ^ (1 / 3 + ε : ℝ)) ∧
    ListsPrompt (listOf (padText O N a') n z) z D (bits n) n ((n : ℝ) ^ (1 / 3 : ℝ))

theorem lists_sharp_of {O : Nums → Outer} (h : CurveShort O) : ListsSharp O := by
  intro a ε B ha ha' hε hB
  obtain ⟨x1, x2, x3, -, -, -, x7, -⟩ := exps ha ha' hε
  obtain ⟨N, D, d0, root, H⟩ := pad_sharp h (lessA a ε) (halfE a ε) (B + 3) x1 x2 x3 (by linarith)
  obtain ⟨D₁, F⟩ := lists_from ha ha' hε hB d0 fun n hn => ⟨(H n hn).1, (H n hn).2.1⟩
  obtain ⟨D₂, d2, G⟩ := scale_prompt (nb := tapeBits (padB N (lessA a ε))) d0 x1.le (by linarith) (by have := lt_min hε ha; linarith : 0 < min ε a / 4) fun n hn => (H n hn).2.2
  rw [x7] at G
  have le : D₁ ≤ |D₁| + D₂ := by linarith [le_abs_self D₁]
  have up : ∀ {y : ℝ}, 0 ≤ y → D₁ * y ≤ (|D₁| + D₂) * y := fun hy => mul_le_mul_of_nonneg_right le hy
  refine ⟨N, |D₁| + D₂, root, fun n hn => ⟨(F n hn).1.trans (up (by positivity)), fun z => ⟨fun xs hx hv adv hadv => ?_, fun xs hx hv adv hadv w hw t m => ?_⟩⟩⟩
  · obtain ⟨b1, b2⟩ := (F n hn).2 z xs hx hv adv hadv
    refine ⟨b1, fun w hw => ⟨(b2 w hw).1.trans (up (by positivity)), fun t => ?_⟩⟩
    obtain ⟨⟨M, m1, m2⟩, q, u⟩ := (b2 w hw).2 t
    exact ⟨⟨M, m1.trans (up (by positivity)), m2⟩, fun x hx l r e => (q x hx l r e).trans (up (by positivity)), fun m => (u m).trans (up (by positivity))⟩
  · exact (G n hn z xs hx hv adv hadv w hw t m).trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg D₁]) (by positivity))

theorem third_lists_sharp_of {O : Nums → Outer} (h : CurveShort O) : ThirdListsSharp O := by
  intro ε B hε hB
  have e : Rates.curve (1 / 3) = 1 / 3 := by unfold Rates.curve; norm_num
  obtain ⟨N, D, -, F⟩ := lists_sharp_of h (1 / 3) ε B (by norm_num) (by norm_num) hε hB
  rw [e] at F
  exact ⟨N, D, F⟩

/-- **cor:lists** for thm:main. -/
theorem the_lists_sharp : ListsSharp theOuter := lists_sharp_of the_curve
/-- **cor:lists** for cor:third. -/
theorem the_third_lists_sharp : ThirdListsSharp theOuter := third_lists_sharp_of the_curve

end RangeLIS.Short
