module

public import RangeLIS.BelowHalf.FilePhases
public import RangeLIS.BelowHalf.OddsTest

/-!
# Range LIS with both operations below `√n`: all tests of a fixed list of phases

The slots `f` and the phases `zs` are fixed. A *date* `s ≤ |zs|` is the state after the first `s` phases. `gridAt n f zs o s` are its points, for `o = true`
after half a turn.

* **`Good`**: no test that counts fails, for both orientations, all pairs of dates, all rectangles, all pairs of heights.
* **`few_bad`**: if `|zs| ≤ 4 n ^ (a + 1)` and `(2 a + c + 11) b ≤ 3 m`, then `8 m` words are not `Good` with probability at most `n ^ (-c)`.
  At most `2 N ^ (2 a + 10)` tests are counted. `few_bad_draws`: with the number of draws of the proof on paper.

What `Good` gives for the terms of a partition: `OddsCert.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Odds

open Steps WaveLIS

/-! ### Dates -/

/-- The points at the date `s`, as they are (`o = false`) or after half a turn. -/
def gridAt (n : ℕ) (f : Slots) (zs : List Phase) (o : Bool) (s : ℕ) : List Point :=
  if o then turn (wide f) (2 * n) (gridOf (after f (zs.take s))) else gridOf (after f (zs.take s))

/-- The point of a phase, in the same orientation. -/
def headAt (n : ℕ) (f : Slots) (o : Bool) (z : Phase) : Point := if o then turnP (wide f) (2 * n) z.head else z.head

/-- `x` is a coordinate that is counted. -/
def InGrid (n : ℕ) (x : ℤ) : Prop := 0 ≤ x ∧ x < gridN n

/-- **The good event.** -/
def Good (B n : ℕ) (f : Slots) (zs : List Phase) (ws : List ℕ) : Prop :=
  ∀ (o : Bool) (s t : ℕ), s ≤ zs.length → t ≤ zs.length → ∀ x₀ x₁ l w i j : ℤ, InGrid n x₀ → InGrid n x₁ → InGrid n l → InGrid n w → InGrid n i → InGrid n j →
    Fit B (gridAt n f zs o s) (gridAt n f zs o t) x₀ x₁ l w i j → ¬ Fails B (gridAt n f zs o s) (gridAt n f zs o t) x₀ x₁ l w i j ws

theorem sorted_gridAt (n : ℕ) (f : Slots) (zs : List Phase) (o : Bool) (s : ℕ) : Sorted (gridAt n f zs o s) := by
  unfold gridAt
  split_ifs
  · exact sorted_turn _ _ (gridOf_sorted _)
  · exact gridOf_sorted _

theorem length_gridAt {n : ℕ} {f : Slots} {zs : List Phase} (hf : Proper n f) (hz : Legal n f zs) (o : Bool) (s : ℕ) : (gridAt n f zs o s).length ≤ n := by
  have h := (length_gridOf _).trans_le (hz.proper hf s).length_le
  unfold gridAt
  split_ifs
  · simpa [turn] using h
  · exact h

theorem height_le {n : ℕ} {f : Slots} {zs : List Phase} (hf : Proper n f) (hz : Legal n f zs) (o : Bool) (s : ℕ) (x₀ x₁ l w : ℤ) :
    height (span (gridAt n f zs o s) x₀ x₁ l w) ≤ n := by
  refine (DynLIS.lis_le_length _).trans ?_
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (length_gridAt hf hz o s)

/-! ### The union bound -/

/-- The tests that are counted. -/
def tests (n T : ℕ) : Finset (Bool × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  let D := Finset.range (T + 1)
  let N := Finset.range (gridN n)
  Finset.univ ×ˢ (D ×ˢ D) ×ˢ (N ×ˢ N) ×ˢ (N ×ˢ N) ×ˢ (N ×ˢ N)

/-- At most `2 N ^ (2 a + 10)`, so at most `N ^ (2 a + 11)`. -/
theorem card_tests {n a T : ℕ} (hT : T ≤ n ^ a * (4 * n)) : (tests n T).card ≤ gridN n ^ (2 * a + 11) := by
  have g : n ≤ gridN n := by unfold gridN; omega
  have g2 : 2 ≤ gridN n := by unfold gridN; omega
  have dates : T + 1 ≤ gridN n ^ (a + 2) := by
    have h1 : 1 ≤ gridN n ^ a := Nat.one_le_pow _ _ (by omega)
    have h2 : n ^ a * (4 * n) ≤ gridN n ^ a * (4 * n) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left g a)
    have h3 : 4 * n + 1 ≤ gridN n ^ 2 := by
      rw [pow_two]; exact le_trans (show 4 * n + 1 ≤ gridN n * 1 by unfold gridN; omega) (Nat.mul_le_mul_left _ (by omega))
    calc T + 1 ≤ gridN n ^ a * (4 * n) + gridN n ^ a * 1 := by omega
      _ = gridN n ^ a * (4 * n + 1) := by ring
      _ ≤ gridN n ^ a * gridN n ^ 2 := Nat.mul_le_mul_left _ h3
      _ = _ := by rw [← pow_add]
  simp only [tests, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool]
  calc 2 * ((T + 1) * (T + 1) * (gridN n * gridN n * (gridN n * gridN n * (gridN n * gridN n)))) = 2 * ((T + 1) * (T + 1)) * gridN n ^ 6 := by ring
    _ ≤ gridN n * (gridN n ^ (a + 2) * gridN n ^ (a + 2)) * gridN n ^ 6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul g2 (Nat.mul_le_mul dates dates))
    _ = _ := by ring

/-- The test `q` counts and fails. -/
def Breaks (B n : ℕ) (f : Slots) (zs : List Phase) (ws : List ℕ) (q : Bool × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  Fit B (gridAt n f zs q.1 q.2.1.1) (gridAt n f zs q.1 q.2.1.2) q.2.2.1.1 q.2.2.1.2 q.2.2.2.1.1 q.2.2.2.1.2 q.2.2.2.2.1 q.2.2.2.2.2 ∧
    Fails B (gridAt n f zs q.1 q.2.1.1) (gridAt n f zs q.1 q.2.1.2) q.2.2.1.1 q.2.2.1.2 q.2.2.2.1.1 q.2.2.2.1.2 q.2.2.2.2.1 q.2.2.2.2.2 ws

theorem not_good {B n : ℕ} {f : Slots} {zs : List Phase} {ws : List ℕ} (h : ¬ Good B n f zs ws) : ∃ q ∈ tests n zs.length, Breaks B n f zs ws q := by
  unfold Good at h
  push Not at h
  obtain ⟨o, s, t, hs, ht, x₀, x₁, l, w, i, j, a1, a2, a3, a4, a5, a6, fit, bad⟩ := h
  have nat : ∀ {x : ℤ}, InGrid n x → ∃ y : ℕ, (y : ℤ) = x ∧ y ∈ Finset.range (gridN n) := fun {x} hx =>
    ⟨x.toNat, Int.toNat_of_nonneg hx.1, Finset.mem_range.2 (by have := hx.1; have := hx.2; omega)⟩
  obtain ⟨x₀, rfl, b1⟩ := nat a1
  obtain ⟨x₁, rfl, b2⟩ := nat a2
  obtain ⟨l, rfl, b3⟩ := nat a3
  obtain ⟨w, rfl, b4⟩ := nat a4
  obtain ⟨i, rfl, b5⟩ := nat a5
  obtain ⟨j, rfl, b6⟩ := nat a6
  refine ⟨(o, (s, t), (x₀, x₁), (l, w), (i, j)), ?_, fit, bad⟩
  simp only [tests, Finset.mem_product, Finset.mem_univ, true_and]
  exact ⟨⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩, ⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6⟩

open Classical in
theorem breaks_few {B n b m : ℕ} {f : Slots} {zs : List Phase} (hB : 256 ≤ B) (hf : Proper n f) (hz : Legal n f zs) (hb : n ≤ 2 ^ b)
    (q : Bool × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :
    ((tapes (8 * m * b)).filter fun bits => Breaks B n f zs (wordsS b (8 * m) bits).val q).card * 8 ^ m ≤ (tapes (8 * m * b)).card := by
  by_cases h : Fit B (gridAt n f zs q.1 q.2.1.1) (gridAt n f zs q.1 q.2.1.2) q.2.2.1.1 q.2.2.1.2 q.2.2.2.1.1 q.2.2.2.1.2 q.2.2.2.2.1 q.2.2.2.2.2
  · refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun x hx => ?_))
      (one_test (b := b) (m := m) hB (sorted_gridAt n f zs q.1 q.2.1.1) (sorted_gridAt n f zs q.1 q.2.1.2) h ((height_le hf hz ..).trans hb))
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2.2⟩
  · rw [Finset.filter_false_of_mem fun x _ hx => h hx.1, Finset.card_empty, Nat.zero_mul]; exact Nat.zero_le _

/-- The number of tests, the error, and the number of draws. -/
theorem room {n a c m : ℕ} (hm : (2 * a + c + 11) * wordBits n ≤ 3 * m) : gridN n ^ (2 * a + 11) * gridN n ^ c ≤ 8 ^ m := by
  calc _ = gridN n ^ (2 * a + c + 11) := by rw [← pow_add]; congr 1; omega
    _ ≤ (2 ^ wordBits n) ^ (2 * a + c + 11) := Nat.pow_le_pow_left (le_word n) _
    _ = 2 ^ ((2 * a + c + 11) * wordBits n) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ (3 * m) := Nat.pow_le_pow_right (by norm_num) hm
    _ = _ := by rw [pow_mul]; norm_num

open Classical in
/-- **All tests together.** -/
theorem few_bad {B n a c m : ℕ} {f : Slots} {zs : List Phase} (hB : 256 ≤ B) (hf : Proper n f) (hz : Legal n f zs) (hT : zs.length ≤ n ^ a * (4 * n))
    (hm : (2 * a + c + 11) * wordBits n ≤ 3 * m) :
    ((tapes (8 * m * wordBits n)).filter fun bits => ¬ Good B n f zs (wordsS (wordBits n) (8 * m) bits).val).card * n ^ c ≤ (tapes (8 * m * wordBits n)).card := by
  have hn : n ≤ gridN n := by unfold gridN; omega
  have all := union (tapes (8 * m * wordBits n)) (tests n zs.length) (fun q bits => Breaks B n f zs (wordsS (wordBits n) (8 * m) bits).val q)
    fun q _ => breaks_few (b := wordBits n) (m := m) hB hf hz (hn.trans (le_word n)) q
  have sub : ((tapes (8 * m * wordBits n)).filter fun bits => ¬ Good B n f zs (wordsS (wordBits n) (8 * m) bits).val) ⊆
      (tapes (8 * m * wordBits n)).filter fun bits => ∃ q ∈ tests n zs.length, Breaks B n f zs (wordsS (wordBits n) (8 * m) bits).val q := fun bits hb =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hb).1, not_good (Finset.mem_filter.1 hb).2⟩
  have le := (Nat.mul_le_mul_right (8 ^ m) (Finset.card_le_card sub)).trans (all.trans (Nat.mul_le_mul_right _ (card_tests hT)))
  have r := room hm
  have pos : 0 < gridN n ^ (2 * a + 11) := Nat.pow_pos (by unfold gridN; omega)
  generalize ((tapes (8 * m * wordBits n)).filter fun bits => ¬ Good B n f zs (wordsS (wordBits n) (8 * m) bits).val).card = X at le ⊢
  generalize (tapes (8 * m * wordBits n)).card = V at le ⊢
  refine Nat.le_of_mul_le_mul_left (c := gridN n ^ (2 * a + 11)) ?_ pos
  calc gridN n ^ (2 * a + 11) * (X * n ^ c) ≤ gridN n ^ (2 * a + 11) * (X * gridN n ^ c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn c))
    _ = X * (gridN n ^ (2 * a + 11) * gridN n ^ c) := by ring
    _ ≤ X * 8 ^ m := Nat.mul_le_mul_left _ r
    _ ≤ _ := le

open Classical in
/-- **With the number of draws of the proof on paper**, for the counted program `drawS`. -/
theorem few_bad_draws {n a c : ℕ} {f : Slots} {zs : List Phase} (hf : Proper n f) (hz : Legal n f zs) (hT : zs.length ≤ n ^ a * (4 * n)) :
    ((tapes (numBits a c n)).filter fun bits => ¬ Good 256 n f zs (drawS a c n bits).val).card * n ^ c ≤ (tapes (numBits a c n)).card := by
  simp only [drawS_val]
  refine few_bad (m := (2 * a + c + 12) * wordBits n) le_rfl hf hz hT ?_
  exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_mul_of_pos_left _ (by norm_num))

end RangeLIS.BelowHalf.Odds
