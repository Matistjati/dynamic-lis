module

public import RangeLIS.BelowHalf.CertTicket
public import RangeLIS.BelowHalf.OddsTape
public import RangeLIS.BelowHalf.OddsTail

/-!
# Range LIS with both operations below `√n`: one test

One test: points `Z` at birth and `Y` at a later (or earlier) date, a rectangle `(x₀, x₁] × (l, w]`, and two heights `i`, `j`. The layers are made from the
points of `Z` in the rectangle.

* `Fit`: what the test must satisfy to count: the span has a chain, the pair `(i, j)` had lost at most `2 / B` of it at birth, and at most `1 / B` of it
  has changed. All pairs of all high terms are so (`OddsGood.lean`).
* `Fails ws`: at least a quarter of the words `ws` draw a rank whose layer does not attain `(i, j)` for `Y`.
* **`one_test`**: with `8 m` words, a test that counts fails with probability at most `8 ^ (-m)`; at most `8 / 256` of the words are bad for it (the proof on paper: `10 / 256`).
* `Attains.box`: only the points of the rectangle matter.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Odds

open Steps WaveLIS

variable {B k : ℕ} {Z Y : List Point} {x₀ x₁ l w i j : ℤ}

/-- The longest chain of a list of points. -/
def height (Z : List Point) : ℕ := DynLIS.lis (Z.map Prod.snd)

/-- The points of the rectangle. -/
abbrev span (Z : List Point) (x₀ x₁ l w : ℤ) : List Point := boxOf (x₀, l) (x₁, w) Z

/-- The test counts. -/
structure Fit (B : ℕ) (Z Y : List Point) (x₀ x₁ l w i j : ℤ) : Prop where
  start : l ≤ i
  stop : j ≤ w
  pos : 0 < height (span Z x₀ x₁ l w)
  old : B * (height (span Z x₀ x₁ l w) - strip Z x₀ x₁ i j) ≤ 2 * (height (span Z x₀ x₁ l w) : ℤ)
  near : ∃ k, Apart (x₀, l) (x₁, w) k Z Y ∧ B * k ≤ height (span Z x₀ x₁ l w)

/-- The layer that the word `x` draws. -/
def drawn (B : ℕ) (Z₀ : List Point) (x : ℕ) : List Point := layer B (height Z₀) Z₀ (1 + x % height Z₀)

/-- The test fails: at least a quarter of the words draw a layer that does not attain. -/
def Fails (B : ℕ) (Z Y : List Point) (x₀ x₁ l w i j : ℤ) (ws : List ℕ) : Prop :=
  ws.length ≤ 4 * (ws.filter fun x => decide (¬ Attains Y x₀ x₁ (drawn B (span Z x₀ x₁ l w) x) i j)).length

instance (B : ℕ) (Z Y : List Point) (x₀ x₁ l w i j : ℤ) (ws : List ℕ) : Decidable (Fails B Z Y x₀ x₁ l w i j ws) := inferInstanceAs (Decidable (_ ≤ _))

/-! ### Only the rectangle matters -/

theorem Apart.span (h : Apart (x₀, l) (x₁, w) k Z Y) : Apart (x₀, l) (x₁, w) k (span Z x₀ x₁ l w) Y := by
  unfold Apart at h ⊢
  have e1 : boxOf (x₀, l) (x₁, w) (Odds.span Z x₀ x₁ l w) = boxOf (x₀, l) (x₁, w) Z := by
    unfold Odds.span boxOf; rw [List.filter_filter]; exact List.filter_congr fun z _ => Bool.and_self _
  have e2 : (boxOf (x₀, l) (x₁, w) Y).filter (fun z => decide (z ∉ Odds.span Z x₀ x₁ l w)) = (boxOf (x₀, l) (x₁, w) Y).filter fun z => decide (z ∉ Z) :=
    List.filter_congr fun z hz => decide_eq_decide.2 (not_congr ⟨fun h => List.mem_of_mem_filter h, fun h => List.mem_filter.2 ⟨h, (List.mem_filter.1 hz).2⟩⟩)
  rw [e1, e2]; exact h

/-- Whether a layer attains depends on the present points in the rectangle only. -/
theorem attains_box {M : List Point} (hM : ∀ p ∈ M, x₀ ≤ p.1 ∧ p.1 ≤ x₁) (hi : l ≤ i) (hj : j ≤ w) :
    Attains (span Y x₀ x₁ l w) x₀ x₁ M i j ↔ Attains Y x₀ x₁ M i j := by
  have a1 : ((x₀, l) : Point) ≤ (x₀, i) := ⟨le_rfl, hi⟩
  have a2 : ((x₁, j) : Point) ≤ (x₁, w) := ⟨le_rfl, hj⟩
  unfold Attains
  refine exists_congr fun p => and_congr_right fun hp => and_congr_right fun h1 => and_congr_right fun h2 => ?_
  have b1 : p ≤ ((x₁, w) : Point) := ⟨(hM p hp).2, h2.trans hj⟩
  have b2 : ((x₀, l) : Point) ≤ p := ⟨(hM p hp).1, hi.trans h1⟩
  unfold through strip
  rw [score_box a1 b1, score_box b2 a2, score_box a1 a2]

/-! ### The number of bad words -/

theorem count_ofFn {M d : ℕ} (f : Fin d → Fin M) (q : ℕ → Bool) :
    ((List.ofFn fun r => (f r : ℕ)).filter q).length = ((Finset.univ : Finset (Fin d)).filter fun r => q (f r) = true).card := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.ofFn_succ, Fin.card_filter_univ_succ, ← ih fun r => f r.succ, List.filter_cons]
    split_ifs <;> simp

/-- **At most `8 / 256` of the words are bad.** -/
theorem bad_words {M : ℕ} (hB : 256 ≤ B) (hZ : Sorted Z) (hY : Sorted Y) (h : Fit B Z Y x₀ x₁ l w i j) (hM : height (span Z x₀ x₁ l w) ≤ M) :
    256 * ((Finset.univ : Finset (Fin M)).filter fun x : Fin M => ¬ Attains Y x₀ x₁ (drawn B (span Z x₀ x₁ l w) x) i j).card ≤ 8 * M := by
  obtain ⟨k, ap, hk⟩ := h.near
  set Z₀ := span Z x₀ x₁ l w with hZ₀
  set H := height Z₀ with hH
  have a1 : ((x₀, l) : Point) ≤ (x₀, i) := ⟨le_rfl, h.start⟩
  have a2 : ((x₁, j) : Point) ≤ (x₁, w) := ⟨le_rfl, h.stop⟩
  have old := h.old
  rw [← hZ₀, ← hH, show strip Z x₀ x₁ i j = strip Z₀ x₀ x₁ i j from (score_box a1 a2).symm] at old
  have bad := bad_ranks (B := B) (H := H) (sorted_box _ _ hZ) hY (l := l) (w := w) (fun z hz => by
    have := (List.mem_filter.1 hz).2
    simp only [WaveLIS.interior, decide_eq_true_eq] at this
    exact ⟨this.1, this.2.2.1, this.2.1, this.2.2.2⟩) rfl h.start h.stop old (Apart.span ap) hk
  set R := (Finset.Icc 1 H).filter fun r => ¬ Attains Y x₀ x₁ (layer B H Z₀ r) i j
  have hR : 256 * R.card ≤ 4 * H := (Nat.mul_le_mul_right _ hB).trans bad
  have sub : ((Finset.univ : Finset (Fin M)).filter fun x : Fin M => ¬ Attains Y x₀ x₁ (drawn B Z₀ x) i j) ⊆
      (Finset.univ : Finset (Fin M)).filter fun x : Fin M => 1 + (x : ℕ) % H ∈ R := fun x hx => by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, ?_⟩, (Finset.mem_filter.1 hx).2⟩⟩
    have := Nat.mod_lt (x : ℕ) (show 0 < H from h.pos); omega
  have b := bias h.pos hM R
  refine Nat.le_of_mul_le_mul_left (c := H) ?_ h.pos
  calc _ = 256 * (H * ((Finset.univ : Finset (Fin M)).filter fun x : Fin M => ¬ Attains Y x₀ x₁ (drawn B Z₀ x) i j).card) := by ring
    _ ≤ 256 * (2 * (R.card * M)) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Finset.card_le_card sub)).trans b)
    _ = 256 * R.card * (2 * M) := by ring
    _ ≤ 4 * H * (2 * M) := Nat.mul_le_mul_right _ hR
    _ = _ := by ring

open Classical in
/-- **One test fails on few tapes**: at most one in `8 ^ m`, for `8 m` words of `b` bits. -/
theorem one_test {b m : ℕ} (hB : 256 ≤ B) (hZ : Sorted Z) (hY : Sorted Y) (h : Fit B Z Y x₀ x₁ l w i j) (hb : height (span Z x₀ x₁ l w) ≤ 2 ^ b) :
    ((tapes (8 * m * b)).filter fun bits => Fails B Z Y x₀ x₁ l w i j (wordsS b (8 * m) bits).val).card * 8 ^ m ≤ (tapes (8 * m * b)).card := by
  have e : ((tapes (8 * m * b)).filter fun bits => Fails B Z Y x₀ x₁ l w i j (wordsS b (8 * m) bits).val).card =
      ((Finset.univ : Finset (Fin (8 * m) → Fin (2 ^ b))).filter fun f => Fails B Z Y x₀ x₁ l w i j (List.ofFn fun r => (f r : ℕ))).card := by
    convert card_words (8 * m) b (Fails B Z Y x₀ x₁ l w i j)
  rw [e, card_tapes, Nat.mul_comm (8 * m) b, pow_mul]
  have t := tail (M := 2 ^ b) (m := m) (fun x : Fin (2 ^ b) => ¬ Attains Y x₀ x₁ (drawn B (span Z x₀ x₁ l w) x) i j) (by
    have := bad_words hB hZ hY h hb
    omega)
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun f hf => ?_)) t
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  have := (Finset.mem_filter.1 hf).2
  rw [Fails, List.length_ofFn, count_ofFn] at this
  simpa only [decide_eq_true_eq] using this

end RangeLIS.BelowHalf.Odds
