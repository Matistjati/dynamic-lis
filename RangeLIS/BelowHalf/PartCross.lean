module

public import RangeLIS.BelowHalf.PartScan

/-!
# Range LIS with both operations below `√n`, part 6: the rectangles of one node

**`crossS_spec`**: the terms that `crossS` makes from the points in `(a, c]` and `(c, b]` are right (`Crossing`): they are nonempty rectangles, every pair
`a ≤ i < c ≤ j ≤ b` is in exactly one, a low span has a score below `2 B S`, and a high span has a score `H* ≥ B S` with
`B (H* - H(h, v)) ≤ 2 H*`: no pair of the rectangle has lost more than two parts in `B`. `crossS_cost`, `crossS_length`.

The second inequality (`corner_loss`) is that of the proof on paper: by increasing differences the loss of the corner is at most the loss of the starts against `c` plus that
of the ends against `c`, and two scores in one bin differ by at most one part in `B` (`binNo_close`).

`2 ≤ B` is used: the pairs next to the divider have a low bin on either side only if `1 < B S`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps WaveLIS
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock.K3 (two_le_lg)

variable {B S : ℕ} {Z : List Point} {x₀ x₁ a b c : ℤ}

/-! ### Scores and bands -/

theorem strip_band {i j : ℤ} (hi : a ≤ i) (hj : j ≤ b) : strip (band Z a b) x₀ x₁ i j = strip Z x₀ x₁ i j := by
  unfold strip score band
  rw [List.filter_filter]
  congr 3
  refine List.filter_congr fun z _ => ?_
  rw [Bool.and_eq_left_iff_imp]
  simp only [WaveLIS.interior, decide_eq_true_eq]
  omega

theorem strip_nonneg (Z : List Point) (x₀ x₁ i j : ℤ) : 0 ≤ strip Z x₀ x₁ i j := by unfold strip score; positivity

theorem strip_self (Z : List Point) (x₀ x₁ i : ℤ) : strip Z x₀ x₁ i i = 0 := by
  unfold strip score
  rw [List.filter_eq_nil_iff.2 fun z _ => by simp only [WaveLIS.interior, decide_eq_true_eq]; omega]
  rfl

theorem strip_mono (hZ : Sorted Z) {i i' j j' : ℤ} (hi : i' ≤ i) (hj : j ≤ j') : strip Z x₀ x₁ i j ≤ strip Z x₀ x₁ i' j' := by
  obtain ⟨C, hC, e⟩ := WaveLIS.realize hZ (x₀, i) (x₁, j)
  unfold strip
  rw [e]
  refine WaveLIS.fits_le hZ ⟨hC.1, fun z hz => ?_⟩
  obtain ⟨m, d, le⟩ := hC.2 z hz
  exact ⟨m, ⟨d.1, hi.trans_lt d.2⟩, le.1, le.2.trans hj⟩

/-- A chain is cut at the height `c`. -/
theorem strip_cut (hZ : Sorted Z) (hx : x₀ ≤ x₁) {i j : ℤ} (h1 : i ≤ c) (h2 : c ≤ j) : strip Z x₀ x₁ i j ≤ strip Z x₀ x₁ i c + strip Z x₀ x₁ c j := by
  have := strip_monge hZ hx h1 h2 (le_refl j)
  have m := strip_monge hZ hx h1 (le_refl c) h2
  rw [strip_self] at m
  omega

/-- **The loss of the corner.** -/
theorem corner_loss (hZ : Sorted Z) (hx : x₀ ≤ x₁) {l h v w : ℤ} (h1 : l ≤ h) (h2 : h ≤ c) (h3 : c ≤ v) (h4 : v ≤ w) :
    strip Z x₀ x₁ l w - strip Z x₀ x₁ h v ≤ (strip Z x₀ x₁ l c - strip Z x₀ x₁ h c) + (strip Z x₀ x₁ c w - strip Z x₀ x₁ c v) := by
  have m1 := strip_monge hZ hx h1 h2 (h3.trans h4)
  have m2 := strip_monge hZ hx h2 h3 h4
  omega

/-! ### Products -/

def rect (s e : Bin) : Term := ⟨.high, s.lo, s.hi, e.lo, e.hi⟩

theorem rowS_eq (s : Bin) (acc : List Term) (J : List Bin) :
    (rowS s acc J).val = (J.filter fun x => !(s.low && x.low)).map (rect s) ++ acc ∧ (rowS s acc J).cost = J.length + 1 := by
  induction J with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    simp only [rowS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, ih.1, ih.2, List.length_cons, List.filter_cons]
    refine ⟨?_, by omega⟩
    cases s.low <;> cases x.low <;> simp [rect]

theorem gridS_eq (J : List Bin) (acc : List Term) (A : List Bin) :
    (gridS J acc A).val = (A.flatMap fun s => (J.filter fun x => !(s.low && x.low)).map (rect s)) ++ acc ∧
      (gridS J acc A).cost = A.length * (J.length + 2) + 1 := by
  induction A with
  | nil => exact ⟨rfl, by simp [gridS]⟩
  | cons s A ih =>
    simp only [gridS, val_bind, cost_bind, cost_tick, ih.1, ih.2, (rowS_eq s _ J).1, (rowS_eq s _ J).2, List.length_cons, List.flatMap_cons, List.append_assoc]
    exact ⟨trivial, by ring⟩

theorem gridS_length (J : List Bin) (acc : List Term) (A : List Bin) : (gridS J acc A).val.length ≤ A.length * J.length + acc.length := by
  rw [(gridS_eq J acc A).1, List.length_append]
  refine Nat.add_le_add_right ?_ _
  induction A with
  | nil => simp
  | cons s A ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.add_mul, Nat.one_mul]
    have := List.length_filter_le (fun x : Bin => !(s.low && x.low)) J
    omega

theorem mem_gridS {J A : List Bin} {acc : List Term} {t : Term} : t ∈ (gridS J acc A).val ↔
    (∃ s ∈ A, ∃ e ∈ J, ¬ (s.low = true ∧ e.low = true) ∧ rect s e = t) ∨ t ∈ acc := by
  rw [(gridS_eq J acc A).1]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff, and_assoc]
  refine or_congr (exists_congr fun s => and_congr_right fun _ => exists_congr fun e => and_congr_right fun _ => and_congr_left fun _ => ?_) Iff.rfl
  cases s.low <;> cases e.low <;> simp

/-! ### One node -/

/-- The bin of `H(i, c)`. -/
def keyDown (B S : ℕ) (Z : List Point) (x₀ x₁ c i : ℤ) : ℕ := binNo B S (strip Z x₀ x₁ i c).toNat

theorem sorted_band (hZ : Sorted Z) (a b : ℤ) : Sorted (band Z a b) := hZ.filter _

theorem mem_band {z : Point} : z ∈ band Z a b ↔ z ∈ Z ∧ a < z.2 ∧ z.2 ≤ b := by simp [band]

theorem Runs.congr {key key' : ℤ → ℕ} {hi st : ℤ} {bs : List Bin} (h : Runs key B hi st bs) (e : ∀ j, st ≤ j → j ≤ hi → key j = key' j) :
    Runs key' B hi st bs := by
  induction h with
  | last h k => rw [e _ le_rfl h]; exact .last h fun j h1 h2 => by rw [← e j h1 h2, ← e _ le_rfl h]; exact k j h1 h2
  | @cons st u bs h k lt r ih =>
    have := r.le
    have e0 := e st le_rfl (by omega)
    rw [e0]
    exact .cons h (fun j h1 h2 => by rw [← e j h1 (by omega), ← e0]; exact k j h1 h2) (by rw [← e0, ← e _ (by omega) (by omega)]; exact lt)
      (ih fun j h1 h2 => e j (by omega) h2)

/-- The scans of both sides. The one for the starts is about `-i`. -/
theorem sides (hB : 2 ≤ B) (hS : 0 < S) (hZ : Sorted Z) (inside : ∀ z ∈ Z, x₀ < z.1 ∧ z.1 ≤ x₁) (h1 : a < c) (h2 : c ≤ b) :
    Runs (fun j => keyDown B S Z x₀ x₁ c (-j)) B (-a) (1 - c) (binsS B S (1 - c) (-a) ((band Z a c).map (turnP 0 0))).val ∧
      Runs (keyUp B S Z x₀ x₁ c) B b c (binsS B S c b (band Z c b)).val := by
  have hB' : 0 < B := by omega
  constructor
  · have h := binsS_spec (c := -c) (x₀ := -x₁) (x₁ := -x₀) (lo := 1 - c) (hi := -a) hB' hS (sorted_turn 0 0 (sorted_band hZ a c))
      (Z := (band Z a c).map (turnP 0 0)) (List.reverse_perm _).symm (fun z hz => ?_) (fun z hz => ?_) (by omega)
    · refine h.congr fun j j1 j2 => ?_
      have := score_turn 0 0 (band Z a c) (x₀, -j) (x₁, c)
      simp only [turnV, zero_sub, neg_neg] at this
      unfold keyUp keyDown
      rw [show strip (turn 0 0 (band Z a c)) (-x₁) (-x₀) (-c) j = strip (band Z a c) x₀ x₁ (-j) c from this, strip_band (by omega) le_rfl]
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz)
      have m := mem_band.1 hw
      have := inside w m.1
      simp only [turnP]; omega
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz)
      have m := mem_band.1 hw
      simp only [turnP]; omega
  · refine (binsS_spec (c := c) (x₀ := x₀) (x₁ := x₁) hB' hS (sorted_band hZ c b) (List.Perm.refl _) (fun z hz => ?_) (fun z hz => ?_) h2).congr fun j j1 j2 => ?_
    · have m := mem_band.1 hz; have := inside z m.1; exact ⟨this.1, this.2, m.2.1⟩
    · have m := mem_band.1 hz; exact ⟨m.2.1.le, m.2.2⟩
    · unfold keyUp; rw [strip_band le_rfl j2]

theorem crossS_val (a c b : ℤ) (Z₁ Z₂ : List Point) :
    let A := (binsS B S (1 - c) (-a) (Z₁.map (turnP 0 0))).val
    let J := (binsS B S c b Z₂).val
    (crossS B S a c b Z₁ Z₂).val = (gridS J [⟨.low, -(lastLow (1 - c) A).val, c - 1, c, (lastLow c J).val⟩]
      (A.map fun x => (⟨-x.hi, -x.lo, x.low⟩ : Bin))).val := by
  intro A J; simp only [crossS, val_bind, val_mapL, A, J]

/-- **The terms of a node are right.** -/
theorem crossS_spec (hB : 2 ≤ B) (hS : 0 < S) (hZ : Sorted Z) (hx : x₀ ≤ x₁) (inside : ∀ z ∈ Z, x₀ < z.1 ∧ z.1 ≤ x₁) (h1 : a < c) (h2 : c ≤ b) :
    Crossing (strip Z x₀ x₁) B S a c b (crossS B S a c b (band Z a c) (band Z c b)).val := by
  have hB' : 0 < B := by omega
  have big : 1 < B * S := lt_of_lt_of_le (by omega : 1 < B) (Nat.le_mul_of_pos_right B hS)
  obtain ⟨rA, rJ⟩ := sides (B := B) (S := S) hB hS hZ inside h1 h2
  rw [crossS_val]
  set A := (binsS B S (1 - c) (-a) ((band Z a c).map (turnP 0 0))).val
  set J := (binsS B S c b (band Z c b)).val
  have low1 : keyDown B S Z x₀ x₁ c (-(1 - c)) < B := by
    unfold keyDown
    rw [binNo_low hB' hS]
    have := (strip_start hZ x₀ x₁ (c - 1) c).2
    rw [sub_add_cancel, strip_self] at this
    rw [show -(1 - c) = c - 1 by ring]; omega
  have low2 : keyUp B S Z x₀ x₁ c c < B := by
    unfold keyUp
    rw [binNo_low hB' hS, strip_self]; simp; omega
  obtain ⟨u1, u2, u3, u4⟩ := rA.lastLow (1 - c) low1
  obtain ⟨w1, w2, w3, w4⟩ := rJ.lastLow c low2
  set u := (lastLow (1 - c) A).val
  set w := (lastLow c J).val
  have nn := strip_nonneg Z x₀ x₁
  refine ⟨fun t ht => ?_, fun i j i1 i2 j1 j2 => ?_, ?_, fun t ht hk => ?_, fun t ht hk => ?_⟩
  · rcases mem_gridS.1 ht with ⟨s', hs', e, he, -, rfl⟩ | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
      have m1 := (rA.mem s hs).1
      have m2 := (rJ.mem e he).1
      simp only [rect]
      exact ⟨by decide, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · rw [List.mem_singleton.1 ht]
      exact ⟨fun h => (by cases h), by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, le_rfl, w1, w2⟩
  · obtain ⟨s, hs, s1, s2⟩ := rA.cover (-i) (by omega) (by omega)
    obtain ⟨e, he, e1, e2⟩ := rJ.cover j j1 j2
    by_cases hl : s.low = true ∧ e.low = true
    · have a1 := u4 s hs hl.1
      have a2 := w4 e he hl.2
      exact ⟨_, mem_gridS.2 (Or.inr (List.mem_singleton_self _)), by dsimp only; omega, by dsimp only; omega, j1, by dsimp only; omega, by omega⟩
    · exact ⟨_, mem_gridS.2 (Or.inl ⟨_, List.mem_map_of_mem hs, e, he, hl, rfl⟩), by simp only [rect]; omega, by simp only [rect]; omega, e1, e2, by omega⟩
  · rw [(gridS_eq J _ _).1, List.pairwise_append]
    refine ⟨List.pairwise_flatMap.2 ⟨fun s' _ => ?_, ?_⟩, List.pairwise_singleton _ _, fun t ht t' ht' i j => ?_⟩
    · refine List.pairwise_map.2 ((rJ.once.filter _).imp fun {x y} hxy i j h => ?_)
      have := h.1.2.2.2.1; have := h.2.2.2.1
      simp only [rect] at *; omega
    · refine List.pairwise_map.2 (rA.once.imp fun {x y} hxy t ht t' ht' i j h => ?_)
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 ht
      obtain ⟨e', -, rfl⟩ := List.mem_map.1 ht'
      have := h.1.1; have := h.2.2.1
      simp only [rect] at *; omega
    · rw [List.mem_singleton.1 ht']
      obtain ⟨s', hs', ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
      obtain ⟨he, hl⟩ := List.mem_filter.1 he
      rintro ⟨⟨a1, a2, a3, a4, -⟩, b1, b2, b3, b4, -⟩
      simp only [rect] at a1 a2 a3 a4 b1 b2 b3 b4
      obtain ⟨-, k1, l1, -⟩ := rA.mem s hs
      obtain ⟨-, k2, l2, -⟩ := rJ.mem e he
      have c1 := u3 (-i) (by omega) (by omega)
      have c2 := w3 j b3 b4
      rw [k1 (-i) (by omega) (by omega)] at c1
      rw [k2 j a3 a4] at c2
      simp [l1, l2, c1, c2] at hl
  · rcases mem_gridS.1 ht with ⟨s', -, e, -, -, rfl⟩ | ht
    · exact absurd hk (by simp [rect])
    · rw [List.mem_singleton.1 ht]
      have c1 := (binNo_low hB' hS _).1 (u3 u u1 le_rfl)
      have c2 := (binNo_low hB' hS _).1 (w3 w w1 le_rfl)
      have := strip_cut (c := c) hZ hx (i := -u) (j := w) (by omega) (by omega)
      have := nn (-u) c; have := nn c w
      dsimp only
      zify at c1 c2 ⊢
      omega
  · rcases mem_gridS.1 ht with ⟨s', hs', e, he, hl, rfl⟩ | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
      obtain ⟨⟨m1, m2, m3⟩, k1, l1, -⟩ := rA.mem s hs
      obtain ⟨⟨n1, n2, n3⟩, k2, l2, -⟩ := rJ.mem e he
      have c1 := binNo_close hB' hS (Int.toNat_le_toNat (strip_mono (x₀ := x₀) (x₁ := x₁) hZ (neg_le_neg m2) (le_refl c))) (k1 s.hi m2 le_rfl).symm
      have c2 := binNo_close hB' hS (Int.toNat_le_toNat (strip_mono (x₀ := x₀) (x₁ := x₁) hZ (le_refl c) n2)) (k2 e.hi n2 le_rfl).symm
      have loss := corner_loss (c := c) hZ hx (l := -s.hi) (h := -s.lo) (v := e.lo) (w := e.hi) (by omega) (by omega) (by omega) n2
      have g1 := strip_mono (x₀ := x₀) (x₁ := x₁) hZ (le_refl (-s.hi)) (show c ≤ e.hi by omega)
      have g2 := strip_mono (x₀ := x₀) (x₁ := x₁) hZ (show -s.hi ≤ c by omega) (le_refl e.hi)
      have p1 := nn (-s.hi) c; have p2 := nn c e.hi; have p3 := nn (-s.lo) c; have p4 := nn c e.lo
      have hi : (B * S : ℤ) ≤ strip Z x₀ x₁ (-s.hi) e.hi := by
        by_cases h : s.low = true
        · have : ¬ keyUp B S Z x₀ x₁ c e.hi < B := fun lt => hl ⟨h, by rw [l2]; exact decide_eq_true (by rw [← k2 e.hi n2 le_rfl]; exact lt)⟩
          unfold keyUp at this
          rw [binNo_low hB' hS] at this
          zify at this; omega
        · have : ¬ keyDown B S Z x₀ x₁ c (-s.hi) < B := fun lt => h (by rw [l1]; exact decide_eq_true (by rw [← k1 s.hi m2 le_rfl]; exact lt))
          unfold keyDown at this
          rw [binNo_low hB' hS] at this
          zify at this; omega
      simp only [rect]
      refine ⟨hi, ?_⟩
      have m := mul_le_mul_of_nonneg_left loss (Int.natCast_nonneg B)
      zify [Int.toNat_le_toNat (strip_mono (x₀ := x₀) (x₁ := x₁) hZ (neg_le_neg m2) (le_refl c)),
        Int.toNat_le_toNat (strip_mono (x₀ := x₀) (x₁ := x₁) hZ (le_refl c) n2)] at c1 c2
      rw [Int.toNat_of_nonneg p1, Int.toNat_of_nonneg p3] at c1
      rw [Int.toNat_of_nonneg p2, Int.toNat_of_nonneg p4] at c2
      have d1 := c1.trans (max_le g1 hi)
      have d2 := c2.trans (max_le g2 hi)
      rw [mul_add] at m
      linarith
    · rw [List.mem_singleton.1 ht] at hk; exact absurd hk (by simp)

end RangeLIS.BelowHalf
