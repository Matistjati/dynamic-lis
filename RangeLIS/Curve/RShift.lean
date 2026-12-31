import RangeLIS.Curve.RPieces
import RangeLIS.BelowHalf.LiveFinal

/-!
# Whole rectangles, extreme winners, and shifts by the jumps of a list of pieces

**Paper:** `lem:signed`, `lem:history`, `lem:new-maxima`.

* `feas_full`, `col_full`, `full_good`: the words of `Meet` for a rectangle.
* `slackOf`, `extreme_best`, `extreme_of`: the least and the greatest winner in one form: with `δ = 1` for the least and `δ = 0` for the greatest, every earlier row is worse by at least `δ` and every later row by at least `1 - δ`.  So one proof covers both tie rules ("For greatest winners interchange weak and strict").
* `jumpsT_spec`: "signed unit suffix additions for their internal jumps" add the function, continued by its end values ("clamping"), minus its first value; the number of unit shifts is the variation.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf (Dual.sign Dual.exists_top)
open RangeLIS.BelowHalf.Store (Splits)

variable {r₀ r₁ c₀ c₁ p j : ℤ} {M : Mat} {w G : ℤ → ℤ}

theorem row_full : (full r₀ r₁ c₀ c₁).Row p ↔ r₀ ≤ p ∧ p ≤ r₁ := by simp only [Shape.Row, full]; omega

theorem col_full : (full r₀ r₁ c₀ c₁).Col j ↔ c₀ ≤ j ∧ j ≤ c₁ := by simp only [Shape.Col, full]; omega

theorem feas_full : (full r₀ r₁ c₀ c₁).Feas p j ↔ (r₀ ≤ p ∧ p ≤ r₁) ∧ c₀ ≤ j ∧ j ≤ c₁ := by simp only [Shape.Feas, Shape.Row, full]; omega

theorem full_good (hc : c₀ ≤ c₁) : (full r₀ r₁ c₀ c₁).Good := ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => by simp only [full]; omega⟩

theorem box_full {b : Box} : b.In (full r₀ r₁ c₀ c₁) ↔ (b.r₁ ≤ b.r₂ ∧ b.c₁ ≤ b.c₂) ∧ (r₀ ≤ b.r₁ ∧ b.r₂ ≤ r₁) ∧ c₀ ≤ b.c₁ ∧ b.c₂ ≤ c₁ := by
  simp only [Box.In, feas_full, Box.Has]
  constructor
  · rintro ⟨h, h'⟩
    have h1 := h' b.r₁ b.c₁ ⟨⟨le_rfl, h.1⟩, le_rfl, h.2⟩
    have h2 := h' b.r₂ b.c₂ ⟨⟨h.1, le_rfl⟩, h.2, le_rfl⟩
    omega
  · rintro ⟨h, h'⟩
    exact ⟨h, fun p j h => by omega⟩

/-- Increasing differences in a rectangle. -/
theorem rising_full : Rising (full r₀ r₁ c₀ c₁) M ↔ ∀ s t j k, r₀ ≤ s → s ≤ t → t ≤ r₁ → c₀ ≤ j → j ≤ k → k ≤ c₁ → M s k + M t j ≤ M s j + M t k := by
  simp only [Rising, row_full, feas_full]
  constructor
  · intro h s t j k h1 h2 h3 h4 h5 h6
    exact h s t j k (by omega) h2 (by omega) h5 (by simp only [full]; omega)
  · intro h s t j k h1 h2 h3 h4 h5
    simp only [full] at h5
    exact h s t j k h1.1 h2 h3.1.2 h3.2.1 h4 (by omega)

/-! ### The extreme winners -/

/-- `1` for the least, `0` for the greatest winner. -/
def slackOf (top : Bool) : ℤ := if top then 0 else 1

theorem exists_extreme (hr : r₀ ≤ r₁) (hc : c₀ ≤ c₁) (hG : Top (full r₀ r₁ c₀ c₁) w M G) (top : Bool) (hj : c₀ ≤ j ∧ j ≤ c₁) :
    ∃ q, Extreme top {p | Wins (full r₀ r₁ c₀ c₁) w M G p j} q := by
  classical
  obtain ⟨z, hz⟩ := hG.hit j (col_full.2 hj)
  have mem : ∀ p, p ∈ {p | Wins (full r₀ r₁ c₀ c₁) w M G p j} ↔ p ∈ (Finset.Icc r₀ r₁).filter fun p => w p + M p j = G j := fun p => by
    simp only [Set.mem_setOf_eq, Wins, feas_full, Finset.mem_filter, Finset.mem_Icc]
    tauto
  have ne : ((Finset.Icc r₀ r₁).filter fun p => w p + M p j = G j).Nonempty := ⟨z, (mem z).1 hz⟩
  cases top
  · exact ⟨_, show IsLeast _ _ from ⟨(mem _).2 (Finset.min'_mem _ ne), fun p hp => Finset.min'_le _ _ ((mem p).1 hp)⟩⟩
  · exact ⟨_, show IsGreatest _ _ from ⟨(mem _).2 (Finset.max'_mem _ ne), fun p hp => Finset.le_max' _ _ ((mem p).1 hp)⟩⟩

theorem extreme_best {top : Bool} {q : ℤ} (hG : Top (full r₀ r₁ c₀ c₁) w M G) (h : Extreme top {p | Wins (full r₀ r₁ c₀ c₁) w M G p j} q) :
    (r₀ ≤ q ∧ q ≤ r₁) ∧ w q + M q j = G j ∧ ∀ p, r₀ ≤ p → p ≤ r₁ →
      (p < q → w p + M p j + slackOf top ≤ w q + M q j) ∧ (q < p → w p + M p j + (1 - slackOf top) ≤ w q + M q j) := by
  have hq : Wins (full r₀ r₁ c₀ c₁) w M G q j := by cases top <;> exact h.1
  have hj := (feas_full.1 hq.1).2
  refine ⟨(feas_full.1 hq.1).1, hq.2, fun p h1 h2 => ?_⟩
  have le := hG.le p j (feas_full.2 ⟨⟨h1, h2⟩, hj⟩)
  have hw : w p + M p j = G j → Wins (full r₀ r₁ c₀ c₁) w M G p j := fun e => ⟨feas_full.2 ⟨⟨h1, h2⟩, hj⟩, e⟩
  have eq := hq.2
  cases top <;> simp only [slackOf, Bool.false_eq_true, ↓reduceIte]
  · refine ⟨fun lt => ?_, fun _ => by omega⟩
    have : w p + M p j ≠ G j := fun e => absurd (h.2 (hw e)) (by omega)
    omega
  · refine ⟨fun _ => by omega, fun lt => ?_⟩
    have : w p + M p j ≠ G j := fun e => absurd (h.2 (hw e)) (by omega)
    omega

theorem extreme_of {top : Bool} {q : ℤ} (hG : Top (full r₀ r₁ c₀ c₁) w M G) (hj : c₀ ≤ j ∧ j ≤ c₁) (hq : r₀ ≤ q ∧ q ≤ r₁)
    (h : ∀ p, r₀ ≤ p → p ≤ r₁ → (p < q → w p + M p j + slackOf top ≤ w q + M q j) ∧ (q < p → w p + M p j + (1 - slackOf top) ≤ w q + M q j)) :
    Extreme top {p | Wins (full r₀ r₁ c₀ c₁) w M G p j} q := by
  obtain ⟨z, hz⟩ := hG.hit j (col_full.2 hj)
  have z1 := (feas_full.1 hz.1).1
  have le := hG.le q j (feas_full.2 ⟨hq, hj⟩)
  have eq : w q + M q j = G j := by
    have hz' := h z z1.1 z1.2
    have hz2 := hz.2
    rcases lt_trichotomy z q with c | c | c
    · have := hz'.1 c; cases top <;> simp only [slackOf, Bool.false_eq_true, ↓reduceIte] at this <;> omega
    · rw [← c]; exact hz2
    · have := hz'.2 c; cases top <;> simp only [slackOf, Bool.false_eq_true, ↓reduceIte] at this <;> omega
  have mem : Wins (full r₀ r₁ c₀ c₁) w M G q j := ⟨feas_full.2 ⟨hq, hj⟩, eq⟩
  cases top <;> simp only [Extreme, slackOf, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · refine ⟨mem, fun p hp => ?_⟩
    have h1 := (feas_full.1 hp.1).1
    have h2 := hp.2
    by_contra c
    have := (h p h1.1 h1.2).1 (by omega); omega
  · refine ⟨mem, fun p hp => ?_⟩
    have h1 := (feas_full.1 hp.1).1
    have h2 := hp.2
    by_contra c
    have := (h p h1.1 h1.2).2 (by omega); omega

/-- Extreme winners do not decrease. -/
theorem extreme_up (hc : c₀ ≤ c₁) (hM : Rising (full r₀ r₁ c₀ c₁) M) (hG : Top (full r₀ r₁ c₀ c₁) w M G) {top : Bool} {x y q q' : ℤ} (hxy : x ≤ y)
    (h : Extreme top {p | Wins (full r₀ r₁ c₀ c₁) w M G p x} q) (h' : Extreme top {p | Wins (full r₀ r₁ c₀ c₁) w M G p y} q') : q ≤ q' := by
  cases top
  · exact BelowHalf.Meet.least_up (full_good hc) hM hG hxy h h'
  · exact BelowHalf.Meet.greatest_up (full_good hc) hM hG hxy h h'

/-! ### Shifts -/

section Shift

variable {σ : Type} {O : Solver σ} {κ : ℕ} {I : σ → (ℤ → ℤ) → Prop} {g : ℤ → ℤ}

theorem repeatT_spec (hs : ∀ s w, I s w → ∀ up v v', I (O.shift s up v v').val (fun p => if v ≤ p ∧ p ≤ v' then w p + Dual.sign up else w p) ∧ (O.shift s up v v').cost ≤ κ)
    (up : Bool) (l h : ℤ) : ∀ (k : ℕ) (s : σ) (w : ℤ → ℤ), I s w →
      I (repeatT O up l h k s).val (fun p => if l ≤ p ∧ p ≤ h then w p + k * Dual.sign up else w p) ∧ (repeatT O up l h k s).cost ≤ k * (κ + 1) + 1
  | 0, s, w, hw => by
    refine ⟨?_, by simp [repeatT]⟩
    have e : (fun p => if l ≤ p ∧ p ≤ h then w p + ((0 : ℕ) : ℤ) * Dual.sign up else w p) = w := by funext p; simp
    rw [e]; exact hw
  | k + 1, s, w, hw => by
    obtain ⟨h1, h2⟩ := hs s w hw up l h
    obtain ⟨h3, h4⟩ := repeatT_spec hs up l h k _ _ h1
    simp only [repeatT, val_bind, cost_bind, cost_tick]
    refine ⟨?_, ?_⟩
    · have e : (fun p => if l ≤ p ∧ p ≤ h then w p + ((k + 1 : ℕ) : ℤ) * Dual.sign up else w p) =
          fun p => if l ≤ p ∧ p ≤ h then (if l ≤ p ∧ p ≤ h then w p + Dual.sign up else w p) + (k : ℤ) * Dual.sign up else
            if l ≤ p ∧ p ≤ h then w p + Dual.sign up else w p := by
        funext p; split_ifs
        · push_cast; ring
        · rfl
      rw [e]; exact h3
    · have : (k + 1) * (κ + 1) = k * (κ + 1) + (κ + 1) := by ring
      omega

/-- The function with the jumps of the pieces, continued by its end values; `u` before the first piece. -/
def stair : List Piece → ℤ → ℤ → ℤ
  | [], u, _ => u
  | r :: P, u, p => if p < r.1 then u else stair P r.2.2 p

/-- The sum of the jumps, with the one from `u` to the first value. -/
def climb : List Piece → ℤ → ℕ
  | [], _ => 0
  | r :: P, u => (r.2.2 - u).natAbs + climb P r.2.2

theorem stair_low : ∀ {P : List Piece} {l r u p : ℤ}, Splits g r l P → p < l → stair P u p = u
  | [], _, _, _, _, _, _ => rfl
  | s :: P, l, r, u, p, ⟨h1, _, _⟩, hp => by rw [stair, ite_eq_left (by omega)]

theorem stair_high : ∀ {P : List Piece} {l r u p : ℤ}, Splits g r l P → l ≤ r → l ≤ p → stair P u p = g (min p r)
  | [], l, r, u, p, H, h, _ => by simp only [Splits] at H; omega
  | s :: P, l, r, u, p, ⟨h1, h2, h3⟩, h, hp => by
    rw [stair, ite_eq_right (by omega)]
    rcases le_or_gt r s.2.1 with c | c
    · have : P = [] := by
        match P, h3 with
        | [], _ => rfl
        | t :: P, ⟨h4, _⟩ => omega
      subst this
      exact (h2 (min p r) (by omega) (by omega)).symm
    · rcases lt_or_ge p (s.2.1 + 1) with d | d
      · rw [stair_low h3 d]; exact (h2 _ (by omega) (by omega)).symm
      · exact stair_high h3 (by omega) d

theorem climb_eq : ∀ {P : List Piece} {l r u : ℤ}, Splits g r l P → l ≤ r → climb P u = (g l - u).natAbs + vary g l r
  | [], l, r, u, H, h => by simp only [Splits] at H; omega
  | s :: P, l, r, u, ⟨h1, h2, h3⟩, h => by
    have e0 := h2 l le_rfl h1.2.1
    have e1 := h2 s.2.1 h1.2.1 le_rfl
    have v0 : vary g l s.2.1 = 0 := vary_const h2
    have v1 := vary_add (g := g) h1.2.1 h1.2.2
    rw [climb, ← e0]
    rcases le_or_gt r s.2.1 with c | c
    · have : P = [] := by
        match P, h3 with
        | [], _ => rfl
        | t :: P, ⟨h4, _⟩ => omega
      subst this
      have : s.2.1 = r := by omega
      rw [this] at v0
      rw [v0]; rfl
    · rw [climb_eq h3 (by omega), e0, ← e1]
      have v2 := vary_add (g := g) (l := s.2.1) (m := s.2.1 + 1) (h := r) (by omega) (by omega)
      have v3 : vary g s.2.1 (s.2.1 + 1) = (g (s.2.1 + 1) - g s.2.1).natAbs := by
        unfold vary
        rw [show Finset.Ico s.2.1 (s.2.1 + 1) = {s.2.1} by ext x; simp; omega, Finset.sum_singleton]
      omega

theorem jumpsT_stair (hs : ∀ s w, I s w → ∀ up v v', I (O.shift s up v v').val (fun p => if v ≤ p ∧ p ≤ v' then w p + Dual.sign up else w p) ∧ (O.shift s up v v').cost ≤ κ)
    (hi : ℤ) (neg : Bool) {r : ℤ} : ∀ (P : List Piece) (l : ℤ) (s : σ) (w : ℤ → ℤ) (u : ℤ), I s w → Splits g r l P →
      (∃ w', I (jumpsT O hi neg s u P).val w' ∧ ∀ p, p ≤ hi → w' p = w p + (if neg then -1 else 1) * (stair P u p - u)) ∧
        (jumpsT O hi neg s u P).cost ≤ climb P u * (κ + 1) + 2 * P.length + 1
  | [], l, s, w, u, hw, _ => ⟨⟨w, hw, fun p _ => by simp [stair]⟩, by simp [jumpsT, climb]⟩
  | q :: P, l, s, w, u, hw, ⟨a1, a2, a3⟩ => by
    obtain ⟨h1, h2⟩ := repeatT_spec hs (if neg then decide (q.2.2 < u) else decide (u < q.2.2)) q.1 hi (q.2.2 - u).natAbs s w hw
    obtain ⟨⟨w', h3, h4⟩, h5⟩ := jumpsT_stair hs hi neg P _ _ _ q.2.2 h1 a3
    simp only [jumpsT, val_bind, cost_bind, cost_tick]
    refine ⟨⟨w', h3, fun p hp => ?_⟩, ?_⟩
    · rw [h4 p hp, stair]
      by_cases c : p < q.1
      · rw [stair_low a3 (by omega), ite_eq_right (by omega), ite_eq_left c]; ring
      · rw [ite_eq_left ⟨by omega, hp⟩, ite_eq_right c]
        have : ((q.2.2 - u).natAbs : ℤ) * Dual.sign (if neg then decide (q.2.2 < u) else decide (u < q.2.2)) = (if neg then -1 else 1) * (q.2.2 - u) := by
          cases neg <;> simp only [Dual.sign, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] <;> split_ifs <;> omega
        rw [this]; ring
    · have : climb (q :: P) u * (κ + 1) = (q.2.2 - u).natAbs * (κ + 1) + climb P q.2.2 * (κ + 1) := by rw [climb]; ring
      rw [List.length_cons]; omega

/-- **Adding or taking away a function on `[l, r]`, "using clamping":** at every row up to `hi` the change is `± (g(π p) - g l)`; the price is the variation of `g`, times one shift. -/
theorem jumpsT_spec (hs : ∀ s w, I s w → ∀ up v v', I (O.shift s up v v').val (fun p => if v ≤ p ∧ p ≤ v' then w p + Dual.sign up else w p) ∧ (O.shift s up v v').cost ≤ κ)
    (hi : ℤ) (neg : Bool) {l r : ℤ} (hl : l ≤ r) {P : List Piece} (H : Splits g r l P) {s : σ} {w : ℤ → ℤ} (hw : I s w) :
    (∃ w', I (jumpsT O hi neg s (headV P) P).val w' ∧ ∀ p, p ≤ hi → w' p = w p + (if neg then -1 else 1) * (g (max l (min p r)) - g l)) ∧
      (jumpsT O hi neg s (headV P) P).cost ≤ vary g l r * (κ + 1) + 2 * P.length + 1 := by
  obtain ⟨⟨w', h1, h2⟩, h3⟩ := jumpsT_stair hs hi neg P l s w (headV P) hw H
  rw [climb_eq H hl, splits_head hl H, sub_self, Int.natAbs_zero, zero_add] at h3
  rw [splits_head hl H] at h1 h2 ⊢
  refine ⟨⟨w', h1, fun p hp => ?_⟩, h3⟩
  rw [h2 p hp]
  rcases lt_or_ge p l with c | c
  · rw [stair_low H c, max_eq_left (by omega)]
  · rw [stair_high H hl c, max_eq_right (by omega)]

end Shift

end RangeLIS.Curve
