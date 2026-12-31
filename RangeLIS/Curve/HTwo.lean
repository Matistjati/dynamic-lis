import RangeLIS.Curve.HOne

/-!
# Letter H, proofs 3: `suppress`, `seek`, `handover`

**Paper:** `thm:ordered-maxima`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Rising Mat Top Wins)
open RangeLIS.BelowHalf (Dual.sign)

variable {ι σ : Type} {E : Reads ι σ} {bx : ι → LayerBox} {c : ι} {C : Mat} {pr : ℕ} {J : σ → (ℤ → ℤ) → Prop} {s : σ} {w : ℤ → ℤ} {lo hi u v p δ : ℤ}

/-- Every pivot outside of `[lo, hi]` has an excess of at most `D` over some pivot inside, at all terminals in `[u, v]`.  For `D = -1`: it loses strictly. -/
def Excess (B : LayerBox) (C : Mat) (w : ℤ → ℤ) (lo hi u v D : ℤ) : Prop :=
  ∀ j, u ≤ j → j ≤ v → ∀ p, B.p0 ≤ p → p ≤ B.p1 → (p < lo ∨ hi < p) → ∃ p', lo ≤ p' ∧ p' ≤ hi ∧ w p + C p j ≤ w p' + C p' j + D

/-- "They are both inside exactly when the condition holds, by monotonicity": the part that is needed after the test. -/
theorem inside_strict (hC : Rising (bx c).ends C) (hlo : (bx c).p0 ≤ lo) (hhi : hi ≤ (bx c).p1) (hu : (bx c).z0 ≤ u) (hv : v ≤ (bx c).z1) {x y : ℤ}
    (hx : First (bx c).p0 (bx c).p1 (fun p => w p + C p u) x) (hy : ∀ q, Best (bx c).p0 (bx c).p1 (fun p => w p + C p v) q → q ≤ y) (h1 : lo ≤ x) (h2 : y ≤ hi) :
    Excess (bx c) C w lo hi u v (-1) := by
  intro j j1 j2 p p1 p2 out
  have R : Rising (full (bx c).z0 (bx c).z1 (bx c).p0 (bx c).p1) fun j p => w p + C p j :=
    rising_of fun s t j k a1 a2 a3 a4 a5 a6 => by have := Rising.use hC a4 a5 a6 a1 a2 a3; omega
  obtain ⟨z, hz⟩ := exists_first (p1.trans p2) (fun p => w p + C p j)
  have z1 : lo ≤ z := h1.trans (first_mono R hu j1 (j2.trans hv) hx hz)
  have top : ∀ q, Best (bx c).p0 (bx c).p1 (fun p => w p + C p j) q → q ≤ hi := by
    intro q hq
    obtain ⟨a, ha⟩ := exists_first (p1.trans p2) (fun p => w p + C p v)
    by_cases k : q ≤ a
    · exact k.trans ((hy a ha.1).trans h2)
    · -- the exchange
      have e := Rising.use R (hu.trans j1) j2 hv ha.1.1.1 (not_le.1 k).le hq.1.2
      have e1 := hq.2 a ha.1.1.1 ha.1.1.2
      have e2 := ha.1.2 q hq.1.1 hq.1.2
      refine (hy q (best_iff.2 ⟨hq.1, ?_⟩)).trans h2
      rw [← ha.1.eq]; dsimp only at *; omega
  refine ⟨z, z1, top z hz.1, ?_⟩
  have le := hz.1.2 p p1 p2
  by_contra k
  have b : Best (bx c).p0 (bx c).p1 (fun p => w p + C p j) p := best_iff.2 ⟨⟨p1, p2⟩, by rw [← hz.1.eq]; dsimp only at *; omega⟩
  have := hz.2 p b
  have := top p b
  omega

theorem suppress_spec (h : OldGood E bx c C pr J) (hC : Rising (bx c).ends C) (hlo : (bx c).p0 ≤ lo) (hl : lo ≤ hi) (hhi : hi ≤ (bx c).p1) (hu : (bx c).z0 ≤ u) (huv : u ≤ v) (hv : v ≤ (bx c).z1) :
    ∀ (n D : ℕ) {s : σ} {w : ℤ → ℤ}, D ≤ n → J s w → Excess (bx c) C w lo hi u v ((D : ℤ) - 1) →
      ∃ w', J (suppress E bx c lo hi u v (n + 1) s).val w' ∧ (∀ q, lo ≤ q → q ≤ hi → w' q = w q) ∧ Excess (bx c) C w' lo hi u v (-1) ∧ (suppress E bx c lo hi u v (n + 1) s).cost ≤ (D + 1) * (4 * pr + 1) := by
  intro n
  induction n with
  | zero =>
    intro D s w hD hs ex
    have hD : D = 0 := by omega
    subst hD
    obtain ⟨-, a1, a2, a3⟩ := ask_spec h hs (hlo.trans (hl.trans hhi)) hu (huv.trans hv)
    obtain ⟨-, b1, b2, b3⟩ := ask_spec h hs (hlo.trans (hl.trans hhi)) (hu.trans huv) hv
    have t : lo ≤ ((E.old c).ask s u).val.2.1 ∧ ((E.old c).ask s v).val.2.2 ≤ hi := by
      constructor
      · by_contra k
        obtain ⟨p', q1, q2, q3⟩ := ex u le_rfl huv _ a1.1.1.1 a1.1.1.2 (Or.inl (not_le.1 k))
        have := a1.1.2 p' (hlo.trans q1) (q2.trans hhi)
        dsimp only at *; omega
      · by_contra k
        obtain ⟨p', q1, q2, q3⟩ := ex v huv le_rfl _ b2.1.1.1 b2.1.1.2 (Or.inr (not_le.1 k))
        have := b2.1.2 p' (hlo.trans q1) (q2.trans hhi)
        dsimp only at *; omega
    unfold suppress
    simp only [val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, if_pos t]
    exact ⟨w, hs, fun _ _ _ => rfl, by simpa using ex, by omega⟩
  | succ n ih =>
    intro D s w hD hs ex
    obtain ⟨-, a1, a2, a3⟩ := ask_spec h hs (hlo.trans (hl.trans hhi)) hu (huv.trans hv)
    obtain ⟨-, b1, b2, b3⟩ := ask_spec h hs (hlo.trans (hl.trans hhi)) (hu.trans huv) hv
    unfold suppress
    simp only [val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    split_ifs with t
    · refine ⟨w, hs, fun _ _ _ => rfl, inside_strict hC hlo hhi hu hv a1 b2.2 t.1 t.2, ?_⟩
      have : 1 * (4 * pr + 1) ≤ (D + 1) * (4 * pr + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    · have D0 : D ≠ 0 := by
        rintro rfl
        refine t ⟨?_, ?_⟩
        · by_contra k
          obtain ⟨p', q1, q2, q3⟩ := ex u le_rfl huv _ a1.1.1.1 a1.1.1.2 (Or.inl (not_le.1 k))
          have := a1.1.2 p' (hlo.trans q1) (q2.trans hhi)
          dsimp only at *; push_cast at q3; omega
        · by_contra k
          obtain ⟨p', q1, q2, q3⟩ := ex v huv le_rfl _ b2.1.1.1 b2.1.1.2 (Or.inr (not_le.1 k))
          have := b2.1.2 p' (hlo.trans q1) (q2.trans hhi)
          dsimp only at *; push_cast at q3; omega
      obtain ⟨D, rfl⟩ := Nat.exists_eq_succ_of_ne_zero D0
      obtain ⟨w1, g1, g2, g3⟩ := shift_spec h hs false (bx c).p0 (lo - 1)
      obtain ⟨w2, g4, g5, g6⟩ := shift_spec h g1 false (hi + 1) (bx c).p1
      have inn : ∀ q, lo ≤ q → q ≤ hi → w2 q = w q := fun q q1 q2 => by
        rw [g5, g2, if_neg (by omega), if_neg (by omega)]; ring
      have ext : ∀ q, (bx c).p0 ≤ q → q ≤ (bx c).p1 → (q < lo ∨ hi < q) → w2 q = w q - 1 := fun q q1 q2 o => by
        rw [g5, g2]
        rcases o with o | o
        · rw [if_pos (by omega), if_neg (by omega)]; simp [Dual.sign]; ring
        · rw [if_neg (by omega), if_pos (by omega)]; simp [Dual.sign]; ring
      obtain ⟨w', f1, f2, f3, f4⟩ := ih D (by omega) g4 (by
        intro j j1 j2 p p1 p2 o
        obtain ⟨p', q1, q2, q3⟩ := ex j j1 j2 p p1 p2 o
        refine ⟨p', q1, q2, ?_⟩
        rw [ext p p1 p2 o, inn p' q1 q2]; push_cast at q3; omega)
      refine ⟨w', f1, fun q q1 q2 => (f2 q q1 q2).trans (inn q q1 q2), f3, ?_⟩
      have : (D.succ + 1) * (4 * pr + 1) = (D + 1) * (4 * pr + 1) + (4 * pr + 1) := by rw [Nat.succ_eq_add_one]; ring
      rw [this]; omega

/-! ### Bisection -/

theorem seek_spec {t : ℤ → Steps Bool} {κ : ℕ} : ∀ (n : ℕ) {lo hi : ℤ}, lo ≤ hi → hi - lo < 2 ^ n → (∀ i, lo ≤ i → i < hi → (t i).cost ≤ κ) →
    (∀ i j, lo ≤ i → i ≤ j → j < hi → (t i).val = true → (t j).val = true) →
    (lo ≤ (seek t n lo hi).val ∧ (seek t n lo hi).val ≤ hi) ∧ (∀ i, lo ≤ i → i < (seek t n lo hi).val → (t i).val = false) ∧ (∀ i, (seek t n lo hi).val ≤ i → i < hi → (t i).val = true) ∧
      (seek t n lo hi).cost ≤ n * (κ + 1) + 1
  | 0, lo, hi, hl, hn, hc, hm => by
    simp only [pow_zero] at hn
    have : hi = lo := by omega
    subst this
    refine ⟨⟨le_rfl, le_rfl⟩, fun i a b => ?_, fun i a b => ?_, by simp [seek]⟩ <;> simp only [seek, val_bind, val_pure] at * <;> omega
  | n + 1, lo, hi, hl, hn, hc, hm => by
    have pw : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
    unfold seek
    simp only [val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    have rw1 : (n + 1) * (κ + 1) = n * (κ + 1) + (κ + 1) := by ring
    split_ifs with k1 k2
    · exact ⟨⟨le_rfl, hl⟩, fun i a b => by omega, fun i a b => by omega, by omega⟩
    · have c1 := hc ((lo + hi) / 2) (by omega) (by omega)
      obtain ⟨a1, a2, a3, a4⟩ := seek_spec n (lo := lo) (hi := (lo + hi) / 2) (by omega) (by omega) (fun i a b => hc i a (by omega)) fun i j a b d => hm i j a b (by omega)
      refine ⟨⟨a1.1, by omega⟩, a2, fun i a b => ?_, by omega⟩
      by_cases q : i < (lo + hi) / 2
      · exact a3 i a q
      · exact hm _ i (by omega) (not_lt.1 q) b k2
    · have c1 := hc ((lo + hi) / 2) (by omega) (by omega)
      obtain ⟨a1, a2, a3, a4⟩ := seek_spec n (lo := (lo + hi) / 2 + 1) (hi := hi) (by omega) (by omega) (fun i a b => hc i (by omega) b) fun i j a b d => hm i j (by omega) b d
      refine ⟨⟨by omega, a1.2⟩, fun i a b => ?_, a3, by omega⟩
      by_cases q : (lo + hi) / 2 < i
      · exact a2 i (by omega) b
      · by_contra k
        exact k2 (hm i _ a (by omega) (by omega) (by simpa using k))

/-! ### Change of the name -/

/-- The weights `w`, with the scalar `off`, are `W_k` on `[lo, hi]`. -/
theorem handover_spec (h : OldGood E bx c C pr J) {L : ℕ} {i k off : ℤ} {Wi Wk : ℤ → ℤ} (hl : lo ≤ hi) (hhi : hi ≤ (bx c).p1) (hn : hi - lo ≤ 2 ^ L)
    (hi1 : ∀ p, lo ≤ p → p ≤ hi → (E.W c i p).val = Wi p ∧ (E.W c i p).cost ≤ pr) (hk1 : ∀ p, lo ≤ p → p ≤ hi → (E.W c k p).val = Wk p ∧ (E.W c k p).cost ≤ pr)
    (mono : Mono (fun p => Wi p - Wk p) lo hi) (hs : J s w) (hw : ∀ p, lo ≤ p → p ≤ hi → w p + off = Wk p) :
    let r := handover E bx L c i k lo hi (s, off)
    let e := ((Wi hi - Wk hi) - (Wi lo - Wk lo)).natAbs
    ∃ w', J r.val.1 w' ∧ (∀ p, lo ≤ p → p ≤ hi → w' p + r.val.2 = Wi p) ∧ (∀ p q, p ≤ (bx c).p1 → q ≤ (bx c).p1 → w' p - w' q ≤ w p - w q + e) ∧ r.cost ≤ 1 + 4 * pr + e * (L * (2 * pr + 2) + pr + 2) := by
  have rd : ∀ p, lo ≤ p → p ≤ hi → ((do let a ← E.W c i p; let b ← E.W c k p; return a - b : Steps ℤ)).val = Wi p - Wk p ∧ (do let a ← E.W c i p; let b ← E.W c k p; return a - b : Steps ℤ).cost ≤ 2 * pr := fun p p1 p2 => by
    obtain ⟨a1, a2⟩ := hi1 p p1 p2
    obtain ⟨b1, b2⟩ := hk1 p p1 p2
    simp only [val_bind, cost_bind, val_pure, cost_pure, a1, b1]
    exact ⟨trivial, by omega⟩
  obtain ⟨w', g1, g2, g3⟩ := slide_spec h (r := fun p => do let a ← E.W c i p; let b ← E.W c k p; return a - b) (f := fun p => Wi p - Wk p) L hl hn mono rd hs
  have v0 := rd lo le_rfl hl
  have v1 := rd hi hl le_rfl
  have eq : handover E bx L c i k lo hi (s, off) = ⟨((slide E bx c (fun p => do let a ← E.W c i p; let b ← E.W c k p; return a - b) (L + 1) lo hi (Wi lo - Wk lo) (Wi hi - Wk hi) s).val, off + (Wi lo - Wk lo)),
      (do let a ← E.W c i lo; let b ← E.W c k lo; return a - b : Steps ℤ).cost + ((do let a ← E.W c i hi; let b ← E.W c k hi; return a - b : Steps ℤ).cost + (slide E bx c (fun p => do let a ← E.W c i p; let b ← E.W c k p; return a - b) (L + 1) lo hi (Wi lo - Wk lo) (Wi hi - Wk hi) s).cost)⟩ := by
    rw [← v0.1, ← v1.1]; rfl
  dsimp only
  rw [eq]
  refine ⟨w', g1, fun p p1 p2 => ?_, fun p q hp hq => ?_, ?_⟩
  · dsimp only
    rw [g2 p (p2.trans hhi), if_neg (by omega), if_pos p2]
    have := hw p p1 p2
    omega
  · rw [g2 p hp, g2 q hq]
    have m : ∀ p, lo ≤ p → p ≤ hi → (Wi lo - Wk lo ≤ Wi p - Wk p ∧ Wi p - Wk p ≤ Wi hi - Wk hi) ∨ (Wi hi - Wk hi ≤ Wi p - Wk p ∧ Wi p - Wk p ≤ Wi lo - Wk lo) := fun p p1 p2 =>
      mono.imp (fun m => ⟨m lo p le_rfl p1 p2, m p hi p1 p2 le_rfl⟩) fun m => ⟨m p hi p1 p2 le_rfl, m lo p le_rfl p1 p2⟩
    have b : ∀ p, (0 ≤ (if p < lo then 0 else if p ≤ hi then Wi p - Wk p - (Wi lo - Wk lo) else Wi hi - Wk hi - (Wi lo - Wk lo)) ∧ (if p < lo then 0 else if p ≤ hi then Wi p - Wk p - (Wi lo - Wk lo) else Wi hi - Wk hi - (Wi lo - Wk lo)) ≤ Wi hi - Wk hi - (Wi lo - Wk lo)) ∨
        (Wi hi - Wk hi - (Wi lo - Wk lo) ≤ (if p < lo then 0 else if p ≤ hi then Wi p - Wk p - (Wi lo - Wk lo) else Wi hi - Wk hi - (Wi lo - Wk lo)) ∧ (if p < lo then 0 else if p ≤ hi then Wi p - Wk p - (Wi lo - Wk lo) else Wi hi - Wk hi - (Wi lo - Wk lo)) ≤ 0) := fun p => by
      split_ifs with a1 a2
      · omega
      · have := m p (by omega) a2; omega
      · omega
    have b1 := b p
    have b2 := b q
    generalize (if p < lo then 0 else if p ≤ hi then Wi p - Wk p - (Wi lo - Wk lo) else Wi hi - Wk hi - (Wi lo - Wk lo)) = X at *
    generalize (if q < lo then 0 else if q ≤ hi then Wi q - Wk q - (Wi lo - Wk lo) else Wi hi - Wk hi - (Wi lo - Wk lo)) = Y at *
    omega
  · dsimp only at *
    have := v0.2; have := v1.2
    have e1 : 2 * pr + 2 = 2 * pr + 2 := rfl
    omega

end RangeLIS.Curve.High
