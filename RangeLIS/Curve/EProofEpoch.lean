import RangeLIS.Curve.EOuterDefs

/-!
# E1: the price of an epoch and of a run

**Paper:** `lem:query`, `lem:assignments`.

* **`epoch_price`**: (33) for the root group, from the claims of D1 and `height_step`.
* `split_epochs`: the steps up to the date `N`, epoch by epoch.  **`run_price`**: "Later epoch setups cost `≲ S` amortized per event since `S E ≥ n`".
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Rates.Proved

theorem epoch_price {e : Epoch} {n S E J Ep q K : ℕ} (h : e.Claims n S E J Ep q K) {t : ℕ} (ht : t ≤ E) :
    e.build + ∑ i ∈ Finset.range t, e.event i ≤ 40 * (K + 1) ^ 4 * (n + S + S * t) := by
  obtain ⟨w, hw⟩ := h.good
  obtain ⟨Qs, hr, hQ⟩ := h.ruled
  obtain ⟨δ, ρ, U, M, ⟨d1, d2, d3, d4⟩, hi⟩ := h.inner
  refine (h.paid t ht).trans ((height_step hw hr h.prices hi t).trans ?_)
  have hS := hr.pos.1
  have hl := h.levels
  have hR := h.start
  unfold rate
  generalize e.G.levels = k at *
  generalize (e.recs 0).card = r at *
  -- `S² / Q_s ≤ K S`
  have h1 : S ^ 2 / Qs ≤ K * S := by
    refine Nat.div_le_of_le_mul ?_
    calc S ^ 2 = S * S := by ring
      _ ≤ S * (K * Qs) := Nat.mul_le_mul_left _ hQ
      _ = _ := by ring
  have h2 : 8 * K * k * (r + S) ≤ 8 * K * K * (n + S) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) (by omega)
  have h3 : 8 * K * k ^ 2 * (S + S ^ 2 / Qs + 1) ≤ 8 * K * K ^ 2 * ((K + 2) * S) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)) (by nlinarith)
  have h4 : k * (δ + 2 * ρ + M * U) ≤ K * ((3 * K + K * K) * S) := by
    refine Nat.mul_le_mul hl ?_
    have := Nat.mul_le_mul d4 d3
    nlinarith
  have h5 : 8 * K * K ≤ 40 * (K + 1) ^ 4 := by nlinarith [Nat.zero_le (K ^ 3), Nat.zero_le (K ^ 4)]
  have h6 : 8 * K * K ^ 2 * (K + 2) + K * (3 * K + K * K) ≤ 40 * (K + 1) ^ 4 := by nlinarith [Nat.zero_le (K ^ 3), Nat.zero_le (K ^ 4), Nat.zero_le (K ^ 2)]
  calc _ ≤ 8 * K * K * (n + S) + (8 * K * K ^ 2 * ((K + 2) * S) + K * ((3 * K + K * K) * S)) * t := Nat.add_le_add h2 (Nat.mul_le_mul_right _ (Nat.add_le_add h3 h4))
    _ = 8 * K * K * (n + S) + (8 * K * K ^ 2 * (K + 2) + K * (3 * K + K * K)) * (S * t) := by ring
    _ ≤ 40 * (K + 1) ^ 4 * (n + S) + 40 * (K + 1) ^ 4 * (S * t) := Nat.add_le_add (Nat.mul_le_mul_right _ h5) (Nat.mul_le_mul_right _ h6)
    _ = _ := by ring

/-- The first build and all steps up to the date `N`, epoch by epoch. -/
theorem split_epochs (A : Run) (hE : 1 ≤ A.E) (N : ℕ) : (A.epoch 0).build + A.work N =
    ∑ k ∈ Finset.range (N / A.E), ((A.epoch k).build + ∑ i ∈ Finset.range A.E, (A.epoch k).event i) + ((A.epoch (N / A.E)).build + ∑ i ∈ Finset.range (N % A.E), (A.epoch (N / A.E)).event i) := by
  unfold Run.work
  generalize A.E = D at *
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := Nat.div_add_mod N D
    have h2 := Nat.mod_lt N hE
    rw [Finset.sum_range_succ]
    by_cases c : N % D + 1 = D
    · have e : N + 1 = D * (N / D + 1) := by rw [Nat.mul_succ]; omega
      have e1 : (N + 1) / D = N / D + 1 := by conv_lhs => rw [e]
                                              exact Nat.mul_div_cancel_left _ hE
      have e2 : (N + 1) % D = 0 := by rw [e]; exact Nat.mul_mod_right _ _
      rw [e1, e2, Finset.sum_range_succ, Finset.sum_range_succ (n := N / D), Finset.sum_range_zero]
      have e3 : ∑ i ∈ Finset.range D, (A.epoch (N / D)).event i = ∑ i ∈ Finset.range (N % D), (A.epoch (N / D)).event i + (A.epoch (N / D)).event (N % D) := by
        rw [← Finset.sum_range_succ, c]
      rw [e3]; omega
    · have e : N + 1 = (N % D + 1) + D * (N / D) := by omega
      have e1 : (N + 1) / D = N / D := by
        conv_lhs => rw [e]
        rw [Nat.add_mul_div_left _ _ hE, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have e2 : (N + 1) % D = N % D + 1 := by
        conv_lhs => rw [e]
        rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
      rw [e1, e2, Finset.sum_range_succ (n := N % D)]; omega

theorem run_price {A : Run} {n S J Ep q K c : ℕ} (h : A.Claims n S J Ep q K) (hE : 1 ≤ A.E) (hn : n ≤ c * (S * A.E)) (m : ℕ) :
    (A.epoch 0).build + A.assign m ≤ 100 * (c + 1) * (K + 1) ^ 5 * (n + S + S * m) := by
  obtain ⟨Qs, hr, -⟩ := (h.epochs 0).ruled
  have hS := hr.pos.1
  obtain ⟨f1, f2⟩ := h.file m
  have e : (A.epoch 0).build + A.assign m = ∑ i ∈ Finset.range m, A.file i + ((A.epoch 0).build + A.work (A.date m)) := by unfold Run.assign; ring
  rw [e, split_epochs A hE]
  generalize A.date m = N at *
  -- all epochs together: `(N/E + 1)(n + S) + S N`
  have g1 : ∑ k ∈ Finset.range (N / A.E), ((A.epoch k).build + ∑ i ∈ Finset.range A.E, (A.epoch k).event i) ≤ N / A.E * (40 * (K + 1) ^ 4 * (n + S + S * A.E)) := by
    refine (Finset.sum_le_sum fun k _ => epoch_price (h.epochs k) le_rfl).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have g2 := epoch_price (h.epochs (N / A.E)) (Nat.mod_lt N hE).le
  have h1 := Nat.div_add_mod N A.E
  generalize N % A.E = r at *
  generalize N / A.E = d at *
  generalize A.E = E at *
  have h2 : d * (n + S + S * E) + (n + S + S * r) ≤ n + S + (c + 2) * (S * N) := by
    have a1 : d * n ≤ c * (S * (E * d)) := (Nat.mul_le_mul_left _ hn).trans_eq (by ring)
    have a2 : d * S ≤ S * (E * d) := by calc d * S = S * d := Nat.mul_comm _ _
                                            _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hE)
    have a3 : S * (E * d) ≤ S * N := Nat.mul_le_mul_left _ (by omega)
    have a4 : c * (S * (E * d)) ≤ c * (S * N) := Nat.mul_le_mul_left _ a3
    calc _ = d * n + d * S + S * (E * d + r) + (n + S) := by ring
      _ ≤ c * (S * N) + S * N + S * N + (n + S) := by rw [h1]; omega
      _ = _ := by ring
  have h3 : n + S + (c + 2) * (S * N) ≤ n + S + (c + 2) * (K * (S * m)) := by
    have : S * N ≤ K * (S * m) := (Nat.mul_le_mul_left _ f2).trans_eq (by ring)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _
  have h4 : K * m ≤ K * (S * m) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hS)
  have p1 : 1 ≤ (K + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  calc _ ≤ K * (S * m) + (d * (40 * (K + 1) ^ 4 * (n + S + S * E)) + 40 * (K + 1) ^ 4 * (n + S + S * r)) := by omega
    _ = K * (S * m) + 40 * (K + 1) ^ 4 * (d * (n + S + S * E) + (n + S + S * r)) := by ring
    _ ≤ K * (S * m) + 40 * (K + 1) ^ 4 * (n + S + (c + 2) * (K * (S * m))) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (h2.trans h3)) _
    _ ≤ (K + 1) ^ 4 * (K * (S * m)) + 40 * (K + 1) ^ 4 * (n + S + (c + 2) * (K * (S * m))) := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ p1) _
    _ = 40 * (K + 1) ^ 4 * (n + S) + (40 * (c + 2) + 1) * ((K + 1) ^ 4 * K) * (S * m) := by ring
    _ ≤ 100 * (c + 1) * (K + 1) ^ 5 * (n + S) + 100 * (c + 1) * (K + 1) ^ 5 * (S * m) := by
        refine Nat.add_le_add (Nat.mul_le_mul_right _ ?_) (Nat.mul_le_mul_right _ ?_)
        · calc 40 * (K + 1) ^ 4 ≤ 100 * (c + 1) * (K + 1) ^ 4 := Nat.mul_le_mul_right _ (by omega)
            _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
        · rw [pow_succ (K + 1) 4]; exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

end RangeLIS.Curve.Rates.Proved
