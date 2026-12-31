import RangeLIS.PaperText.SweepLay

/-!
# Queries for places `l..r` in the array of the sweeps, and the costs of all operations in powers of `lg n`

`rangeW_spec` is the counterpart of `XGap.rangeG_cells`.  The constants are not optimised.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.XGap (Edit code decode cell readM vals_cell decode_codes)

variable {n : ℕ} {xs : List (Option ℤ)} {G : SwSt}

theorem rangeW_spec (h : SHolds n xs G) (l r : ℕ) : (rangeW G l r).val = none ∧ rangeLis xs l r = 0 ∨ ∃ u v, (rangeW G l r).val = some (u, v) ∧ u ≤ v ∧ v < sizeW n ∧
    rangeLis (cellsOf G) u v = rangeLis xs l r := by
  have hc := h.cnt
  have hl := h.len
  by_cases q : l ≤ r ∧ l < G.len
  · right
    obtain ⟨u, a, u1, u2, u3, u4⟩ := pos_spec h.inv h.fits (q := l + 1) (by omega) 0
    obtain ⟨v, b, v1, v2, v3, v4⟩ := pos_spec h.inv h.fits (q := min r (G.len - 1) + 1) (by omega) 0
    generalize hr : min r (G.len - 1) = r' at v1 v2 v4
    generalize hA : cells G.p G.p.h G.t = A at u2 u3 v2 v3
    have hrec := h.recs
    generalize hR : recs G.p.h G.t = R at u2 u4 v2 v4 hrec
    have vl := (List.getElem?_eq_some_iff.1 v3).1
    have e1 : vals (A.take (v + 1)) = R.take (r' + 1 + 1) := by
      rw [List.take_succ, v3, vals_app, v2, List.take_succ (l := R) (i := r' + 1), v4]; rfl
    have Rl : R.length = xs.length + 1 := by rw [hrec]; simp
    have huv : u ≤ v := by
      by_contra c
      have k : A.take u = A.take (v + 1) ++ (A.take u).drop (v + 1) := by
        conv_lhs => rw [← List.take_append_drop (v + 1) (A.take u)]
        rw [List.take_take, min_eq_left (by omega)]
      have k2 := congrArg (fun l => (vals l).length) k
      simp only [vals_app, List.length_append, e1, u2, List.length_take, Rl] at k2
      omega
    have e2 : vals ((A.take (v + 1)).drop u) = (R.take (r' + 1 + 1)).drop (l + 1) := by
      have k : A.take (v + 1) = A.take u ++ (A.take (v + 1)).drop u := by
        conv_lhs => rw [← List.take_append_drop u (A.take (v + 1))]
        rw [List.take_take, min_eq_left (by omega)]
      have k2 := congrArg vals k
      rw [vals_app, e1, u2] at k2
      have tl : (R.take (l + 1)).length = l + 1 := by rw [List.length_take]; omega
      rw [k2, List.drop_left' tl]
    refine ⟨u, v, ?_, huv, ?_, ?_⟩
    · simp only [rangeW, val_bind, if_pos q, hr, u1, v1, Nat.zero_add]; rfl
    · rw [← h.length_cells, cellsOf, List.length_map, hA]; exact vl
    · have e3 : seg (cellsOf G) u (v + 1) = ((A.take (v + 1)).drop u).map cell := by rw [cellsOf, hA, seg, ← List.map_take, ← List.map_drop]
      rw [rangeLis, rangeLis, e3, vals_cell, e2, hrec, List.take_succ_cons, List.drop_succ_cons, ← List.map_take, ← List.map_drop, decode_codes, seg]
      congr 3
      rcases Nat.lt_or_ge r xs.length with c | c
      · rw [show r' = r by omega]
      · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  · left
    refine ⟨by simp only [rangeW, val_bind, if_neg q]; rfl, ?_⟩
    rw [rangeLis, seg, List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]; rfl

/-! ### Costs -/

/-- The numbers in powers of `lg n`. -/
structure Small (Λ : ℕ) (p : Par) : Prop where
  l2 : 2 ≤ Λ
  h : p.h ≤ Λ
  k : p.k ≤ 8 * Λ
  P : p.P ≤ 3 * Λ
  r : p.r ≤ 129 * Λ ^ 2

theorem Nice.sml {l : ℕ} {p : Par} (N : Nice n l p) : Small (lg n) p := by
  have hl : l ≤ lg n := N.small _ (Nat.lt_pow_succ_log_self (by norm_num) (n + 2))
  have h2 := N.h2; have h3 := N.hl; have h4 := N.l2
  have hk : p.k ≤ 8 * lg n := by rw [N.k]; omega
  refine ⟨by omega, by omega, hk, by rw [N.P]; omega, ?_⟩
  rw [N.r]
  have : p.h * p.k ≤ lg n * (8 * lg n) := Nat.mul_le_mul (by omega) hk
  nlinarith [Nat.mul_le_mul h4 (Nat.le_refl l), Nat.mul_le_mul hl hl]

namespace Small
variable {Λ : ℕ} {p : Par} (s : Small Λ p)
include s

theorem Y : p.Y ≤ 15 * Λ := by have := s.l2; have := s.h; have := s.k; have := s.P; unfold Par.Y Par.K; omega
theorem Y2 : p.Y ^ 2 ≤ 225 * Λ ^ 2 := (Nat.pow_le_pow_left s.Y 2).trans (le_of_eq (by ring))
theorem up {a b : ℕ} (h : a ≤ b) : Λ ^ a ≤ Λ ^ b := Nat.pow_le_pow_right (by have := s.l2; omega) h
theorem M : p.M ≤ 2700 * Λ ^ 3 := by
  have h1 : 6 * p.h + 12 ≤ 12 * Λ := by have := s.l2; have := s.h; omega
  calc p.M ≤ 12 * Λ * (225 * Λ ^ 2) := Nat.mul_le_mul h1 s.Y2
    _ = _ := by ring
theorem W : p.W ≤ 910 * Λ ^ 4 := by
  have l2 := s.l2
  have h1 : 2 * p.P + 1 ≤ 7 * Λ := by have := s.P; omega
  have h2 : p.h * (p.r * (2 * p.P + 1)) ≤ Λ * (129 * Λ ^ 2 * (7 * Λ)) := Nat.mul_le_mul s.h (Nat.mul_le_mul s.r h1)
  have h3 : p.P + 1 ≤ 4 * Λ ^ 4 := by have := s.P; have := s.up (show 1 ≤ 4 by norm_num); rw [pow_one] at this; omega
  have e : Λ * (129 * Λ ^ 2 * (7 * Λ)) = 903 * Λ ^ 4 := by ring
  unfold Par.W; omega
theorem L : p.L ≤ 360000 * Λ ^ 5 := by
  have l2 := s.l2
  have h1 : p.M + 2 * p.P + 3 ≤ 2710 * Λ ^ 3 := by
    have := s.M; have := s.P; have := s.up (show 1 ≤ 3 by norm_num); rw [pow_one] at this; omega
  have h2 : p.r * (p.M + 2 * p.P + 3) ≤ 129 * Λ ^ 2 * (2710 * Λ ^ 3) := Nat.mul_le_mul s.r h1
  have e : 129 * Λ ^ 2 * (2710 * Λ ^ 3) = 349590 * Λ ^ 5 := by ring
  have := s.Y2; have := s.W; have := s.up (show 2 ≤ 5 by norm_num); have := s.up (show 4 ≤ 5 by norm_num)
  unfold Par.L; omega
theorem edit : (p.h + 1) * p.L + 1 ≤ 720001 * Λ ^ 6 := by
  have h1 : p.h + 1 ≤ 2 * Λ := by have := s.l2; have := s.h; omega
  have h2 : (p.h + 1) * p.L ≤ 2 * Λ * (360000 * Λ ^ 5) := Nat.mul_le_mul h1 s.L
  have e : 2 * Λ * (360000 * Λ ^ 5) = 720000 * Λ ^ 6 := by ring
  have : 1 ≤ Λ ^ 6 := Nat.one_le_pow _ _ (by have := s.l2; omega)
  omega
theorem down : (p.h + 1) * (3 * p.Y ^ 2) ≤ 1350 * Λ ^ 3 := by
  have h1 : p.h + 1 ≤ 2 * Λ := by have := s.l2; have := s.h; omega
  calc _ ≤ 2 * Λ * (3 * (225 * Λ ^ 2)) := Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ s.Y2)
    _ = _ := by ring
end Small

theorem SHolds.small (h : SHolds n xs G) : Small (lg n) G.p := by obtain ⟨l, N⟩ := h.nice; exact N.sml

/-- **Every single operation** takes `O(lg⁶ n)` steps and makes `O(lg⁴ n)` assignments. -/
theorem editW_cost (h : SHolds n xs G) (e : Edit) : (editW G e).cost ≤ 720001 * lg n ^ 6 ∧ (editW G e).val.2.length ≤ 910 * lg n ^ 4 := by
  obtain ⟨z, a1, a2, a3, a4⟩ := h.sizes
  have s := h.small
  have hc := h.cnt
  have hle := h.le
  have hlen := h.len
  have hn := h.cap
  have e1 := s.edit
  have e2 := s.down
  have e3 := s.W
  have e4 := s.up (show 3 ≤ 6 by norm_num)
  have e5 : 1 ≤ lg n ^ 6 := Nat.one_le_pow _ _ (by have := s.l2; omega)
  have e6 : G.p.P ≤ G.p.W := by unfold Par.W; omega
  have no : ∀ G' : SwSt, (0 : ℕ) + 1 ≤ 720001 * lg n ^ 6 ∧ ([] : Moves).length ≤ 910 * lg n ^ 4 := fun _ => ⟨by omega, Nat.zero_le _⟩
  have sb : ∀ (o : Option ℤ) (i : ℕ), i < G.len → (sub G.p o G.p.h G.t (i + 1) 0).cost + 1 ≤ 720001 * lg n ^ 6 ∧ (sub G.p o G.p.h G.t (i + 1) 0).val.2.2.length ≤ 910 * lg n ^ 4 := fun o i hi => by
    obtain ⟨-, b, c⟩ := sub_cost o le_rfl h.fits (q := i + 1) (by omega) 0
    exact ⟨by omega, by omega⟩
  cases e with
  | ins i c =>
    simp only [editW, val_bind, cost_bind, cost_tick]
    split_ifs with q
    · obtain ⟨i1, i2⟩ := ins_cost z a3 a4 (code c) le_rfl (o := none) (q := i) h.inv (fun _ _ h => by cases h) (by omega) (by omega) 0
      have hW : G.p.W = G.p.h * (G.p.r * (2 * G.p.P + 1)) + G.p.P + 1 := rfl
      simp only [Option.isSome_none] at i1 i2
      exact ⟨by simp only [cost_bind, cost_pure]; omega, by simp only [val_bind, val_pure]; omega⟩
    · exact ⟨by simp only [cost_pure]; omega, Nat.zero_le _⟩
  | del i =>
    simp only [editW, val_bind, cost_bind, cost_tick]
    split_ifs with q
    · obtain ⟨b, c⟩ := sb none i q
      exact ⟨by simp only [cost_bind, cost_pure]; omega, c⟩
    · exact ⟨by simp only [cost_pure]; omega, Nat.zero_le _⟩
  | set i c =>
    simp only [editW, val_bind, cost_bind, cost_tick]
    split_ifs with q
    · obtain ⟨b, c⟩ := sb (some (code c)) i q
      exact ⟨by simp only [cost_bind, cost_pure]; omega, c⟩
    · exact ⟨by simp only [cost_pure]; omega, Nat.zero_le _⟩

theorem rangeW_cost (h : SHolds n xs G) (l r : ℕ) : (rangeW G l r).cost ≤ 2701 * lg n ^ 3 := by
  have s := h.small
  have e2 := s.down
  have e5 : 1 ≤ lg n ^ 3 := Nat.one_le_pow _ _ (by have := s.l2; omega)
  simp only [rangeW, cost_bind, cost_tick]
  split_ifs
  · have a := pos_cost (q := l + 1) le_rfl h.fits 0
    have b := pos_cost (q := min r (G.len - 1) + 1) le_rfl h.fits 0
    simp only [cost_bind, cost_pure]; omega
  · simp only [cost_pure]; omega

end RangeLIS.PaperText.Sweep
