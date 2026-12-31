import RangeLIS.Curve.TEndTurn
import RangeLIS.Curve.TLists

/-!
# T3: one layer at any date of the life, from the solver of either endpoint

**Paper:** `lem:endpoints`.

`AtGood`: the contract of `atT`; `at_good`: its proof.  The date `v` of the solver and the date `s` of the answer enter only through the two pairs of matrices `(A, C)` and `(A', C')`: the same statement goes forward from a birth and "works backwards when `v` is the retirement".
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (Price lg)

variable {L : Fixed} {ht : ℤ → ℤ} {x₀ x₁ z₀ z₁ : ℤ} {A C A' C' : Mat} {κ n φ φ' ρ ρ' : ℕ} {QA QC : Screen}

/-- The answer for the pair `(x, j)` in one layer: `none` if no pivot is eligible, otherwise the maximum over the eligible pivots and its first place. -/
def First (ht : ℤ → ℤ) (p₀ p₁ : ℤ) (A C : Mat) (q : ℤ × ℤ) : Option (ℤ × ℤ) → Prop
  | none => ∀ p, p₀ ≤ p → p ≤ p₁ → ¬ (q.1 ≤ ht p ∧ ht p ≤ q.2)
  | some a => (p₀ ≤ a.2 ∧ a.2 ≤ p₁ ∧ q.1 ≤ ht a.2 ∧ ht a.2 ≤ q.2) ∧ a.1 = A q.1 a.2 + C a.2 q.2 ∧
      (∀ p, p₀ ≤ p → p ≤ p₁ → q.1 ≤ ht p → ht p ≤ q.2 → A q.1 p + C p q.2 ≤ a.1) ∧ ∀ p, p₀ ≤ p → p < a.2 → q.1 ≤ ht p → ht p ≤ q.2 → A q.1 p + C p q.2 < a.1

/-- **The contract of T3 for one layer.**  From the restricted solver at `v` (matrices `A, C`) and the screens of the changes to the date `s` (matrices `A', C'`), an ordered list of pairs gets its values and first contacts at `s`, for one ordered call of each screen per depth: "a raw screen of price (10) … and an ordered point operation at the same price giving values and first contacts". -/
def AtGood (P : Price) : Prop :=
  ∀ {L : Fixed} {ht : ℤ → ℤ} {x₀ x₁ z₀ z₁ : ℤ} {A C A' C' : Mat} {κ n φ φ' ρ ρ' : ℕ} {QA QC : Screen}, L.Good ht x₀ x₁ z₀ z₁ A C κ n →
    QA.Good (L.shapeA x₀ x₁) (fun x p => A' x p - A x p) κ φ ρ → QC.Good (L.shapeC ht z₀ z₁) (fun p j => C' p j - C p j) κ φ' ρ' → Rising (L.shapeA x₀ x₁) A' → Rising (L.shapeC ht z₀ z₁) C' →
    ∀ xs : List (ℤ × ℤ), (∀ q ∈ xs, x₀ ≤ q.1 ∧ q.1 ≤ x₁ ∧ z₀ ≤ q.2 ∧ q.2 ≤ z₁) → OrderedPts xs → xs.length ≤ n →
      let r := atT L QA QC xs
      List.Forall₂ (First ht L.p₀ L.p₁ A' C') xs r.val ∧ r.cost ≤ P.unit n κ * (xs.length + φ + φ' + ρ + ρ' + 1)

theorem solve_step (hL : L.Good ht x₀ x₁ z₀ z₁ A C κ n) (hA : QA.Good (L.shapeA x₀ x₁) (fun x p => A' x p - A x p) κ φ ρ) (hC : QC.Good (L.shapeC ht z₀ z₁) (fun p j => C' p j - C p j) κ φ' ρ')
    (rA : Rising (L.shapeA x₀ x₁) A') (rC : Rising (L.shapeC ht z₀ z₁) C') {m d : ℕ} {B : List Batch} (hB : SolveInv L x₀ x₁ z₀ z₁ A' C' m (d + 1) B) : let R := solveRoundT L QA QC B
    List.Forall₂ (Fits (Batch.Ans A' C') solveGlue) B R.val ∧ SolveInv L x₀ x₁ z₀ z₁ A' C' m d (kids R.val) ∧ R.cost ≤ 75 * (κ + 1) * lg n * (m + φ + φ' + ρ + ρ' + 1) + 18 * m + 9 ∧ R.val.length ≤ 2 * m + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hB
  obtain ⟨a1, a2⟩ := midsT_spec B
  obtain ⟨b1, b2⟩ := mids_ok (fun b hb => (h1 b hb).1) h2
  obtain ⟨c1, c2⟩ := bidsT_spec hL hA hC b1 b2
  obtain ⟨d1, d2⟩ := roundTurn_spec hL rA rC B _ (fun b hb => (h1 b hb).1) c1
  have hl := mids_length B
  have e : 75 * (κ + 1) * lg n * ((B.filterMap Batch.mid).length + φ + φ' + ρ + ρ' + 1) ≤ 75 * (κ + 1) * lg n * (m + φ + φ' + ρ + ρ' + 1) := Nat.mul_le_mul_left _ (by omega)
  have v : (solveRoundT L QA QC B).val = (roundTurnT B (bidsT L QA QC (B.filterMap Batch.mid)).val).val := by simp only [solveRoundT, val_bind, a1]
  have k : (solveRoundT L QA QC B).cost = (midsT B).cost + (bidsT L QA QC (B.filterMap Batch.mid)).cost + (roundTurnT B (bidsT L QA QC (B.filterMap Batch.mid)).val).cost := by
    simp only [solveRoundT, cost_bind, val_bind, a1]; ring
  intro R
  rw [v, k]
  exact ⟨d1.imp fun _ _ h => h.1, solve_kids ⟨h1, h2, h3, h4⟩ d1, by omega, by rw [← d1.length_eq]; exact h4⟩

/-- **All pairs with an eligible pivot.** -/
theorem solveT_spec (hL : L.Good ht x₀ x₁ z₀ z₁ A C κ n) (hA : QA.Good (L.shapeA x₀ x₁) (fun x p => A' x p - A x p) κ φ ρ) (hC : QC.Good (L.shapeC ht z₀ z₁) (fun p j => C' p j - C p j) κ φ' ρ')
    (rA : Rising (L.shapeA x₀ x₁) A') (rC : Rising (L.shapeC ht z₀ z₁) C') {qs : List Bid} (h1 : ∀ q ∈ qs, q.Full L x₀ x₁ z₀ z₁) (h2 : qs.Pairwise Bid.Le) (hn : qs.length ≤ n) : let r := solveT L QA QC qs
    List.Forall₂ (Bid.Won A' C') qs r.val ∧ r.cost ≤ 310 * ((κ + 1) * lg n * lg n * (qs.length + φ + φ' + ρ + ρ' + 1)) := by
  set m := qs.length with hm
  have hinv : SolveInv L x₀ x₁ z₀ z₁ A' C' m (Nat.log 2 m + 2) [⟨qs, L.p₀, L.p₁⟩] := by
    refine ⟨fun b hb => ?_, List.pairwise_singleton _ _, by simp [hm], by simp⟩
    rw [List.mem_singleton] at hb; subst hb
    refine ⟨⟨h1, fun q hq a ha => ?_, h2⟩, ?_⟩
    · have h3 := (h1 q hq).el
      have := (hL.lo q.x h3.x.1 h3.x.2).1.1; have := (hL.hi q.j h3.j.1 h3.j.2).1.2; have := h3.l; have := h3.r; have := ha.1
      dsimp only; omega
    · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) m
      have e : 2 ^ (Nat.log 2 m + 2) = 2 * 2 ^ (Nat.log 2 m).succ := by rw [Nat.succ_eq_add_one]; ring
      dsimp only; omega
  have key := batch_price (Ok := Batch.Ans A' C') (glue := solveGlue) (Inv := SolveInv L x₀ x₁ z₀ z₁ A' C' m) (C := 75 * (κ + 1) * lg n * (m + φ + φ' + ρ + ρ' + 1) + 18 * m + 9) (N := 2 * m + 1) (J := 5 * m + 3)
    (fun B hB => by
      cases B with
      | nil => rfl
      | cons b B => have := (hB.1 b List.mem_cons_self).2; rw [pow_zero] at this; omega)
    (fun d B _ hB => by
      obtain ⟨k1, k2, k3, k4⟩ := solve_step hL hA hC rA rC hB
      exact ⟨k1, k2, k3, k4, fun M hM => (solve_join _ M).trans (by have := ans_sum hM; have := k2.2.2.1; omega)⟩) _ _ hinv
  obtain ⟨k1, k2⟩ := key
  intro r
  have hv : r.val = (batchT (solveRoundT L QA QC) solveGlue (Nat.log 2 m + 2) [⟨qs, L.p₀, L.p₁⟩]).val.headD [] := by simp only [r, solveT, val_bind, val_lenL, val_pure, hm]
  have hc : r.cost = m + 1 + (batchT (solveRoundT L QA QC) solveGlue (Nat.log 2 m + 2) [⟨qs, L.p₀, L.p₁⟩]).cost := by simp only [r, solveT, cost_bind, val_lenL, cost_lenL, cost_pure, hm]; ring
  rw [hv, hc]
  refine ⟨?_, ?_⟩
  · generalize (batchT (solveRoundT L QA QC) solveGlue (Nat.log 2 m + 2) [⟨qs, L.p₀, L.p₁⟩]).val = Z at k1
    cases k1 with
    | cons h _ => exact h
  · have hz1 := lg_one_le n
    have hz : Nat.log 2 m + 2 ≤ 3 * lg n := by
      have : Nat.log 2 m ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
      unfold lg at hz1 ⊢; omega
    set S := m + φ + φ' + ρ + ρ' + 1 with hS
    have a1 : 1 * S ≤ (κ + 1) * lg n * S := Nat.mul_le_mul_right _ (Nat.mul_pos (by omega) hz1)
    have a2 : 75 * (κ + 1) * lg n * S = 75 * ((κ + 1) * lg n * S) := by ring
    have a3 : 75 * (κ + 1) * lg n * S + 18 * m + 9 + (2 * m + 1) + (5 * m + 3) + 2 ≤ 100 * ((κ + 1) * lg n * S) := by omega
    have a4 := Nat.mul_le_mul hz a3
    have a5 : 3 * lg n * (100 * ((κ + 1) * lg n * S)) = 300 * ((κ + 1) * lg n * lg n * S) := by ring
    have a6 : (κ + 1) * lg n * S * 1 ≤ (κ + 1) * lg n * S * lg n := Nat.mul_le_mul_left _ hz1
    have a7 : (κ + 1) * lg n * S * lg n = (κ + 1) * lg n * lg n * S := by ring
    omega

theorem backT_spec {Ok : Bid → ℤ × ℤ → Prop} : ∀ (K : List Bid) (M : List (ℤ × ℤ)), List.Forall₂ Ok (K.filter fun a => decide (a.l ≤ a.r)) M → let r := backT K M
    List.Forall₂ (fun a o => (a.l ≤ a.r → ∃ c, o = some c ∧ Ok a c) ∧ (¬ a.l ≤ a.r → o = none)) K r.val ∧ r.cost ≤ K.length + 1
  | [], _, _ => by simp [backT]
  | a :: K, M, h => by
    by_cases ha : a.l ≤ a.r
    · rw [List.filter_cons_of_pos (by simpa using ha)] at h
      cases h with
      | @cons _ c _ M hc hM =>
        obtain ⟨h1, h2⟩ := backT_spec K M hM
        simp only [backT, if_pos ha, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
        exact ⟨.cons ⟨fun _ => ⟨c, rfl, hc⟩, fun h => absurd ha h⟩ h1, by omega⟩
    · rw [List.filter_cons_of_neg (by simpa using ha)] at h
      obtain ⟨h1, h2⟩ := backT_spec K M h
      simp only [backT, if_neg ha, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
      exact ⟨.cons ⟨fun h => absurd h ha, fun _ => rfl⟩ h1, by omega⟩

/-- **T3, one layer.** -/
theorem at_good : AtGood ⟨330, 2⟩ := by
  intro L ht x₀ x₁ z₀ z₁ A C A' C' κ n φ φ' ρ ρ' QA QC hL hA hC rA rC xs hx ho hn r
  set K : List Bid := xs.map fun q => ⟨q.1, q.2, (L.lo q.1).val, (L.hi q.2).val⟩ with hK
  set E := K.filter fun a : Bid => decide (a.l ≤ a.r) with hE
  have hEl : E.length ≤ xs.length := (List.length_filter_le _ _).trans (by rw [hK, List.length_map])
  have hf : ∀ q ∈ E, q.Full L x₀ x₁ z₀ z₁ := by
    intro q hq
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h1
    have := hx p hp
    exact ⟨⟨⟨this.1, this.2.1⟩, this.2.2, le_rfl, le_rfl, by simpa using h2⟩, rfl, rfl⟩
  have hs : E.Pairwise Bid.Le := (List.pairwise_map.2 (ho.imp fun h => h)).filter _
  obtain ⟨h1, h2⟩ := solveT_spec hL hA hC rA rC hf hs (hEl.trans hn)
  obtain ⟨b1, b2⟩ := backT_spec K _ h1
  have tv : (traverseL (fun q : ℤ × ℤ => (do let l ← L.lo q.1; let r ← L.hi q.2; return (⟨q.1, q.2, l, r⟩ : Bid) : Steps Bid)) xs).val = K := by rw [val_traverseL]; rfl
  have tc := cost_traverseL_le (fun q : ℤ × ℤ => (do let l ← L.lo q.1; let r ← L.hi q.2; return (⟨q.1, q.2, l, r⟩ : Bid) : Steps Bid)) xs (2 * κ) (fun q hq => by
    have := (hL.lo q.1 (hx q hq).1 (hx q hq).2.1).2.2; have := (hL.hi q.2 (hx q hq).2.2.1 (hx q hq).2.2.2).2.2
    simp only [cost_bind, cost_pure]; omega)
  have hv : r.val = (backT K (solveT L QA QC E).val).val := by simp only [r, atT, val_bind, tv, val_filterL, hE]
  have hc : r.cost = (traverseL (fun q : ℤ × ℤ => (do let l ← L.lo q.1; let r ← L.hi q.2; return (⟨q.1, q.2, l, r⟩ : Bid) : Steps Bid)) xs).cost + (K.length + 1) + (solveT L QA QC E).cost + (backT K (solveT L QA QC E).val).cost := by
    simp only [r, atT, cost_bind, tv, val_filterL, cost_filterL, hE]; ring
  have hKl : K.length = xs.length := by rw [hK, List.length_map]
  rw [hv, hc]
  refine ⟨?_, ?_⟩
  · rw [hK, forall₂_map_same] at b1
    refine (forall₂_left b1).imp fun q o h => ?_
    obtain ⟨hq, h3, h4⟩ := h
    obtain ⟨l1, l2, _⟩ := hL.lo q.1 (hx q hq).1 (hx q hq).2.1
    obtain ⟨r1, r2, _⟩ := hL.hi q.2 (hx q hq).2.2.1 (hx q hq).2.2.2
    dsimp only at h3 h4
    by_cases hle : (L.lo q.1).val ≤ (L.hi q.2).val
    · obtain ⟨c, rfl, k1, k2, k3, k4⟩ := h3 hle
      dsimp only at k1 k3 k4
      refine ⟨⟨by omega, by omega, (l2 c.2 (by omega) (by omega)).2 k1.1, (r2 c.2 (by omega) (by omega)).2 k1.2⟩, k2, fun p p1 p2 p3 p4 => k3 p ((l2 p p1 p2).1 p3) ((r2 p p1 p2).1 p4), fun p p1 p2 p3 p4 => ?_⟩
      exact k4 p ((l2 p p1 (by omega)).1 p3) p2
    · rw [h4 hle]
      intro p p1 p2 h
      exact hle (((l2 p p1 p2).1 h.1).trans ((r2 p p1 p2).1 h.2))
  · have hz := lg_one_le n
    set S := xs.length + φ + φ' + ρ + ρ' + 1 with hS
    have a1 : (κ + 1) * lg n * lg n * (E.length + φ + φ' + ρ + ρ' + 1) ≤ (κ + 1) * lg n * lg n * S := Nat.mul_le_mul_left _ (by omega)
    have a2 : (⟨330, 2⟩ : Price).unit n κ * S = 330 * ((κ + 1) * lg n * lg n * S) := by unfold Price.unit; ring
    have a3 : (κ + 1) * S ≤ (κ + 1) * lg n * lg n * S := by
      have : (κ + 1) * 1 * 1 ≤ (κ + 1) * lg n * lg n := Nat.mul_le_mul (Nat.mul_le_mul_left _ hz) hz
      rw [mul_one, mul_one] at this; exact Nat.mul_le_mul_right _ this
    have a4 : (κ + 1) * S = κ * S + S := by ring
    have a5 : κ * xs.length ≤ κ * S := Nat.mul_le_mul_left _ (by omega)
    rw [a2]
    have a7 : (2 * κ + 1) * xs.length = 2 * (κ * xs.length) + xs.length := by ring
    omega

end RangeLIS.Curve
