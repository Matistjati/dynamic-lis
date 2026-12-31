import RangeLIS.Short.GroupInt

/-!
# Short proof: lem:group-intervals, in the form of the contract

**Paper:** `lem:group-intervals`: "`ΔF^f_i` is found on all these intervals by runs, at most `ℓ + 6k` in total, in `≲ ℓ + ν + k + Σ (C_c + P_c)` time."

`intN_le`: the time with all numbers is `≤ 200000 L² ω⁸ (G + 1)` times the sum.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (batchT batch_ok batch_cost tot mergeT mergeT_spec splits_one Runs runs_length vary full feas_full Ordered Screen Piece Box Turn Fits kids own cutLow cutHigh kids_length kids_pairwise mem_kids own_le_length splits_append)
open RangeLIS.Curve.High (sumL sumL_cons)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Short.Pass

/-- The factor of `intN`. -/
def intM (n ω k : ℕ) : ℕ := L n * L n * ω ^ 8 * (bigG (2 * (L n + L k)) ω + 1)

theorem intN_le {n ω κ cφ cρ k kf l ν : ℕ} (hω : 1 ≤ ω) (hκ : 1 ≤ κ) : intN n ω κ cφ cρ k kf l ν ≤ 200000 * (intM n ω k * groupN κ cφ cρ (l + ν) k kf) := by
  have l1 : 1 ≤ L n := le_trans (by norm_num) (Curve.Text.six_le n)
  set G := groupN κ cφ cρ (l + ν) k kf with hG
  set B := bigG (2 * (L n + L k)) ω with hB
  set U := 1 + (l + ν) + k + cφ * kf with hU
  have UG : U ≤ G := by
    rw [hG]; unfold groupN
    exact (Nat.le_mul_of_pos_left U hκ).trans (Nat.le_add_right _ _)
  have w3 : 1 ≤ ω ^ 3 := Nat.one_le_pow _ _ hω
  have grow : ∀ l' c, l' ≤ (l + ν) + c * U → groupN κ cφ cρ l' k kf ≤ (1 + c) * G := fun l' c h => by
    have a : 1 + l' + k + cφ * kf ≤ (1 + c) * U := by rw [Nat.add_mul]; omega
    calc groupN κ cφ cρ l' k kf = κ * (1 + l' + k + cφ * kf) + cρ * kf := rfl
      _ ≤ κ * ((1 + c) * U) + (1 + c) * (cρ * kf) := Nat.add_le_add (Nat.mul_le_mul_left _ a) (Nat.le_mul_of_pos_left _ (by omega))
      _ = (1 + c) * (κ * U + cρ * kf) := by ring
      _ = _ := rfl
  -- the intervals of one depth
  set N := manyB ω cφ k kf l ν with hN
  have rU : refN ω cφ k kf ≤ 120 * (ω ^ 3 * U) := by
    unfold refN; rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have U3 : U ≤ ω ^ 3 * U := Nat.le_mul_of_pos_left _ w3
  have N1 : N ≤ 242 * (ω ^ 3 * U) := by
    have : N = l + 2 * (ν + refN ω cφ k kf) := rfl
    omega
  have g1 : groupN κ cφ cρ N k kf ≤ 486 * (ω ^ 3 * G) := by
    refine (grow N (242 * ω ^ 3) (by rw [Nat.mul_assoc]; omega)).trans ?_
    calc (1 + 242 * ω ^ 3) * G ≤ (486 * ω ^ 3) * G := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have g2 : groupN κ cφ cρ (2 * N + ν) k kf ≤ 486 * (ω ^ 3 * G) := by
    refine (grow _ (485 * ω ^ 3) (by rw [Nat.mul_assoc]; omega)).trans ?_
    calc (1 + 485 * ω ^ 3) * G ≤ (486 * ω ^ 3) * G := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have N2 : N ≤ 242 * (ω ^ 3 * G) := N1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ UG))
  -- one unit
  have M : intM n ω k * G = L n * (L n * (ω ^ 8 * (B + 1)) * G) := by unfold intM; rw [← hB]; ring
  set H := L n * (ω ^ 8 * (B + 1)) * G with hH
  have p : ∀ j ≤ 8, ω ^ j ≤ ω ^ 8 := fun j h => Nat.pow_le_pow_right hω h
  have h1 : ∀ a j c, a ≤ L n → j ≤ 8 → c ≤ B + 1 → a * (ω ^ j * c) * G ≤ H := fun a j c x y z => Nat.mul_le_mul_right _ (Nat.mul_le_mul x (Nat.mul_le_mul (p j y) z))
  have t3 : ω ^ 3 * G ≤ H := by have := h1 1 3 1 l1 (by norm_num) (by omega); simpa using this
  have t0 : G ≤ H := by have := h1 1 0 1 l1 (by norm_num) (by omega); simpa using this
  have t7 : ω ^ 4 * G ≤ H := by have := h1 1 4 1 l1 (by norm_num) (by omega); simpa using this
  have t7' : ω ^ 4 * (ω ^ 3 * G) ≤ H := by have := h1 1 7 1 l1 (by norm_num) (by omega); calc _ = 1 * (ω ^ 7 * 1) * G := by ring
                                                                                              _ ≤ _ := this
  have tB : B * (ω ^ 3 * G) ≤ H := by have := h1 1 3 B l1 (by norm_num) (by omega); calc _ = 1 * (ω ^ 3 * B) * G := by ring
                                                                                      _ ≤ _ := this
  have tB' : B * G ≤ H := le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ w3)) tB
  have t8 : L n * (ω ^ 5 * (ω ^ 3 * G)) ≤ H := by have := h1 (L n) 8 1 le_rfl le_rfl (by omega); calc _ = L n * (ω ^ 8 * 1) * G := by ring
                                                                                                    _ ≤ _ := this
  -- one depth
  have b1 : (300 + 4 * L n) * ω ^ 5 * groupN κ cφ cρ N k kf ≤ 147744 * H := by
    calc _ ≤ (304 * L n) * ω ^ 5 * (486 * (ω ^ 3 * G)) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) g1
      _ = 147744 * (L n * (ω ^ 5 * (ω ^ 3 * G))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ t8
  have b2 : B * groupN κ cφ cρ (2 * N + ν) k kf ≤ 486 * H := by
    calc _ ≤ B * (486 * (ω ^ 3 * G)) := Nat.mul_le_mul_left _ g2
      _ = 486 * (B * (ω ^ 3 * G)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ tB
  have b3 : (16 * ω ^ 4 + 18) * N ≤ 8228 * H := by
    calc _ ≤ (16 * ω ^ 4 + 18) * (242 * (ω ^ 3 * G)) := Nat.mul_le_mul_left _ N2
      _ = 3872 * (ω ^ 4 * (ω ^ 3 * G)) + 4356 * (ω ^ 3 * G) := by ring
      _ ≤ 3872 * H + 4356 * H := Nat.add_le_add (Nat.mul_le_mul_left _ t7') (Nat.mul_le_mul_left _ t3)
      _ = _ := by ring
  have b4 : bitN n ω κ cφ cρ k kf N ν ≤ 156474 * H := by unfold bitN; rw [← hB]; omega
  -- all
  have N3 : N ≤ 242 * H := N2.trans (Nat.mul_le_mul_left _ t3)
  have c1 : L n * (bitN n ω κ cφ cρ k kf N ν + 3 * N + 3) ≤ 157203 * (L n * H) := by
    calc _ ≤ L n * (157203 * H) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have N4 : L n * N ≤ 242 * (L n * (ω ^ 3 * G)) := by
    calc _ ≤ L n * (242 * (ω ^ 3 * G)) := Nat.mul_le_mul_left _ N2
      _ = _ := by ring
  have t9 : L n * (ω ^ 3 * G) ≤ H := by have := h1 (L n) 3 1 le_rfl (by norm_num) (by omega); calc _ = L n * (ω ^ 3 * 1) * G := by ring
                                                                                              _ ≤ _ := this
  have c2 : L n * L n * N ≤ 242 * (L n * H) := by
    calc _ = L n * (L n * N) := by ring
      _ ≤ L n * (242 * H) := Nat.mul_le_mul_left _ (N4.trans (Nat.mul_le_mul_left _ t9))
      _ = _ := by ring
  have c3 : L n * N ≤ 242 * H := N4.trans (Nat.mul_le_mul_left _ t9)
  have c4 : (16 * ω ^ 4 + 24) * l ≤ 40 * H := by
    calc _ ≤ (16 * ω ^ 4 + 24) * G := Nat.mul_le_mul_left _ (by omega)
      _ = 16 * (ω ^ 4 * G) + 24 * G := by ring
      _ ≤ _ := by omega
  have c5 : H ≤ L n * H := Nat.le_mul_of_pos_left _ l1
  rw [M]
  unfold intN
  rw [← hN, ← hB, ← hG]
  omega

/-- The factor is `≲ 1`. -/
theorem intM_text (b a : ℕ) : ∃ a', ∀ n k : ℕ, 1 ≤ n → k ≤ n ^ b → 200000 * intM n (L n ^ a) k ≤ L n ^ a' := by
  obtain ⟨a₁, h⟩ := bigG_text b a
  refine ⟨7 + (1 + 1 + a * 8 + (a₁ + 1)), fun n k hn hk => ?_⟩
  have s := Curve.Text.six_le n
  have c : 200000 ≤ L n ^ 7 := le_trans (by norm_num) (Nat.pow_le_pow_left s 7)
  have e : bigG (2 * (L n + L k)) (L n ^ a) + 1 ≤ L n ^ (a₁ + 1) := by
    have h := h n k hn hk
    have o := Curve.Text.one_le_pow n a₁
    rw [pow_succ]; nlinarith
  unfold intM
  rw [pow_add, pow_add, pow_add, pow_add, pow_one, pow_mul]
  exact Nat.mul_le_mul c (Nat.mul_le_mul_left _ e)

/-- **lem:group-intervals**, in the form of the contract. -/
theorem intervals_claim (b a : ℕ) : ∃ a', ∀ (τ : Type) (n κ cφ cρ : ℕ) (C : Calc) (W : Truth) (K : Desk τ) (X : Parts) (u D : ℕ) (src : ℕ → List PaperText.Below.Pt), At b n (L n ^ a) κ cφ cρ C W K X u D src →
    ∀ f, 1 ≤ f → f ≤ C.t → 1 ≤ (C.I.own W u D).length → ∀ qs : List Quest, (∀ q ∈ qs, q.Ok C W (X.group f) D f u) → qs.Pairwise Quest.Before → qs.length ≤ n ^ 2 →
      let r := intsG (stationOf n C W K X u D f) qs
      List.Forall₂ (fun q P => Runs (fun z => C.F D f q.i z - C.F u f q.i z) q.z₁ q.z₂ P) qs r.val ∧ (r.val.map List.length).sum ≤ qs.length + 6 * (C.I.own W u D).length ∧
        r.cost ≤ L n ^ a' * groupN κ cφ cρ (qs.length + (qs.map fun q => q.runs.length).sum) (C.I.own W u D).length (C.evts W u D f) := by
  obtain ⟨a', h⟩ := intM_text b a
  refine ⟨a', fun τ n κ cφ cρ C W K X u D src A f h1 h2 _ qs hqs o len => ?_⟩
  have o1 := Curve.Text.one_le_pow n a
  obtain ⟨r1, r2⟩ := intsG_spec A ⟨h1, h2⟩ o1 hqs o (len.trans (Nat.pow_le_pow_left (Nat.le_succ n) 2))
  refine ⟨r1, runs_few A ⟨h1, h2⟩ hqs o r1, r2.trans ((intN_le o1 A.size.2.2).trans ?_)⟩
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (h n _ (le_trans (by norm_num) A.truth.2.2) (own_poly A))

end RangeLIS.Short.Grp
