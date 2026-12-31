import RangeLIS.Curve.KAdoptState
import RangeLIS.Curve.KAdoptKids

/-!
# D4, one adoption of one leg: the sum of the parts

**Paper:** `lem:high-step`.

`E = names · (ℓ + 1) + #roles + 1` with at most `ℓ` groups on a way; `G = H + 1 + Φ` with `Φ` for the price of one group in a passage.  All parts are `≲ E G`; `adoptC` is the factor.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open RangeLIS.BelowHalf.Store (tableGood vecGood)
open RangeLIS.Curve.Net (Role)
open DynLIS.CubeOuter (Price lg)

/-- One name in `movesT`, in `finalT` and in `sendsT`. -/
theorem name_sum {U V τ ℓ H Φ c : ℕ} (hc : c ≤ U * (ℓ * Φ) + ℓ + 3) : c + (ℓ + 1) * ((2 * V + 1) * (2 * H + 1) + 2) + (ℓ + 1) + 2 * τ + 3 ≤ (ℓ + 1) * ((U + 4 * V + 2 * τ + 13) * (H + 1 + Φ)) := by
  have a1 : U * (ℓ * Φ) ≤ (ℓ + 1) * (U * (H + 1 + Φ)) := by
    calc U * (ℓ * Φ) = ℓ * (U * Φ) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_left _ (by omega))
  have a2 : (2 * V + 1) * (2 * H + 1) + 2 ≤ (4 * V + 4) * (H + 1 + Φ) := by
    calc _ ≤ (2 * V + 1) * (2 * (H + 1 + Φ)) + 2 * (H + 1 + Φ) := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = _ := by ring
  have a3 := Nat.mul_le_mul_left (ℓ + 1) a2
  have a4 : (ℓ + 1) * 1 ≤ (ℓ + 1) * (H + 1 + Φ) := Nat.mul_le_mul_left _ (by omega)
  have a5 : (2 * τ) * 1 ≤ (2 * τ) * ((ℓ + 1) * (H + 1 + Φ)) := Nat.mul_le_mul_left _ (Nat.mul_pos (Nat.succ_pos _) (by omega))
  have e : (ℓ + 1) * ((U + 4 * V + 2 * τ + 13) * (H + 1 + Φ)) = (ℓ + 1) * (U * (H + 1 + Φ)) + (ℓ + 1) * ((4 * V + 4) * (H + 1 + Φ)) + (2 * τ) * ((ℓ + 1) * (H + 1 + Φ)) + 9 * ((ℓ + 1) * (H + 1 + Φ)) := by ring
  omega

/-- The factor. -/
noncomputable def adoptC (B n nn K : ℕ) : ℕ :=
  Pass.legGood.1.unit nn 0 + 4 * vecGood.1.unit n 0 + 2 * tableGood.1.unit n 0 + 6 * tableGood.1.unit (16 * n) 0 + 4 * Little.Log.price.1.unit n 0 + 10 * B + 5 * K + 80

theorem adopt_sum {B n nn K ℓ H Φ N R inc m a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ℕ} (hm : m ≤ B + 1) (hi : inc ≤ N * ℓ) (h₁ : a₁ ≤ 4 * Little.Log.price.1.unit n 0) (h₂ : a₂ ≤ N + 1)
    (h₃ : a₃ ≤ N * ((ℓ + 1) * ((Pass.legGood.1.unit nn 0 + 4 * vecGood.1.unit n 0 + 2 * tableGood.1.unit n 0 + 13) * (H + 1 + Φ))) + 1) (h₄ : a₄ ≤ N * (ℓ + 1 + 4 * (2 * H + 1) + 6) + 1)
    (h₅ : a₅ ≤ (5 * m + 7) * R + 5 * m + 1) (h₆ : a₆ ≤ tableGood.1.unit (16 * n) 0) (h₇ : a₇ ≤ N * (ℓ * (4 * H + 2 * tableGood.1.unit (16 * n) 0 + 5) + 2) + 1)
    (h₈ : a₈ ≤ R * (3 * tableGood.1.unit (16 * n) 0 + 1 + K) + K * (4 * H + 2) * inc) (h₉ : a₉ ≤ 2) :
    a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ ≤ adoptC B n nn K * ((N * (ℓ + 1) + R + 1) * (H + 1 + Φ)) := by
  obtain ⟨U, hU⟩ : ∃ U, U = Pass.legGood.1.unit nn 0 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = vecGood.1.unit n 0 := ⟨_, rfl⟩
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ₁, τ₁ = tableGood.1.unit n 0 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = tableGood.1.unit (16 * n) 0 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Little.Log.price.1.unit n 0 := ⟨_, rfl⟩
  unfold adoptC
  rw [← hU, ← hV, ← hτ₁, ← hτ, ← hu]
  rw [← hu] at h₁
  rw [← hU, ← hV, ← hτ₁] at h₃
  rw [← hτ] at h₆ h₇ h₈
  obtain ⟨G, hG⟩ : ∃ G, G = H + 1 + Φ := ⟨_, rfl⟩
  rw [← hG] at h₃ ⊢
  have g1 : H + 1 ≤ G := by omega
  obtain ⟨M, hM⟩ : ∃ M, M = N * (ℓ + 1) * G := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (N * (ℓ + 1) + R + 1) * G := ⟨_, rfl⟩
  have eX : X = M + R * G + G := by rw [hX, hM]; ring
  have r1 : R ≤ R * G := Nat.le_mul_of_pos_right _ (by omega)
  have n0 : N ≤ N * (ℓ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have n1 : N * (ℓ + 1) ≤ M := by rw [hM]; exact Nat.le_mul_of_pos_right _ (by omega)
  have x1 : 1 ≤ X := by omega
  have t : ∀ c a : ℕ, a ≤ X → c * a ≤ c * X := fun c a h => Nat.mul_le_mul_left _ h
  have b₁ := t (4 * u) 1 x1
  have b₃ : a₃ ≤ (U + 4 * V + 2 * τ₁ + 13) * X + 1 := by
    refine h₃.trans (Nat.add_le_add_right ?_ _)
    calc _ = (U + 4 * V + 2 * τ₁ + 13) * M := by rw [hM]; ring
      _ ≤ _ := t _ _ (by omega)
  have l1 : ℓ + 1 ≤ (ℓ + 1) * G := Nat.le_mul_of_pos_right _ (by omega)
  have l2 : G ≤ (ℓ + 1) * G := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have b₄ : a₄ ≤ 11 * X + 1 := by
    refine h₄.trans (Nat.add_le_add_right ?_ _)
    calc N * (ℓ + 1 + 4 * (2 * H + 1) + 6) ≤ N * (11 * ((ℓ + 1) * G)) := Nat.mul_le_mul_left _ (by omega)
      _ = 11 * M := by rw [hM]; ring
      _ ≤ _ := t _ _ (by omega)
  have b₅ : a₅ ≤ (10 * B + 18) * X := by
    refine h₅.trans ?_
    calc (5 * m + 7) * R + 5 * m + 1 ≤ (5 * B + 12) * R + (5 * B + 6) := by
          have := Nat.mul_le_mul_right R (show 5 * m + 7 ≤ 5 * B + 12 by omega)
          omega
      _ ≤ (5 * B + 12) * X + (5 * B + 6) * X := Nat.add_le_add (t _ _ (by omega)) (Nat.le_mul_of_pos_right _ x1)
      _ = _ := by ring
  have b₆ := t τ 1 x1
  have l3 : 4 * H + 2 * τ + 5 ≤ (2 * τ + 5) * G := by
    have : 2 * τ ≤ 2 * τ * G := Nat.le_mul_of_pos_right _ (by omega)
    have e : (2 * τ + 5) * G = 2 * τ * G + 5 * G := by ring
    omega
  have b₇ : a₇ ≤ (2 * τ + 7) * X + 1 := by
    refine h₇.trans (Nat.add_le_add_right ?_ _)
    have : ℓ * (4 * H + 2 * τ + 5) + 2 ≤ (2 * τ + 7) * ((ℓ + 1) * G) := by
      calc _ ≤ (ℓ + 1) * ((2 * τ + 5) * G) + 2 * ((ℓ + 1) * G) := Nat.add_le_add (Nat.mul_le_mul (Nat.le_succ _) l3) (Nat.le_mul_of_pos_right _ (by omega))
        _ = _ := by ring
    calc _ ≤ N * ((2 * τ + 7) * ((ℓ + 1) * G)) := Nat.mul_le_mul_left _ this
      _ = (2 * τ + 7) * M := by rw [hM]; ring
      _ ≤ _ := t _ _ (by omega)
  have b₈ : a₈ ≤ (3 * τ + 1 + K) * X + 4 * K * X := by
    refine h₈.trans (Nat.add_le_add ?_ ?_)
    · rw [Nat.mul_comm]; exact t _ _ (by omega)
    · calc K * (4 * H + 2) * inc ≤ K * (4 * G) * (N * (ℓ + 1)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (hi.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
        _ = 4 * K * M := by rw [hM]; ring
        _ ≤ _ := t _ _ (by omega)
  have e : (U + 4 * V + 2 * τ₁ + 6 * τ + 4 * u + 10 * B + 5 * K + 80) * X = 4 * u * X + (U + 4 * V + 2 * τ₁ + 13) * X + 11 * X + (10 * B + 18) * X + τ * X + (2 * τ + 7) * X + ((3 * τ + 1 + K) * X + 4 * K * X) + 30 * X := by ring
  rw [← hX, e]
  omega

/-- The names of a role are counted by the names that pass it. -/
theorem many_le {roles : ℤ → Prop} [DecidablePred roles] {I : List ℤ} {r : Role} (h : ∀ i, r.p ≤ i → i ≤ r.q → i ∈ I ∧ roles i) : Role.many r ≤ I.countP fun i => decide (roles i) := by
  rw [List.countP_eq_length_filter]
  have a : (Finset.Icc r.p r.q).card = Role.many r := by rw [Int.card_Icc]; rfl
  rw [← a]
  refine (Finset.card_le_card (t := (I.filter fun i => decide (roles i)).toFinset) fun i hi => ?_).trans (List.toFinset_card_le _)
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
  exact List.mem_toFinset.2 (List.mem_filter.2 ⟨(h i h1 h2).1, decide_eq_true (h i h1 h2).2⟩)

end RangeLIS.Curve.Ind.Tall
