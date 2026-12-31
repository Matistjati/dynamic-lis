import RangeLIS.Short.ColdKit
import RangeLIS.Short.SweepRun

/-!
# Short proof, sizes of the numbers in the desks, 2: the scores

All entries of the extended matrices of a place, and the normalised profiles, are at most `(n + 2)^4`: a score is at most the number of points, and outside of the triangle stands `-Ω` times a difference of two heights.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve hiding Term Place wide
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve.Ind (Truth Place)
open WaveLIS

/-- The bound of all entries. -/
def big4 (n : ℕ) : ℕ := (n + 2) ^ 4

theorem big4_ge {n : ℕ} (hn : 8 ≤ n) : 1 ≤ big4 n ∧ n ≤ big4 n ∧ Om n * n ≤ big4 n := by
  unfold big4
  have h : n + 2 ≤ (n + 2) ^ 4 := Nat.le_self_pow (by omega) _
  refine ⟨by omega, by omega, ?_⟩
  unfold Om; push_cast
  have h1 : (8 : ℤ) ≤ n := by exact_mod_cast hn
  have h2 : (8 : ℤ) * n ≤ ((n : ℤ) + 2) ^ 2 := by nlinarith
  calc 8 * ((n : ℤ) + 2) ^ 2 * n = ((n : ℤ) + 2) ^ 2 * (8 * n) := by ring
    _ ≤ ((n : ℤ) + 2) ^ 2 * ((n : ℤ) + 2) ^ 2 := by gcongr
    _ = _ := by ring

/-- A slope over at most `n` heights. -/
theorem slope_abs {n : ℕ} (hn : 8 ≤ n) {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ n) : |-Om n * x| ≤ (big4 n : ℤ) := by
  have b := (big4_ge hn).2.2
  have o : 0 ≤ Om n := by unfold Om; positivity
  have : Om n * x ≤ Om n * n := by gcongr
  have : 0 ≤ Om n * x := by positivity
  rw [neg_mul, abs_neg, abs_le]; omega

theorem score_abs {n : ℕ} (hn : 8 ≤ n) {Z : List Point} (hz : Z.length ≤ n) (u v : Point) : |score Z u v| ≤ (big4 n : ℤ) := by
  have h1 := score_pos Z u v
  have h2 := score_le_length Z u v
  have b : (n : ℤ) ≤ big4 n := by exact_mod_cast (big4_ge hn).2.1
  rw [abs_le]; omega

section
variable {n : ℕ} {Z : List Point} {a b : ℤ} {mk : ℤ → Point}

theorem transfer_abs (hn : 8 ≤ n) (hz : Z.length ≤ n) {x z : ℤ} (h0 : 0 ≤ z) (h1 : x ≤ n) : |transfer Z a b (Om n) x z| ≤ (big4 n : ℤ) := by
  unfold transfer
  split_ifs with h
  · exact score_abs hn hz _ _
  · exact slope_abs hn (by omega) (by omega)

theorem first_abs (hn : 8 ≤ n) (hz : Z.length ≤ n) {x p : ℤ} (h0 : 0 ≤ (mk p).2) (h1 : x ≤ n) : |legFirst Z a mk (Om n) x p| ≤ (big4 n : ℤ) := by
  unfold legFirst
  split_ifs with h
  · exact score_abs hn hz _ _
  · exact slope_abs hn (by omega) (by omega)

theorem second_abs (hn : 8 ≤ n) (hz : Z.length ≤ n) {p z : ℤ} (h0 : 0 ≤ z) (h1 : (mk p).2 ≤ n) : |legSecond Z b mk (Om n) p z| ≤ (big4 n : ℤ) := by
  unfold legSecond
  split_ifs with h
  · exact score_abs hn hz _ _
  · exact slope_abs hn (by omega) (by omega)
end

/-- **Normalised profiles.** -/
theorem norm_abs {n : ℕ} (hn : 8 ≤ n) {i₀ i₁ X₀ X₁ : ℤ} {F : Mat} (h : Profiles i₀ i₁ X₀ X₁ (Om n) F) (h0 : ∀ i, F i X₀ = 0) (hX : X₁ - X₀ ≤ n) {i x : ℤ} (i1 : i₀ ≤ i) (i2 : i ≤ i₁) (x1 : X₀ ≤ x) (x2 : x ≤ X₁) : |F i x| ≤ (big4 n : ℤ) := by
  have key : ∀ m : ℕ, X₀ + m ≤ X₁ → 0 ≤ F i (X₀ + m) ∧ F i (X₀ + m) ≤ Om n * m := fun m => by
    induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm
      push_cast at hm ⊢
      have a := ih (by omega)
      have b := h.grow i (X₀ + m) i1 i2 (by omega) (by omega)
      rw [show X₀ + ((m : ℤ) + 1) = X₀ + m + 1 by ring, mul_add, mul_one]; omega
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, x = X₀ + m := ⟨(x - X₀).toNat, by omega⟩
  obtain ⟨a, b⟩ := key m x2
  have o : 0 ≤ Om n := by unfold Om; positivity
  have c : Om n * m ≤ Om n * n := by gcongr; omega
  have := (big4_ge hn).2.2
  rw [abs_le]; omega

/-- `L n` is small. -/
theorem L_le {n : ℕ} (hn : 2 ^ 64 ≤ n) : Text.L n ≤ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  unfold Text.L
  refine Nat.clog_le_of_le_pow ?_
  have h := @Nat.lt_two_pow_self m
  have e : 2 ^ (m + 7) = 128 * 2 ^ m := by rw [pow_add]; ring
  rw [e]; omega

/-- At most one event for each date. -/
theorem own_dates (W : Truth) (I : Place) (u D : ℕ) : (I.own W u D).length ≤ D - u := by
  unfold Place.own PaperText.Below.evsAt
  refine (List.length_filter_le _ _).trans ?_
  split_ifs <;> simp <;> omega

end RangeLIS.Short
