module

public import RangeLIS.BelowHalf.FrameReach
public import RangeLIS.BelowHalf.FrameRight

/-!
# Range LIS with both operations below `√n`: the constants of the final bounds

`L = lg n`, `R = side n`, `K ≥ 2 ^ 28` and `e` the limits of the frame. All bounds are `C L ^ (e + 2)` times `n` or `T`, with `C = bigC K e a c`.

* `limits_enough`: the limits `K = (k + 1) 2 ^ 28` and `e = d + 3` are large enough for an epoch made of terms with the constants `k`, `d` (`AccountSum.lean`).
* `setup_bound`, `space_bound`, `phase_bound`, `query_bound`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Account

open scoped Scale
open PivotAlg (lg)
open Scale (side)
open Frame (cap Enough)
open Odds (numDraws wordBits)

theorem limits_enough (k d : ℕ) {n : ℕ} (hn : 1 ≤ n) : Enough (fun n => (k + 1) * 2 ^ 23 * lg n ^ (d + 3) * T⟮side n⟯) (fun n => (k + 1) * 2 ^ 26 * lg n ^ (d + 3) * N⟮side n⟯)
    (fun n => (k + 1) * 2 ^ 23 * lg n ^ (d + 3) * T⟮side n⟯) ((k + 1) * 2 ^ 28) (d + 3) n where
  phase := deposit (Scale.two_le_side n) (Scale.le_pow_side n) le_rfl hn
  setup := by
    have h := Scale.le_pow_side n
    have p1 : 1 ≤ lg n ^ (d + 3) := Nat.one_le_pow _ _ (by have := two_le_lg n; omega)
    have a : N⟮side n⟯ ≤ (k + 1) * lg n ^ (d + 3) * N⟮side n⟯ := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos k) p1)
    have e1 : (k + 1) * 2 ^ 26 * lg n ^ (d + 3) * N⟮side n⟯ = 2 ^ 26 * ((k + 1) * lg n ^ (d + 3) * N⟮side n⟯) := by ring
    have e2 : (k + 1) * 2 ^ 28 * lg n ^ (d + 3) * N⟮side n⟯ = 2 ^ 28 * ((k + 1) * lg n ^ (d + 3) * N⟮side n⟯) := by ring
    rw [e1, e2]
    omega
  query := by
    unfold cap
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by norm_num)))

/-- The constant of all bounds. -/
def bigC (K e a c : ℕ) : ℕ := 2 ^ 17 * K + 400 * (2 * a + c + 12) + 2 * e + 600

variable {K e a c n : ℕ}

/-- Everything small is at most `n L ^ (e + 2)`. -/
theorem small (hn : 1 ≤ n) : let M := n * lg n ^ (e + 2)
    n ≤ M ∧ lg n ^ 2 ≤ M ∧ lg n ≤ M ∧ n * lg n ≤ M ∧ n * lg n ^ 2 ≤ M ∧ n * lg n ^ e ≤ M ∧ 1 ≤ M := by
  have L2 := two_le_lg n
  have p : ∀ i, i ≤ e + 2 → lg n ^ i ≤ lg n ^ (e + 2) := fun i hi => Nat.pow_le_pow_right (by omega) hi
  have q : ∀ i, i ≤ e + 2 → n * lg n ^ i ≤ n * lg n ^ (e + 2) := fun i hi => Nat.mul_le_mul_left _ (p i hi)
  have w : ∀ x, x ≤ n * x := fun x => Nat.le_mul_of_pos_left _ hn
  have h0 := q 0 (by omega)
  have h1 := q 1 (by omega)
  rw [pow_zero, Nat.mul_one] at h0
  rw [pow_one] at h1
  exact ⟨h0, (w _).trans (q 2 (by omega)), (w _).trans h1, h1, q 2 (by omega), q e (by omega), hn.trans h0⟩

theorem draws_bound (a c n : ℕ) : numDraws a c n ≤ 32 * ((2 * a + c + 12) * lg n) ∧ numDraws a c n * (wordBits n + 2) + wordBits n ≤ 160 * ((2 * a + c + 12) * lg n ^ 2) + 4 * lg n := by
  have L2 := two_le_lg n
  have h1 := Odds.numDraws_le a c n
  have h2 := Odds.wordBits_le n
  have h3 : numDraws a c n ≤ 32 * ((2 * a + c + 12) * lg n) := by
    calc _ ≤ 8 * (2 * a + c + 12) * (4 * lg n) := h1.trans (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  refine ⟨h3, Nat.add_le_add ?_ (by omega)⟩
  calc _ ≤ 32 * ((2 * a + c + 12) * lg n) * (5 * lg n) := Nat.mul_le_mul h3 (by omega)
    _ = _ := by ring

/-- **Preprocessing** of the index, for a file with `m` slots. -/
theorem start_bound (hn : 1 ≤ n) {m x : ℕ} (hm : m ≤ 12 * n)
    (hx : x ≤ K * lg n ^ e * N⟮side n⟯ + (numDraws a c n * (wordBits n + 2) + wordBits n) + 2 * lg n + 2 * m + e + 50) :
    x ≤ (2 ^ eN * K + 160 * (2 * a + c + 12) + e + 80) * (n * lg n ^ (e + 2)) := by
  obtain ⟨m1, m2, m3, -, -, m6, m7⟩ := small (e := e) hn
  have h1 : K * lg n ^ e * N⟮side n⟯ ≤ 2 ^ eN * K * (n * lg n ^ (e + 2)) := by
    calc _ ≤ K * lg n ^ e * (2 ^ eN * n) := Nat.mul_le_mul_left _ (Scale.pow_side_le hn)
      _ = 2 ^ eN * K * (n * lg n ^ e) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ m6
  have h2 := (draws_bound a c n).2
  have h3 : 160 * ((2 * a + c + 12) * lg n ^ 2) ≤ 160 * (2 * a + c + 12) * (n * lg n ^ (e + 2)) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ m2)
  have h4 : e ≤ e * (n * lg n ^ (e + 2)) := Nat.le_mul_of_pos_right _ m7
  have e1 : (2 ^ eN * K + 160 * (2 * a + c + 12) + e + 80) * (n * lg n ^ (e + 2)) =
      2 ^ eN * K * (n * lg n ^ (e + 2)) + 160 * (2 * a + c + 12) * (n * lg n ^ (e + 2)) + e * (n * lg n ^ (e + 2)) + 80 * (n * lg n ^ (e + 2)) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  rw [e1]
  omega

theorem setup_bound (hn : 1 ≤ n) {x y : ℕ} (hy : y ≤ 50 * (n + 1) * lg n) (hx : x ≤ (2 ^ eN * K + 160 * (2 * a + c + 12) + e + 80) * (n * lg n ^ (e + 2))) :
    y + x ≤ bigC K e a c * lg n ^ (e + 2) * n := by
  obtain ⟨-, -, -, m4, -, -, -⟩ := small (e := e) hn
  have h1 : 50 * (n + 1) * lg n ≤ 100 * (n * lg n) := by
    calc _ ≤ 50 * (2 * n) * lg n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have e1 : bigC K e a c * lg n ^ (e + 2) * n = bigC K e a c * (n * lg n ^ (e + 2)) := by ring
  rw [e1]
  calc _ ≤ ((2 ^ eN * K + 160 * (2 * a + c + 12) + e + 80) + 100) * (n * lg n ^ (e + 2)) := by rw [Nat.add_mul _ 100]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold bigC; omega)

/-- **The memory.** -/
theorem space_bound (hn : 1 ≤ n) (hK : 2 ^ 28 ≤ K) {x : ℕ} (hx : x ≤ (2 ^ eN * K + 160 * (2 * a + c + 12) + e + 80) * (n * lg n ^ (e + 2))) :
    87 * n + numDraws a c n + (2 * x + 4 * (E⟮side n⟯ * (3 * cap K e n + 4))) + 328 * n * lg n ^ 2 ≤ bigC K e a c * lg n ^ (e + 2) * n := by
  obtain ⟨m1, m2, m3, -, m5, m6, -⟩ := small (e := e) hn
  have h1 : E⟮side n⟯ * cap K e n ≤ 2 ^ eN * K * (n * lg n ^ (e + 2)) := by
    calc _ = K * lg n ^ e * N⟮side n⟯ := by unfold cap; ring
      _ ≤ K * lg n ^ e * (2 ^ eN * n) := Nat.mul_le_mul_left _ (Scale.pow_side_le hn)
      _ = 2 ^ eN * K * (n * lg n ^ e) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ m6
  have h2 : E⟮side n⟯ ≤ 2 ^ eN * (n * lg n ^ (e + 2)) :=
    (Nat.pow_le_pow_right (by have := Scale.two_le_side n; omega) (by norm_num)).trans ((Scale.pow_side_le hn).trans (Nat.mul_le_mul_left _ m1))
  have h3 := (draws_bound a c n).1
  have h4 : 32 * ((2 * a + c + 12) * lg n) ≤ 32 * (2 * a + c + 12) * (n * lg n ^ (e + 2)) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ m3)
  have e1 : bigC K e a c * lg n ^ (e + 2) * n = bigC K e a c * (n * lg n ^ (e + 2)) := by ring
  have e2 : E⟮side n⟯ * (3 * cap K e n + 4) = 3 * (E⟮side n⟯ * cap K e n) + 4 * E⟮side n⟯ := by ring
  rw [e1, e2, Nat.mul_assoc 328]
  generalize n * lg n ^ (e + 2) = M at *
  calc _ ≤ (87 + 32 * (2 * a + c + 12) + 2 * (2 ^ eN * K + 160 * (2 * a + c + 12) + e + 80) + 12 * (2 ^ eN * K) + 16 * 2 ^ eN + 328) * M := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at hx h1 h2 h3 h4 ⊢; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold bigC; omega)

/-- **One assignment**, by the number of its phases (`service_within`). -/
theorem phase_bound (hK : 2 ^ 28 ≤ K) : 20 * lg n ^ 2 * (3 * cap K e n + 4 + 1) + 240 * lg n ^ 2 + 1 ≤ bigC K e a c * lg n ^ (e + 2) * T⟮side n⟯ := by
  have L2 := two_le_lg n
  have R2 := Scale.two_le_side n
  have c1 : 2 ^ 28 ≤ cap K e n := by
    unfold cap
    calc _ ≤ K * 1 * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))
  have h1 : 1 ≤ lg n ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : lg n ^ 2 * 2 ^ 28 ≤ lg n ^ 2 * cap K e n := Nat.mul_le_mul_left _ c1
  calc _ = 60 * (lg n ^ 2 * cap K e n) + 340 * lg n ^ 2 + 1 := by ring
    _ ≤ 61 * (lg n ^ 2 * cap K e n) := by omega
    _ = 61 * K * lg n ^ (e + 2) * T⟮side n⟯ := by unfold cap; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold bigC; omega))

/-- **One query.** -/
theorem query_bound (hK : 2 ^ 28 ≤ K) : cap K e n + 2 + 1 ≤ bigC K e a c * lg n ^ (e + 2) * T⟮side n⟯ := by
  have h := phase_bound (n := n) (e := e) (a := a) (c := c) hK
  have h1 : 1 ≤ lg n ^ 2 := Nat.one_le_pow _ _ (by have := two_le_lg n; omega)
  have h2 : 3 * cap K e n + 4 + 1 ≤ 20 * lg n ^ 2 * (3 * cap K e n + 4 + 1) := Nat.le_mul_of_pos_left _ (by omega)
  omega

end RangeLIS.BelowHalf.Account
