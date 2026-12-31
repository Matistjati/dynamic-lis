module

public import RangeLIS.BelowHalf.LeafTermDefs

/-!
# Range LIS with both operations below `√n`: the prices of a leaf (arithmetic only)

* `leaf_lg`, `leaf_words`: the piece of a leaf has size and coordinates `O(n)` and `O(lg n)` words, so `leaf_unit`: one unit of its contract is `polylog n`.
* `leaf_build_price`, `leaf_edit_price` (with the query), `leaf_restart_price`: the sums, with at most `2 T ^ 2` points.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open DynLIS.CubeOuter (Price)
open PivotAlg (lg)
open Odds (gridN wordBits numDraws)
open Scale (side)

variable {a c : ℕ}

theorem leaf_two_le_lg (n : ℕ) : 2 ≤ lg n := by
  have : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  unfold lg; omega

theorem lt_pow_lg (n : ℕ) : n + 2 < 2 ^ lg n := Nat.lt_pow_succ_log_self (by norm_num) _

theorem lg_le_of {m k : ℕ} (h : m + 2 < 2 ^ k) : lg m ≤ k := by
  have := Nat.log_lt_of_lt_pow (by omega) h
  unfold lg; omega

/-- The size of the piece of a leaf. -/
theorem leaf_lg (C : Ctx a c) (t : Term) : lg (leafSpot C.env t).n ≤ 8 * lg C.n := by
  have h1 := leaf_two_le_lg C.n
  have h2 := lt_pow_lg C.n
  have h3 := C.width
  have h4 : T⟮side C.n⟯ ≤ 2 ^ eN * C.n := (Scale.T_le_N (Scale.two_le_side C.n)).1.trans (Scale.pow_side_le C.pos)
  refine (lg_le_of (k := lg C.n + 14) ?_).trans (by omega)
  simp only [leafSpot_eq, Ctx.env, Env.std, pow_add]
  have : (2 : ℕ) ^ eN ≤ 8192 := by norm_num
  have : (2 : ℕ) ^ 14 = 16384 := by norm_num
  omega

theorem leaf_words (C : Ctx a c) : C.ws.length + 1 ≤ (64 * (2 * a + c + 12) + 1) * lg C.n := by
  have h1 := leaf_two_le_lg C.n
  have h2 := lt_pow_lg C.n
  have h3 : wordBits C.n ≤ 8 * lg C.n := by
    refine (Nat.clog_le_of_le_pow (y := lg C.n + 6) ?_).trans (by omega)
    rw [pow_add]
    unfold gridN
    omega
  rw [C.words]
  unfold numDraws
  have := Nat.mul_le_mul_left (8 * (2 * a + c + 12)) h3
  calc _ = 8 * (2 * a + c + 12) * wordBits C.n + 1 := by ring
    _ ≤ 8 * (2 * a + c + 12) * (8 * lg C.n) + lg C.n := by omega
    _ = _ := by ring

/-- **One unit of the piece.** -/
theorem leaf_unit (C : Ctx a c) (t : Term) (P : Price) :
    (leafSpot C.env t).unit P 0 ≤ P.c * 8 ^ P.e * (64 * (2 * a + c + 12) + 1) ^ 2 * lg C.n ^ leafE P := by
  unfold Piece.Spot.unit Price.unit leafE
  calc _ ≤ P.c * (8 * lg C.n) ^ P.e * (0 + 1) * ((64 * (2 * a + c + 12) + 1) * lg C.n) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (leaf_lg C t) _))) (Nat.pow_le_pow_left (leaf_words C) 2)
    _ = _ := by rw [mul_pow, mul_pow, pow_add]; ring

/-! ### Three sums -/

/-- A unit of the leaf, from the unit `u` of the piece and one logarithm. -/
theorem unit_leafK (C : Ctx a c) (t : Term) (P : Price) : 4 * (leafSpot C.env t).unit P 0 + 300 * lg C.n ≤ unit (leafK a c P) (leafE P) C.n := by
  have h := leaf_unit C t P
  have h1 := leaf_two_le_lg C.n
  have h2 : lg C.n ≤ lg C.n ^ leafE P := Nat.le_self_pow (by unfold leafE; omega) _
  unfold unit leafK
  rw [Nat.add_mul, Nat.mul_assoc 4]
  omega

variable {R u v m k : ℕ}

theorem leaf_build_price (hR : 2 ≤ R) (h : 4 * u + 2 ≤ v) : 2 + u * (m + T⟮R⟯) ≤ v * (m + R * W⟮R⟯) := by
  have h1 : T⟮R⟯ ≤ R * W⟮R⟯ := (Scale.below_capture hR).1
  have h2 : 1 ≤ R * W⟮R⟯ := Nat.one_le_iff_ne_zero.2 (by positivity)
  calc _ ≤ 2 * (m + R * W⟮R⟯) + u * (m + R * W⟮R⟯) := Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))
    _ = (2 + u) * (m + R * W⟮R⟯) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem leaf_div_small (hR : 2 ≤ R) (hm : m ≤ 2 * T⟮R⟯ ^ 2) : m / T⟮R⟯ ≤ 2 * T⟮R⟯ := by
  refine Nat.div_le_of_le_mul (hm.trans (le_of_eq ?_))
  ring

/-- An edit and a query. -/
theorem leaf_edit_price (hR : 2 ≤ R) (h : 4 * u + 2 ≤ v) (hm : m ≤ 2 * T⟮R⟯ ^ 2) : 1 + u * (T⟮R⟯ + m / T⟮R⟯) ≤ v * T⟮R⟯ ∧ 1 + u * (m / T⟮R⟯ + 1) ≤ v * T⟮R⟯ := by
  have h1 := leaf_div_small hR hm
  have h2 : 1 ≤ T⟮R⟯ := Nat.one_le_iff_ne_zero.2 (by positivity)
  have key : 1 * T⟮R⟯ + u * (3 * T⟮R⟯) ≤ v * T⟮R⟯ := by
    calc _ = (1 + 3 * u) * T⟮R⟯ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have k1 := Nat.mul_le_mul_left u (show T⟮R⟯ + m / T⟮R⟯ ≤ 3 * T⟮R⟯ by omega)
  have k2 := Nat.mul_le_mul_left u (show m / T⟮R⟯ + 1 ≤ 3 * T⟮R⟯ by omega)
  constructor <;> omega

/-- A restart: collect the present points and build. `k` is a logarithm, `m` the points of the last installation, `m'` the present ones. -/
theorem leaf_restart_price {m' L : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) (hL : L ≤ 8 * k) (h : 4 * u + 300 * k ≤ v) (hm : m ≤ 2 * T⟮R⟯ ^ 2) (hm' : m' ≤ 2 * T⟮R⟯ ^ 2) :
    1 + (7 + 3 * (m + T⟮R⟯) + 4 * L * (m + T⟮R⟯) + (1 + u * (m' + T⟮R⟯))) ≤ v * (T⟮R⟯ + 1 * T⟮R⟯ ^ 2 + 0 * (R * W⟮R⟯)) := by
  have h2 : 1 ≤ T⟮R⟯ := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h3 : T⟮R⟯ ≤ T⟮R⟯ ^ 2 := Nat.le_self_pow (by norm_num) _
  set T := T⟮R⟯
  have a1 : 4 * L * (m + T) ≤ 32 * k * (3 * T ^ 2) := Nat.mul_le_mul (by omega) (by omega)
  have a2 : u * (m' + T) ≤ u * (3 * T ^ 2) := Nat.mul_le_mul_left _ (by omega)
  have a3 : T ^ 2 ≤ k * T ^ 2 := Nat.le_mul_of_pos_left _ hk
  calc _ ≤ 18 * (k * T ^ 2) + 32 * k * (3 * T ^ 2) + u * (3 * T ^ 2) := by omega
    _ = (3 * u + 114 * k) * T ^ 2 := by ring
    _ ≤ v * T ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

end RangeLIS.BelowHalf.Frame
