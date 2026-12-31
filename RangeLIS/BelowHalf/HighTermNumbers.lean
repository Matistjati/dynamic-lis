module

public import RangeLIS.BelowHalf.RouteAge
public import RangeLIS.BelowHalf.RouteHighDefs

/-!
# Range LIS with both operations below `√n`: the numbers of a high layer

`R ≥ 2`, `T = R ^ 4`. A layer has `r ≤ R ^ 3` marks, `g ≤ 26 R` main pieces, and fewer than `h = R ^ 2` marks strictly inside of each: there is a main cut at every `h`-th mark.

* `main_marks`: at most `R` marks lie at such a cut. `outer_le`: sources times main pieces. `inner_le`: sources times pieces inside of one main piece. `birth_le`: what the pieces of a layer cost at the birth, without their points.
* `fresh_le`, `phase_price`: from the prices of the routes to one multiple of `u T`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

variable {R r g h : ℕ}

theorem powers (hR : 2 ≤ R) : R ≤ R ^ 3 ∧ 1 ≤ R ^ 3 ∧ 2 * R ^ 3 ≤ R ^ 4 ∧ 4 * R ^ 2 ≤ R ^ 4 ∧ R ^ 4 ≤ R ^ 7 ∧ R ^ 2 + 1 ≤ R ^ 4 := by
  have h1 : 1 ≤ R := by omega
  have h4 : 4 * R ^ 2 ≤ R ^ 4 := by
    calc _ ≤ R ^ 2 * R ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  have h2 : 1 ≤ R ^ 2 := Nat.one_le_pow _ _ h1
  refine ⟨Nat.le_self_pow (by norm_num) R, Nat.one_le_pow _ _ h1, ?_, h4, Nat.pow_le_pow_right h1 (by norm_num), by omega⟩
  calc _ ≤ R * R ^ 3 := Nat.mul_le_mul_right _ hR
    _ = _ := by ring

theorem main_marks (hr : r ≤ R ^ 3) : r / (R * R) ≤ R := Nat.div_le_of_le_mul (hr.trans (le_of_eq (by ring)))

/-- **Sources times main pieces.** -/
theorem outer_le (hR : 2 ≤ R) (hr : r ≤ R ^ 3) (hg : g ≤ 26 * R) : (r + 1) * (g + 1) ≤ 54 * R ^ 4 := by
  obtain ⟨-, h1, -⟩ := powers hR
  calc _ ≤ (2 * R ^ 3) * (27 * R) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

/-- **Sources times pieces inside of one main piece.** -/
theorem inner_le (hR : 2 ≤ R) (hh : h ≤ R ^ 2) : h * (h + 1) ≤ 2 * R ^ 4 ∧ (h + 1) * (h + 1) ≤ 3 * R ^ 4 := by
  obtain ⟨-, -, -, h1, -⟩ := powers hR
  have h3 : R ^ 4 = R ^ 2 * R ^ 2 := by ring
  constructor
  · calc _ ≤ R ^ 2 * (R ^ 2 + 1) := Nat.mul_le_mul hh (by omega)
      _ ≤ _ := by nlinarith
  · calc _ ≤ (R ^ 2 + 1) * (R ^ 2 + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := by nlinarith

/-- **At the birth**: all pieces of a layer, for each `T` and one step for each mark. -/
theorem birth_le (hR : 2 ≤ R) (hr : r ≤ R ^ 3) : (25 * R + r + 1) * (R ^ 4 + r + 1) ≤ 81 * R ^ 7 := by
  obtain ⟨h1, h2, h3, -⟩ := powers hR
  calc _ ≤ (27 * R ^ 3) * (3 * R ^ 4) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

/-- One new installation, if sources times pieces are at most `a T`. -/
theorem fresh_le {u T r g a : ℕ} (hT : 1 ≤ T) (h : (r + 1) * (g + 1) ≤ a * T) : fresh u T r g ≤ 12 * (a + 1) * u * T * T := by
  unfold fresh
  calc _ ≤ 12 * u * (T ^ 2 + a * T * T) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (h.trans (Nat.le_mul_of_pos_right _ hT)) _)
    _ = _ := by ring

/-- **From the prices of the routes to one multiple of `u T`**: `d`, `d'` is what is put aside before and after, times `T`. -/
theorem phase_price {c u T I J k d d' f f' : ℕ} (hT : 1 ≤ T) (hI : I ≤ 54 * T) (hJ : J ≤ 2 * T) (hf : f ≤ 660 * u * T * T) (hf' : f' ≤ 48 * u * T * T)
    (h : k * T + d' ≤ c * u * (T + I + J) * T + f + f' + d) : k + d' / T ≤ d / T + (57 * c + 708) * u * T := by
  have b1 : c * u * (T + I + J) * T ≤ 57 * c * u * T * T := by
    refine Nat.mul_le_mul_right _ ?_
    calc _ ≤ c * u * (T + 54 * T + 2 * T) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have b2 : k * T + d' ≤ d + ((57 * c + 708) * u * T) * T := by
    have e : ((57 * c + 708) * u * T) * T = 57 * c * u * T * T + 660 * u * T * T + 48 * u * T * T := by ring
    omega
  have b3 := Nat.div_le_div_right (c := T) b2
  rwa [Nat.add_comm (k * T), Nat.add_mul_div_right _ _ hT, Nat.add_mul_div_right _ _ hT, Nat.add_comm (d' / T)] at b3

end RangeLIS.BelowHalf.Route
