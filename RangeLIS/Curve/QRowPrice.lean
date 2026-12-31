import RangeLIS.Curve.QRowDefs

/-!
# (17), first row: the numbers, and the values at a date

**Paper:** `lem:dates`.  `dateGood` belongs to `cor:row-long`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)

theorem rowPrice : RowPrice := by
  intro U X D g a K κt N τ c' PG PR P₀ hU hX ha hK hκ hc hN0 hτ0 hk
  intro F
  have n1 : ∑ k ∈ Finset.range (g + 1), N k ≤ X * a + X * a := by
    rw [Finset.sum_range_succ']
    refine Nat.add_le_add ?_ hN0
    calc _ ≤ ∑ k ∈ Finset.range g, X * c' k := Finset.sum_le_sum fun k h => (hk k (Finset.mem_range.1 h)).1
      _ = X * ∑ k ∈ Finset.range g, c' k := (Finset.mul_sum _ _ _).symm
      _ ≤ X * a := Nat.mul_le_mul_left _ hc
  have n2 : K ≤ X * a := hK.trans (Nat.le_mul_of_pos_left _ hX)
  have hF : F ≤ 4 * X * a := by
    have : 4 * X * a = X * a + X * a + 2 * (X * a) := by ring
    show (∑ k ∈ Finset.range (g + 1), N k) + 2 * K ≤ _
    omega
  refine ⟨hF, ?_⟩
  have t1 : ∑ k ∈ Finset.range (g + 1), τ k ≤ U * (X * (2 * ((1 + g) * (D + 1)))) + U * ∑ k ∈ Finset.range g, PR k := by
    rw [Finset.sum_range_succ']
    have h1 : ∑ k ∈ Finset.range g, τ (k + 1) ≤ ∑ k ∈ Finset.range g, U * (X * (c' k + 1) + PR k) := Finset.sum_le_sum fun k h => (hk k (Finset.mem_range.1 h)).2
    have h2 : ∑ k ∈ Finset.range g, U * (X * (c' k + 1) + PR k) = U * (X * (∑ k ∈ Finset.range g, c' k + g)) + U * ∑ k ∈ Finset.range g, PR k := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_one]; ring
    have h3 : U * (X * (∑ k ∈ Finset.range g, c' k + g)) + U * (X * (D + 1)) = U * (X * (∑ k ∈ Finset.range g, c' k + g + (D + 1))) := by ring
    have h4 : ∑ k ∈ Finset.range g, c' k + g + (D + 1) ≤ 2 * ((1 + g) * (D + 1)) := by nlinarith
    have h5 : U * (X * (∑ k ∈ Finset.range g, c' k + g + (D + 1))) ≤ U * (X * (2 * ((1 + g) * (D + 1)))) := by gcongr
    omega
  set G := (1 + g) * (D + 1) with hG
  have m1 : (F + 1) * ((g + 1) * (κt + 1 + X)) ≤ 8 * U * X ^ 2 * G := by
    have h1 : F + 1 ≤ 4 * X * (D + 1) := by
      have : 4 * X * a ≤ 4 * X * D := Nat.mul_le_mul_left _ ha
      have : 4 * X * (D + 1) = 4 * X * D + 4 * X := by ring
      omega
    have h2 : κt + 1 + X ≤ 2 * (U * X) := by
      have : X ≤ U * X := Nat.le_mul_of_pos_left _ hU
      omega
    calc _ ≤ 4 * X * (D + 1) * ((g + 1) * (2 * (U * X))) := Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2)
      _ = _ := by rw [hG]; ring
  have m2 : X * ((g + 1) * (D + 1)) = X * G := by rw [hG]; ring
  rw [m2]
  set p := ∑ k ∈ Finset.range g, PG k
  set q := ∑ k ∈ Finset.range g, PR k
  set r := ∑ k ∈ Finset.range (g + 1), P₀ k
  set t := ∑ k ∈ Finset.range (g + 1), τ k
  set f := (F + 1) * ((g + 1) * (κt + 1 + X))
  have e1 : U ≤ U ^ 2 := Nat.le_self_pow (by norm_num) _
  have e2 : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) _
  calc U * (f + X * G + p + r + t) ≤ U * (8 * U * X ^ 2 * G + X * G + p + r + (U * (X * (2 * G)) + U * q)) := by gcongr
    _ = 8 * U ^ 2 * X ^ 2 * G + U * X * G + 2 * U ^ 2 * X * G + U * p + U * r + U ^ 2 * q := by ring
    _ ≤ 8 * U ^ 2 * X ^ 2 * G + U ^ 2 * X ^ 2 * G + 2 * U ^ 2 * X ^ 2 * G + U ^ 2 * p + U ^ 2 * r + U ^ 2 * q := by gcongr
    _ = 11 * (U ^ 2 * X ^ 2 * G) + U ^ 2 * (p + q + r) := by ring
    _ ≤ 20 * (U ^ 2 * X ^ 2 * G) + U ^ 2 * (p + q + r) := by gcongr; norm_num
    _ = _ := by ring

theorem dateGood : DateGood := by
  intro S D old Q κ κ' φ ρ hold hQ L hL o
  obtain ⟨h1, h2⟩ := hQ.points L hL o
  have e : (traverseL (fun x : ℤ × ℤ => old x.1 x.2) L).val = L.map fun x => D false x.1 x.2 := by
    rw [val_traverseL]; exact List.map_congr_left fun x hx => (hold _ _ (hL x hx)).1
  have c := cost_traverseL_le (fun x : ℤ × ℤ => old x.1 x.2) L κ fun x hx => (hold _ _ (hL x hx)).2
  obtain ⟨z1, z2⟩ := zipT_spec (fun v d : ℤ => v + d) (L.map fun x => D false x.1 x.2) (L.map fun x => gap D x.1 x.2)
  constructor
  · simp only [dateT, val_bind, e, h1, z1]
    rw [List.zipWith_map, List.zipWith_self]
    exact List.map_congr_left fun x _ => by unfold gap; omega
  · simp only [dateT, cost_bind, e, h1]
    have : (zipT (fun v d : ℤ => v + d) (L.map fun x => D false x.1 x.2) (L.map fun x => gap D x.1 x.2)).cost ≤ L.length + 1 := by
      simpa using z2
    have e1 : (κ + κ' + 3) * (L.length + 1) = (κ + 1) * L.length + κ + κ' * (L.length + 1) + (L.length + 1) + (L.length + 2) := by ring
    omega

end RangeLIS.Curve.Pass
