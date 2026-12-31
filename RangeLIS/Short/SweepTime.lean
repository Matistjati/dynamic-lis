import RangeLIS.Short.ClaimsDesk
import RangeLIS.Short.SweepLine

/-!
# Short proof: the time of a sweep

**Paper:** (eq:sweep): "`≲ ψ + (1+t)(1+V')`".  `sweep_time` adds the prices of the lines.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Low (Ver Block Stair famReadT famGood groupsGood)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono one_le_pow)
open DynLIS.CubeOuter (Price lg)
open Pass (Term)

/-- A profile that grows by `0` or `1` does not fall. -/
theorem OldMono {F : ℤ → ℤ} {d e : ℤ} (h : ∀ x, d ≤ x → x < e → F x ≤ F (x + 1) ∧ F (x + 1) ≤ F x + 1) {x y : ℤ} (h1 : d ≤ x) (h2 : x ≤ y) (h3 : y ≤ e) : F x ≤ F y :=
  Low.steps_mono (j := d) (e := e) h h1 h2 h3

/-- Two powers in one. -/
theorem two_pows {n A B x y z : ℕ} (h1 : A ≤ L n ^ x) (h2 : B ≤ L n ^ y) (h : x + y + 1 ≤ z) : A + B ≤ L n ^ z := by
  have L6 := Text.six_le n
  have a1 := pow_mono n (show x ≤ x + y by omega)
  have a2 := pow_mono n (show y ≤ x + y by omega)
  calc A + B ≤ L n ^ (x + y) * 2 := by omega
    _ ≤ L n ^ (x + y) * L n := Nat.mul_le_mul_left _ (by omega)
    _ = L n ^ (x + y + 1) := (pow_succ _ _).symm
    _ ≤ _ := pow_mono n h

/-- **eq:sweep**: `Pc` is line 1, `Dc` line 2, `Rc` lines 3 to 7, `Fc` the store of the last profiles, `Xc` the rectangles, `Kc` and `len + 1` two passages over the groups. -/
theorem sweep_time {W : Truth} {I : Place} {Cd : CalcData} {μ : ℤ} {G : ℕ → GView} {a E g a₀ a' V T Pc Dc Rc Fc Xc Kc len S U : ℕ} {Bl : List (Low.Block Ver)} {w : ℕ → ℕ → ℕ} (hl : lg W.n ≤ L W.n) (ht : T = Pc + (Dc + ((len + 1) + (Rc + (Fc + (Xc + (Kc + 0))))))) (hp : Pc = ∑ i ∈ Finset.range Cd.t, ((preOneT W.n (G (1 + i))).cost + 1) + 1)
    (hp' : ∀ f < Cd.t, (preOneT W.n (G (1 + f))).cost ≤ L W.n ^ E * (1 + (G (f + 1)).psi)) (hD : Dc ≤ (V + 1) * (lg W.n * (L W.n ^ a + 1) + 4)) (hlen : len = Cd.t) (hR : Rc ≤ U * (L W.n ^ (3 * a) + 1) * ((∑ k : Fin Bl.length, Bl[k].weight (w k)) + (Bl.length + 1) * (V + 1))) (hU : U ≤ L W.n ^ g)
    (hB : Bl.length = Cd.t) (hw : ∀ k (h : k < Bl.length), Bl[k].weight (w k) ≤ L W.n ^ E * (G (k + 1)).psi) (hF : Fc ≤ L W.n ^ a₀ * (S + 1)) (hX : Xc ≤ 5 * (S + 1)) (hS : S ≤ 2 * V) (hK : Kc ≤ len + 1) (ha : a₀ + E + 3 * a + g + 6 ≤ a') :
    T ≤ L W.n ^ a' * (viewSum (lowCalc W I Cd μ) G + (1 + Cd.t) * (1 + V)) := by
  have L6 := Text.six_le W.n
  have vs : viewSum (lowCalc W I Cd μ) G = ∑ i ∈ Finset.range Cd.t, (G (i + 1)).psi := by
    show ∑ f ∈ Finset.Icc 1 Cd.t, (G f).psi = _
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun f => (G f).psi) 0 Cd.t 1]; rfl
  rw [vs]
  set P := ∑ i ∈ Finset.range Cd.t, (G (i + 1)).psi
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 + Cd.t) * (1 + V) := ⟨_, rfl⟩
  have Y1 : 1 + Cd.t ≤ Y := by rw [hY]; exact Nat.le_mul_of_pos_right _ (by omega)
  have Y2 : 1 + V ≤ Y := by rw [hY]; exact Nat.le_mul_of_pos_left _ (by omega)
  rw [← hY]
  set M := L W.n ^ (a₀ + E + 3 * a + g + 1) with hM
  have le : ∀ {x}, x ≤ a₀ + E + 3 * a + g + 1 → L W.n ^ x ≤ M := fun h => pow_mono _ h
  have M1 : 1 ≤ M := one_le_pow _ _
  have x1 : Pc ≤ 2 * M * (P + Y) := by
    rw [hp]
    have : ∑ i ∈ Finset.range Cd.t, ((preOneT W.n (G (1 + i))).cost + 1) ≤ ∑ i ∈ Finset.range Cd.t, (M * (G (i + 1)).psi + (M + 1)) := Finset.sum_le_sum fun i hi => by
      have a1 := hp' i (Finset.mem_range.1 hi)
      have a2 := Nat.mul_le_mul_right (1 + (G (i + 1)).psi) (le (show E ≤ _ by omega))
      rw [Nat.mul_add M, mul_one] at a2; omega
    have es : ∑ i ∈ Finset.range Cd.t, (M * (G (i + 1)).psi + (M + 1)) = M * P + Cd.t * (M + 1) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [es] at this
    have a1 : Cd.t * (M + 1) ≤ Cd.t * (2 * M) := Nat.mul_le_mul_left _ (by omega)
    have a2 : (1 + Cd.t) * (2 * M) ≤ Y * (2 * M) := Nat.mul_le_mul_right _ Y1
    have a3 : 2 * M * (P + Y) = 2 * (M * P) + Y * (2 * M) := by ring
    have a4 : (1 + Cd.t) * (2 * M) = 2 * M + Cd.t * (2 * M) := by ring
    omega
  have x2 : Dc ≤ 6 * M * (P + Y) := by
    have a1 : lg W.n * (L W.n ^ a + 1) + 4 ≤ 6 * M := by
      have b1 := Nat.mul_le_mul_right (L W.n ^ a + 1) hl
      have b2 : L W.n * L W.n ^ a ≤ M := by rw [← pow_succ']; exact le (by omega)
      have b3 : L W.n ≤ M := by have := le (show 1 ≤ a₀ + E + 3 * a + g + 1 by omega); rwa [pow_one] at this
      rw [Nat.mul_add (L W.n), mul_one] at b1; omega
    calc Dc ≤ (V + 1) * (6 * M) := hD.trans (Nat.mul_le_mul_left _ a1)
      _ ≤ (P + Y) * (6 * M) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have x3 : Rc ≤ 2 * M * (P + Y) := by
    have a1 : (∑ k : Fin Bl.length, Bl[k].weight (w k)) ≤ L W.n ^ E * P := by
      refine (Finset.sum_le_sum fun k _ => hw k.1 k.2).trans ?_
      rw [Fin.sum_univ_eq_sum_range (fun k => L W.n ^ E * (G (k + 1)).psi) Bl.length, hB, ← Finset.mul_sum]
    have one := one_le_pow W.n E
    have a2 : (∑ k : Fin Bl.length, Bl[k].weight (w k)) + (Bl.length + 1) * (V + 1) ≤ L W.n ^ E * (P + Y) := by
      have : (Bl.length + 1) * (V + 1) = Y := by rw [hB, hY]; ring
      rw [this, Nat.mul_add]
      exact Nat.add_le_add a1 (Nat.le_mul_of_pos_left _ one)
    have a3 : U * (L W.n ^ (3 * a) + 1) * L W.n ^ E ≤ 2 * M := by
      have b0 := one_le_pow W.n (3 * a)
      calc _ ≤ L W.n ^ g * (2 * L W.n ^ (3 * a)) * L W.n ^ E := Nat.mul_le_mul_right _ (Nat.mul_le_mul hU (by omega))
        _ = 2 * L W.n ^ (g + 3 * a + E) := by rw [pow_add, pow_add]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (le (by omega))
    calc Rc ≤ U * (L W.n ^ (3 * a) + 1) * (L W.n ^ E * (P + Y)) := hR.trans (Nat.mul_le_mul_left _ a2)
      _ = U * (L W.n ^ (3 * a) + 1) * L W.n ^ E * (P + Y) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ a3
  have x4 : Fc ≤ 2 * M * (P + Y) := by
    calc Fc ≤ M * (2 * (P + Y)) := hF.trans (Nat.mul_le_mul (le (by omega)) (by omega))
      _ = _ := by ring
  have x5 : P + Y ≤ M * (P + Y) := Nat.le_mul_of_pos_left _ M1
  have e1 : 2 * M * (P + Y) = 2 * (M * (P + Y)) := by ring
  have e2 : 6 * M * (P + Y) = 6 * (M * (P + Y)) := by ring
  rw [e1] at x1 x3 x4; rw [e2] at x2
  have fin : T ≤ 216 * (M * (P + Y)) := by omega
  calc T ≤ L W.n ^ 3 * (M * (P + Y)) := fin.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left L6 3))
    _ = L W.n ^ (3 + (a₀ + E + 3 * a + g + 1)) * (P + Y) := by rw [pow_add, hM]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (pow_mono _ (by omega))

end RangeLIS.Short
