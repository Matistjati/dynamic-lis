module

public import RangeLIS.BelowHalf.PieceBTie
public import RangeLIS.BelowHalf.PieceDRepair

/-!
# Part 7, the names: one price for the four operations (arithmetic only)

All costs of the parts are sums of products of three numbers: the basic price `X` (a question to a term, to the vector, to the table), the number `N` of terms at one site, and
the logarithm `L`. `sums_le` bounds each by `60 X N ^ 2 L`. **`namesPrice`** makes a `Price` from it.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock

/-- **The sums**, with `X` above every basic price. -/
theorem sums_le {P Pt Pv : Price} {q : Spot} {κ X : ℕ} (h : κ + q.unit P κ + Pv.unit q.n κ + Pt.unit (tabN q) 0 + 1 ≤ X) : let u := 60 * (X * nearC q.n ^ 2 * lg q.n)
    X ≤ u ∧ askC P Pt Pv q κ ≤ u ∧ moveC P Pt Pv q κ ≤ u ∧ (repC P Pt q κ * nearC q.n + 1) + (unionC P Pt Pv q κ * nearC q.n + 1) ≤ u := by
  intro u
  have L1 : 1 ≤ lg q.n := by unfold DynLIS.CubeOuter.lg; omega
  have N1 : 1 ≤ nearC q.n := by unfold nearC; omega
  have X1 : 1 ≤ X := by omega
  have t1 : termC P Pt q κ ≤ 3 * X := by unfold termC; omega
  have t2 : oneC P Pt Pv q κ ≤ 4 * X := by unfold oneC; omega
  have t3 : shiftC P Pt q κ ≤ 4 * X := by unfold shiftC; omega
  have t4 : repC P Pt q κ ≤ 4 * X := by unfold repC termC; omega
  change X ≤ 60 * _ ∧ _ ≤ 60 * _ ∧ _ ≤ 60 * _ ∧ _ ≤ 60 * _
  unfold moveC unionC tieC findC
  have t5 : askC P Pt Pv q κ ≤ 11 * (X * nearC q.n) := by
    unfold askC
    have a := Nat.mul_le_mul_right (nearC q.n) (show oneC P Pt Pv q κ + 5 ≤ 9 * X by omega)
    have b : 1 * 1 ≤ X * nearC q.n := Nat.mul_le_mul X1 N1
    rw [Nat.mul_assoc] at a
    omega
  generalize askC P Pt Pv q κ = a at *
  generalize oneC P Pt Pv q κ = o at *
  generalize shiftC P Pt q κ = s at *
  generalize repC P Pt q κ = r at *
  have v1 : Pv.unit q.n κ ≤ X := by omega
  generalize Pv.unit q.n κ = v at *
  generalize lg q.n = L at *
  generalize nearC q.n = N at *
  clear h t1 u
  -- the monomials
  have x1 : X ≤ X * N := Nat.le_mul_of_pos_right _ N1
  have x2 : X * N ≤ X * N * L := Nat.le_mul_of_pos_right _ L1
  have x3 : X * N * L ≤ X * N * L * N := Nat.le_mul_of_pos_right _ N1
  have x4 : X * N * N ≤ X * N * L * N := Nat.mul_le_mul_right _ x2
  have x5 : N ≤ X * N := Nat.le_mul_of_pos_left _ X1
  have e : X * N ^ 2 * L = X * N * L * N := by ring
  rw [e]
  have m1 : L * (a + 1) ≤ 12 * (X * N * L) := by
    calc _ ≤ L * (12 * (X * N)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have m2 : (s + 1) * N ≤ 5 * (X * N) := by
    calc _ ≤ (5 * X) * N := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have m3 : L * (o + a + 1) ≤ 16 * (X * N * L) := by
    calc _ ≤ L * (16 * (X * N)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have m4 : (o + a + 1) * L ≤ 16 * (X * N * L) := by rw [Nat.mul_comm]; exact m3
  have m5 : r * N ≤ 4 * (X * N) := by
    calc _ ≤ (4 * X) * N := Nat.mul_le_mul_right _ t4
      _ = _ := by ring
  have m6 : ((o + a + 1) * L + 1 + 2 * (L * (o + a + 1) + 1) + 1) * N ≤ 52 * (X * N * L * N) := by
    calc _ ≤ (52 * (X * N * L)) * N := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- One price for the four operations. -/
def namesPrice (P Pt Pv : Price) : {R : Price // ∀ (q : Spot) (κ : ℕ), q.B ≤ 400 → let u := q.unit R κ
    κ + Pv.unit q.n 0 + Pt.unit (tabN q) 0 ≤ u ∧ askC P Pt Pv q κ ≤ u ∧ moveC P Pt Pv q κ ≤ u ∧
      (repC P Pt q κ * nearC q.n + 1) + (unionC P Pt Pv q κ * nearC q.n + 1) ≤ u} := by
  obtain ⟨Q, hQ⟩ := K3.exists_poly Pt 7680006 4 1
  obtain ⟨R, hR⟩ : K3.Cheap fun n κ => 60 * ((κ + P.unit n κ + Pv.unit n κ + Q.unit n κ + 1) * ((400 * (lg n + 1)) ^ 2 * lg n + lg n + 1) ^ 2 * lg n) := by cheap
  refine ⟨R, fun q κ hB => ?_⟩
  have w1 : 1 ≤ (q.ws.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have tab : Pt.unit (tabN q) 0 ≤ Q.unit q.n κ := (hQ q.n (tabN q) 0 (tables_le hB)).trans (K3.unit_mono_right Q q.n (Nat.zero_le κ))
  have vec : Pv.unit q.n 0 ≤ Pv.unit q.n κ := K3.unit_mono_right Pv q.n (Nat.zero_le κ)
  have basic : κ + q.unit P κ + Pv.unit q.n κ + Pt.unit (tabN q) 0 + 1 ≤ (κ + P.unit q.n κ + Pv.unit q.n κ + Q.unit q.n κ + 1) * (q.ws.length + 1) ^ 2 := by
    unfold Spot.unit
    generalize (q.ws.length + 1) ^ 2 = w at *
    have a1 : κ ≤ κ * w := Nat.le_mul_of_pos_right _ w1
    have a2 : Pv.unit q.n κ ≤ Pv.unit q.n κ * w := Nat.le_mul_of_pos_right _ w1
    have a3 : Q.unit q.n κ ≤ Q.unit q.n κ * w := Nat.le_mul_of_pos_right _ w1
    simp only [Nat.add_mul]
    omega
  obtain ⟨h1, h2, h3, h4⟩ := sums_le basic
  have top : 60 * ((κ + P.unit q.n κ + Pv.unit q.n κ + Q.unit q.n κ + 1) * (q.ws.length + 1) ^ 2 * nearC q.n ^ 2 * lg q.n) ≤ q.unit R κ := by
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right ((q.ws.length + 1) ^ 2) (hR q.n κ))
    unfold nearC
    ring
  exact ⟨by omega, h2.trans top, h3.trans top, h4.trans top⟩

end RangeLIS.BelowHalf.Piece
