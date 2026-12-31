module

public import RangeLIS.BelowHalf.PieceGeoSpec
public import RangeLIS.BelowHalf.PieceTermGood

/-!
# Part 7: a small piece, put together

`pieceOf`: from the geometry (`GeoGood`) and the names (`NamesGood`) the contract `PieceGood` of `PieceSpec.lean`, for the programs `pieceOps`. The price of a version of the geometry is
the price of one reading for the names; so the two prices are composed.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open DynLIS.CubeOuter (Price)
open DynLIS.CubeBlock.K3

variable {σs σl : Type}

/-- The smallest piece: one height, no column, no name. -/
def least : Setup := ⟨⟨1, 1, 2, [], 0, 0, 0, 0, 0, -1⟩, [], ⟨fun _ _ => return 0, fun _ => return 0⟩, 0⟩

theorem least_good : least.Good where
  spot := ⟨by decide, by decide, by decide, by decide, by decide⟩
  holds := ⟨List.Pairwise.nil, List.nodup_nil, fun _ h => absurd h List.not_mem_nil, by decide⟩
  inputs := ⟨fun i h1 h2 => absurd (h1.trans h2) (by decide), fun i k h1 h2 h3 => absurd ((h1.trans h2).trans h3) (by decide), fun i t h1 h2 => absurd (h1.trans h2) (by decide),
    fun i k t u h1 h2 h3 => absurd ((h1.trans h2).trans h3) (by decide)⟩
  reads := ⟨fun i t h1 h2 => absurd (h1.trans h2) (by decide), fun i h1 h2 => absurd (h1.trans h2) (by decide)⟩

/-- An installation takes a step, so the price of the geometry is not zero, and not less than that of a reader. -/
theorem geo_big {K : Inner σs σl} {PG : Price} {Inv : Setup → Inst σs σl → Geo σs σl → List Point → ℕ → Prop} (hG : GeoGood K Inv PG) (n κ : ℕ) : κ ≤ PG.unit n κ := by
  have h := (hG least least_good).1.2
  have one : 1 ≤ (build K least.q least.I least.Z₀).cost := by
    simp only [build, cost_bind, cost_lenL]; omega
  have pos : 0 < PG.c := by
    by_contra c
    have c0 : PG.c = 0 := by omega
    have z : least.q.unit PG least.κ = 0 := by simp [Spot.unit, Price.unit, c0]
    simp only [z, Nat.zero_mul] at h
    omega
  have l : 0 < DynLIS.CubeOuter.lg n ^ PG.e := Nat.pow_pos (by have := two_le_lg n; omega)
  calc κ ≤ 1 * (κ + 1) := by omega
    _ ≤ PG.c * DynLIS.CubeOuter.lg n ^ PG.e * (κ + 1) := Nat.mul_le_mul_right _ (Nat.mul_pos pos l)

/-- **The contract of a small piece**, with its three predicates written out. The price depends only on those of the two parts; `PG` is the price of the geometry. -/
def pieceOf (PG PN : Price) : {P : Price // ∀ {σs σl : Type} {K : Inner σs σl} {Inv : Setup → Inst σs σl → Geo σs σl → List Point → ℕ → Prop}
    {VN : Setup → ℕ → Inst σs σl → ℤ → (ℤ → ℤ) → List Point → Name → Prop}, GeoGood K Inv PG → NamesGood K VN PN → PieceGood (pieceOps K)
      { geo := fun A s g Z age => Laidout K A (PG.unit A.q.n A.κ) s ∧ Inv A s g Z age
        tick := fun A s t up Z Z' => Brings K A (PG.unit A.q.n A.κ) s t up Z Z'
        name := fun A s i β Z v => VN A (PG.unit A.q.n A.κ) s i β Z v } P} := by
  obtain ⟨P, hP⟩ : Cheap fun n κ => PG.unit n κ + PN.unit n (PG.unit n κ) := by cheap
  refine ⟨P, fun {σs σl K Inv VN} hG hN => ?_⟩
  intro A hA q Z₀ W I u
  have h := hP q.n A.κ
  beta_reduce at h
  have ug : q.unit PG A.κ ≤ u := Nat.mul_le_mul_right _ (by omega)
  have un : q.unit PN (PG.unit q.n A.κ) ≤ u := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨g1, g2⟩ := hG A hA
  refine ⟨⟨g1.1, g1.2.trans (Nat.mul_le_mul_right _ ug)⟩, fun s g Z age hg => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := g2 s g Z age hg.1 hg.2
  have names := hN A (PG.unit q.n A.κ) s hA (geo_big hG _ _) hg.1
  refine ⟨fun i h1 h2 => ?_, fun hc i j a1 a2 a3 => ?_, fun z up Z' ha ht hZ' => ?_, fun i β v h1 h2 hv hc => ?_⟩
  · obtain ⟨n1, -⟩ := names i h1 h2
    exact ⟨n1.1, n1.2.trans un⟩
  · obtain ⟨r1, r2⟩ := e3 hc i j a1 a2 a3
    exact ⟨r1, r2.trans (Nat.mul_le_mul_right _ ug)⟩
  · obtain ⟨⟨r1, r2⟩, r3⟩ := e4 z up Z' ha ht hZ'
    exact ⟨⟨hg.1, r1⟩, r2, r3.trans (Nat.mul_le_mul_right _ ug)⟩
  · obtain ⟨-, n2⟩ := names i h1 h2
    obtain ⟨m1, m2, m3⟩ := n2 Z g β v e1 e2 hv hc
    refine ⟨fun j b1 b2 => ?_, fun up c d => ?_, fun t up Z' ht hc' => ?_⟩
    · obtain ⟨r1, r2⟩ := m1 j b1 b2; exact ⟨r1, r2.trans un⟩
    · obtain ⟨r1, r2⟩ := m2 up c d; exact ⟨r1, r2.trans un⟩
    · obtain ⟨r1, r2⟩ := m3 t up Z' ht hc'; exact ⟨r1, r2.trans un⟩

end RangeLIS.BelowHalf.Piece
