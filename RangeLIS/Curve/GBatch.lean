import RangeLIS.Curve.GOnce

/-!
# One group: **P2 for lists of any length** (`pointsGood'`), and at the old inputs (`frozenGood`)

**Paper:** `lem:group-points`.  `pointsGood'` belongs to `lem:group-points`; `frozenGood` belongs to `lem:group-points`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve.High (mx First Legs low)
open RangeLIS.Curve.Pass (Probe Hit)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {σ τ α : Type} {N : Nums} {V : View σ τ} {G : Stand σ τ} {Φ : Family} {M : Mat} {n k r q miss κ B : ℕ} {L : List Probe}

theorem Listed.sub (h : Listed Φ M L) {A : List Probe} (hA : A.Sublist L) : Listed Φ M A := ⟨fun p hp => h.asked p (hA.subset hp), h.order.sublist hA⟩

/-- **P2, corrected points** (`PointsGood`). -/
theorem pointsGood' : ∃ (P : Price) (E : ℕ), PointsGood P E := by
  obtain ⟨P₁, E, h₁⟩ := onceGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => P₁.unit n κ + 2 := by cheap
  refine ⟨P, E, fun σ τ _ N V G Φ M n k r q miss κ B L hB hL => ?_⟩
  set W := P₁.unit n κ * (κ + r + 1) ^ E with hW
  set T := L.length + (L.map Φ.weight).sum + k + B + 1 with hT
  obtain ⟨p1, p2⟩ := packT_spec (key := fun p : Probe => (p.i, p.j)) (R := fun p a => Told Φ G M ((N.D + 1) * miss) p.i p.j a) (f := onceT N V) (L := L) (c := W * T)
    (List.pairwise_of_forall fun x y e a h => by rw [Prod.mk.injEq] at e; rw [e.1, e.2]; exact h).isChain (fun A hA hne => by
      obtain ⟨o1, o2⟩ := h₁ σ τ N V G Φ M n k r q miss κ B A hB (hL.sub hA) hne
      refine ⟨o1, o2.trans (Nat.mul_le_mul_left _ ?_)⟩
      have a := hA.length_le
      have b : (A.map Φ.weight).sum ≤ (L.map Φ.weight).sum := (hA.map Φ.weight).sum_le_sum (fun _ _ => Nat.zero_le _)
      omega)
  refine ⟨p1, p2.trans ?_⟩
  have u1 : 1 ≤ (κ + r + 1) ^ E := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc W * T + 2 * L.length + 2 ≤ W * T + 2 * (κ + r + 1) ^ E * T := by
        have : 2 * T ≤ 2 * (κ + r + 1) ^ E * T := Nat.mul_le_mul_right _ (by omega)
        omega
    _ = (P₁.unit n κ + 2) * (κ + r + 1) ^ E * T := by rw [hW]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hP n κ))

/-- The request of `frozenT`. -/
def fullProbe (Φ : Family) (x : ℤ × ℤ) : Probe := ⟨x.1, x.2, Φ.l x.1, x.2, [(Φ.l x.1, x.2, 0)]⟩

theorem fullProbe_asked {x : ℤ × ℤ} (h : Φ.Name x.1 ∧ Φ.l x.1 ≤ x.2 ∧ x.2 ≤ Φ.e) : Φ.still.Asked M (fullProbe Φ x) := by
  refine ⟨h.1, h.2, ⟨le_rfl, h.2.1, h.2.2⟩, fun y hy => hy.1.1, ?_⟩
  refine ⟨⟨rfl, h.2.1, le_rfl⟩, fun y _ _ => sub_self _, ?_⟩
  show x.2 < x.2 + 1
  omega

theorem fullProbe_weight (x : ℤ × ℤ) : Φ.still.weight (fullProbe Φ x) = 1 := by
  have : vary (Φ.still.turn x.1) (Φ.l x.1) x.2 = 0 := Finset.sum_eq_zero fun p _ => by
    show (Φ.f₀ x.1 (p + 1) - Φ.f₀ x.1 (p + 1) - (Φ.f₀ x.1 p - Φ.f₀ x.1 p)).natAbs = 0
    simp
  show 1 + vary (Φ.still.turn x.1) (Φ.l x.1) x.2 = 1
  rw [this]

/-- **P2 with the old inputs and zero corrections** (`FrozenGood`). -/
theorem frozenGood : ∃ (P : Price) (E : ℕ), FrozenGood P E := by
  obtain ⟨P₁, E, h₁⟩ := pointsGood'
  obtain ⟨P, hP⟩ : Cheap fun n κ => 2 * P₁.unit n κ + 2 := by cheap
  refine ⟨P, E + 1, fun σ τ _ N V G Φ M low n r q miss κ B L hB hlow hL hin => ?_⟩
  intro A
  set f := fun x : ℤ × ℤ => (do let l ← low x.1; return (⟨x.1, x.2, l, x.2, [(l, x.2, 0)]⟩ : Probe) : Steps Probe) with hf
  have v : (traverseL f L).val = L.map (fullProbe Φ) := by
    rw [val_traverseL]
    exact List.map_congr_left fun x hx => by simp only [hf, val_bind, val_pure, (hlow x.1 (hin x hx).1).1]; rfl
  have c : (traverseL f L).cost ≤ (κ + 1) * L.length + 1 := cost_traverseL_le _ _ _ fun x hx => by
    simp only [hf, cost_bind, cost_pure]; exact (hlow x.1 (hin x hx).1).2
  have listed : Listed Φ.still M (L.map (fullProbe Φ)) := by
    refine ⟨fun p hp => ?_, List.pairwise_map.2 hL⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact fullProbe_asked (hin x hx)
  obtain ⟨p1, p2⟩ := h₁ σ τ N V G Φ.still M n 0 r q miss κ B _ hB listed
  have w : ((L.map (fullProbe Φ)).map Φ.still.weight).sum = L.length := by
    rw [List.map_map, show Φ.still.weight ∘ fullProbe Φ = fun _ => 1 from funext fullProbe_weight, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one]
  have e : A.val = (pointsT N V (L.map (fullProbe Φ))).val ∧ A.cost = (traverseL f L).cost + (pointsT N V (L.map (fullProbe Φ))).cost := by
    rw [← v]; exact ⟨val_bind _ _, cost_bind _ _⟩
  rw [e.1, e.2]
  rw [w, List.length_map] at p2
  constructor
  · rw [List.forall₂_map_left_iff] at p1; exact p1
  · set u := κ + r + 1 with hu
    have u1 : 1 ≤ u ^ E := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have uu : u ^ E ≤ u ^ (E + 1) := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
    have a : (κ + 1) * L.length + 1 ≤ u ^ (E + 1) * (L.length + B + 1) := by
      have : κ + 1 ≤ u ^ (E + 1) := by rw [pow_succ]; exact (by omega : κ + 1 ≤ u).trans (Nat.le_mul_of_pos_left _ u1)
      have b : 1 ≤ u ^ (E + 1) := u1.trans uu
      calc _ ≤ u ^ (E + 1) * L.length + u ^ (E + 1) := Nat.add_le_add (Nat.mul_le_mul_right _ this) b
        _ = u ^ (E + 1) * (L.length + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have b : P₁.unit n κ * u ^ E * (L.length + L.length + 0 + B + 1) ≤ 2 * P₁.unit n κ * u ^ (E + 1) * (L.length + B + 1) := by
      calc _ ≤ P₁.unit n κ * u ^ (E + 1) * (2 * (L.length + B + 1)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ uu) (by omega)
        _ = _ := by ring
    calc _ ≤ u ^ (E + 1) * (L.length + B + 1) + 2 * P₁.unit n κ * u ^ (E + 1) * (L.length + B + 1) := Nat.add_le_add (c.trans a) (p2.trans b)
      _ = (2 * P₁.unit n κ + 1) * u ^ (E + 1) * (L.length + B + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((by omega : 2 * P₁.unit n κ + 1 ≤ 2 * P₁.unit n κ + 2).trans (hP n κ)))

end RangeLIS.Curve.One
