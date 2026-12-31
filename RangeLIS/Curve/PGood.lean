import RangeLIS.Curve.PRow

/-!
# The two theorems on a row

**Paper:** `lem:row`.

`rowGood`: (15), runs, least paths and notes of ordered requests.  `rowPointsGood`: ordered points with their values.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open Steps
open RangeLIS.BelowHalf.Store (Splits)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {ν : Type} [Inhabited ν] {R : Row} {Note : ℕ → ℤ → ℤ → ν → Prop} {κ κ₀ φ D : ℕ}

/-- The whole price of the search: a power of the logarithm times (15). -/
theorem row_price {d h n b g : ℕ} (hd : d ≤ lg n + 1) (hh : h ≤ lg n + 1) (PG V : ℕ → ℕ) :
    (h + 1) * (depthC d κ κ₀ φ D (b + 1) g PG V + 3 * (b + 1) + 3 + (b + 1)) + 2 * g + 5 ≤ 6048 * (lg n + 2) ^ 3 * ((κ + 1) * (φ + 1) * ((g + 1) * (b + D + 1)) + ∑ k ∈ Finset.range g, PG k) + (h + 1) * (κ₀ * (b + 1) + ∑ k ∈ Finset.range (g + 1), V k) := by
  set E := (κ + 1) * (φ + 1) * (b + D + 1) with hE
  set S := ∑ k ∈ Finset.range g, PG k
  set S₀ := κ₀ * (b + 1) + ∑ k ∈ Finset.range (g + 1), V k with hS₀
  have e0 : (κ + 1) * (φ + 1) * ((g + 1) * (b + D + 1)) = (g + 1) * E := by rw [hE]; ring
  rw [e0]
  set X := (g + 1) * E + S
  set U := (d + 1) ^ 2 with hU
  have u1 : 1 ≤ U := Nat.pos_of_ne_zero (by positivity)
  have eE : b + D + 1 ≤ E := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have gc : ∀ A, groupC d κ φ D (b + 1) A ≤ 6000 * U * (E + A) := fun A => by
    have : (κ + 1) * (φ + 1) * (b + 1 + D + 1) ≤ 2 * E := by
      calc _ ≤ (κ + 1) * (φ + 1) * (2 * (b + D + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by rw [hE]; ring
    calc _ ≤ 3000 * U * (2 * E + A) := Nat.mul_le_mul_left _ (Nat.add_le_add_right this _)
      _ ≤ 3000 * U * (2 * (E + A)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have h1 : (∑ t ∈ Finset.range g, groupC d κ φ D (b + 1) (PG t)) + groupC d κ φ D (b + 1) 0 ≤ 6000 * U * X := by
    calc _ ≤ (∑ t ∈ Finset.range g, 6000 * U * (E + PG t)) + 6000 * U * (E + 0) := Nat.add_le_add (Finset.sum_le_sum fun t _ => gc _) (gc _)
      _ = 6000 * U * X := by
        show _ = 6000 * U * ((g + 1) * E + S)
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  have x1 : (g + 1) * (b + 1) ≤ X := (Nat.mul_le_mul_left _ (by omega : b + 1 ≤ E)).trans (by omega)
  have x2 : (g + 12) * (b + 1 + 1) ≤ 24 * X := by
    calc _ ≤ (12 * (g + 1)) * (2 * (b + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 24 * ((g + 1) * (b + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ x1
  have x3 : b + 1 ≤ X := (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)).trans x1
  have x4 : g + 1 ≤ X := (Nat.le_mul_of_pos_right _ (Nat.succ_pos b)).trans x1
  have h2 : depthC d κ κ₀ φ D (b + 1) g PG V + 3 * (b + 1) + 3 + (b + 1) ≤ 6031 * (U * X) + S₀ := by
    have : X ≤ U * X := Nat.le_mul_of_pos_left _ u1
    have e : 6000 * U * X = 6000 * (U * X) := by ring
    rw [e] at h1
    unfold depthC; omega
  have h3 : U * X ≤ (h + 1) * (U * X) := Nat.le_mul_of_pos_left _ (Nat.succ_pos h)
  have h4 : X ≤ U * X := Nat.le_mul_of_pos_left _ u1
  calc _ ≤ (h + 1) * (6031 * (U * X)) + 5 * ((h + 1) * (U * X)) + (h + 1) * S₀ := by
        have := Nat.mul_le_mul_left (h + 1) h2; rw [mul_add (h + 1) (6031 * (U * X)) S₀] at this; omega
    _ = 6036 * ((h + 1) * U) * X + (h + 1) * S₀ := by ring
    _ ≤ 6048 * (lg n + 2) ^ 3 * X + (h + 1) * S₀ := by
        refine Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) ?_)) _
        calc (h + 1) * U ≤ (lg n + 2) * (lg n + 2) ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
          _ = _ := by ring

theorem Req.Ok.parts {q : Req} {w : Way ν} (h : q.Ok R Note w) :
    Runs (R.turn R.g q.i) q.j₀ q.j₁ w.runs ∧ (R.IsPath q.i q.j₀ w.low ∧ R.Noted Note q.i w.low w.lowN) ∧ R.IsPath q.i q.j₁ w.high ∧ R.Noted Note q.i w.high w.highN := by
  have key : ∀ {p : List ℤ} {N : List ν}, R.NTail Note 0 R.g q.i p N → R.Noted Note q.i p N := fun h => ⟨h.length, fun k hk ha => by have := h.right k hk (by rwa [Nat.zero_add]); rwa [Nat.zero_add] at this⟩
  exact ⟨by have := h.runs; rwa [Nat.zero_add] at this, ⟨isPath_iff.2 h.low, key h.lowN⟩, isPath_iff.2 h.high, key h.highN⟩

/-- **P4 with the price of the initial solver set apart**: it is paid once for each depth, `κ₀` for each request and `V k` for each cut. -/
theorem rowT_fine {C : Crew ν} {c PG V : ℕ → ℕ} (hR : R.Good D) {L : List Req} (hC : C.Fine R Note κ κ₀ φ D L.length c PG V) (hc : ∀ k < R.g, c k ≤ D) {n d h : ℕ} (hd : R.e - R.d < 2 ^ d) (hn : d ≤ lg n + 1) (hh : h ≤ lg n + 1) (hl : L.length < 2 ^ h) (hL : R.Reqs L) :
    List.Forall₂ (Req.Ok R Note) L (rowT C R.g d h L).val ∧
      (rowT C R.g d h L).cost ≤ 6048 * (lg n + 2) ^ 3 * ((κ + 1) * (φ + 1) * ((R.g + 1) * (L.length + D + 1)) + ∑ k ∈ Finset.range R.g, PG k) + (h + 1) * (κ₀ * (L.length + 1) + ∑ k ∈ Finset.range (R.g + 1), V k) := by
  obtain ⟨h1, h2⟩ := rowT_spec hR hC hc hd hl hL
  exact ⟨h1, h2.trans (row_price hn hh PG V)⟩

theorem rowT_good {C : Crew ν} {c PG P₀ : ℕ → ℕ} (hR : R.Good D) (hC : C.Good R Note κ φ D c PG P₀) (hc : ∀ k < R.g, c k ≤ D) {n d h : ℕ} (hd : R.e - R.d < 2 ^ d) (hn : d ≤ lg n + 1) (hh : h ≤ lg n + 1) {L : List Req} (hl : L.length < 2 ^ h) (hL : R.Reqs L) :
    List.Forall₂ (Req.Ok R Note) L (rowT C R.g d h L).val ∧
      (rowT C R.g d h L).cost ≤ 6050 * (lg n + 2) ^ 3 * ((κ + 1) * (φ + 1) * ((R.g + 1) * (L.length + D + 1)) + ∑ k ∈ Finset.range R.g, PG k + ∑ k ∈ Finset.range (R.g + 1), P₀ k) := by
  obtain ⟨h1, h2⟩ := rowT_fine hR (hC.fine _) hc hd hn hh hl hL
  refine ⟨h1, h2.trans ?_⟩
  set E := (κ + 1) * (φ + 1) * ((R.g + 1) * (L.length + D + 1)) with hE
  set S := ∑ k ∈ Finset.range R.g, PG k
  set S₀ := ∑ k ∈ Finset.range (R.g + 1), P₀ k with hS₀
  have e : ∑ k ∈ Finset.range (R.g + 1), (κ * (D + 1) + P₀ k) = (R.g + 1) * (κ * (D + 1)) + S₀ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have x : ∀ z, z ≤ L.length + D + 1 → (R.g + 1) * (κ * z) ≤ E := fun z hz => by
    calc (R.g + 1) * (κ * z) = κ * 1 * ((R.g + 1) * z) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.succ_pos _)) (Nat.mul_le_mul_left _ hz)
  have x1 := x (D + 1) (by omega)
  have x2 : κ * (L.length + 1) ≤ E := (Nat.le_mul_of_pos_left _ (Nat.succ_pos R.g)).trans (x _ (by omega))
  have x3 : h + 1 ≤ (lg n + 2) ^ 3 := (by omega : h + 1 ≤ lg n + 2).trans (Nat.le_self_pow (by norm_num) _)
  have x4 : (h + 1) * (κ * (L.length + 1) + ∑ k ∈ Finset.range (R.g + 1), (κ * (D + 1) + P₀ k)) ≤ (lg n + 2) ^ 3 * (2 * (E + S + S₀)) := Nat.mul_le_mul x3 (by rw [e]; omega)
  have x5 : 6048 * (lg n + 2) ^ 3 * (E + S) ≤ 6048 * (lg n + 2) ^ 3 * (E + S + S₀) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  calc _ ≤ 6048 * (lg n + 2) ^ 3 * (E + S + S₀) + (lg n + 2) ^ 3 * (2 * (E + S + S₀)) := Nat.add_le_add x5 x4
    _ = _ := by ring

/-- **P4, (15).** -/
def rowGood : {P // RowGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun n _ => 6050 * (lg n + 2) ^ 3 := by cheap
  refine ⟨P, fun ν _ R C Note κ φ D n d h c PG P₀ hR hC hc hd hn hh L hl hL => ?_⟩
  obtain ⟨h1, h2⟩ := rowT_good hR hC hc hd hn hh hl hL
  have h3 := h1.imp fun q w h => h.parts
  refine ⟨h3, ?_, h2.trans (Nat.mul_le_mul_right _ (hP n 0))⟩
  have := lines_few hR le_rfl (L := L) (i := fun q => q.i) (j₀ := fun q => q.j₀) (j₁ := fun q => q.j₁) (A := (rowT C R.g d h L).val.map fun w => w.runs) hL.order (fun q hq => ⟨(hL.mem q hq).1, (hL.mem q hq).2.2⟩) (List.forall₂_map_right_iff.2 (h3.imp fun q w h => h.1))
  rwa [List.map_map] at this

theorem joinWayT_spec {A : ℤ × ℤ × ℤ → List ℤ × List ν × ℤ → Prop} : ∀ {L : List (ℤ × ℤ × ℤ)} {W : List (Way ν)} (V : ℤ × ℤ × ℤ → ℤ), List.Forall₂ (fun x w => A x (x.1 :: w.low, default :: w.lowN, V x + headV w.runs)) L W →
    List.Forall₂ A L (rowPointsT.joinWayT L W (L.map V)).val ∧ (rowPointsT.joinWayT L W (L.map V)).cost = L.length + 1
  | [], [], V, .nil => ⟨by simp [rowPointsT.joinWayT], by simp [rowPointsT.joinWayT]⟩
  | x :: L, w :: W, V, .cons h1 h2 => by
    obtain ⟨g1, g2⟩ := joinWayT_spec V h2
    simp only [List.map_cons, rowPointsT.joinWayT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, g2, List.length_cons]
    exact ⟨.cons h1 g1, by omega⟩

/-- **P4 for points.** -/
def rowPointsGood : {P // RowPointsGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun n _ => 6058 * (lg n + 2) ^ 3 := by cheap
  refine ⟨P, fun ν _ R C Note old κ φ D n d h c PG P₀ hR hC hc hold hd hn hh L hl ord hL => ?_⟩
  set A := L.map fun x : ℤ × ℤ × ℤ => (⟨x.1, x.2.1, x.2.2, x.2.2⟩ : Req) with hA
  have Al : A.length = L.length := List.length_map _
  have hA' : R.Reqs A := by
    refine ⟨List.pairwise_map.2 (ord.imp fun h => h), fun q hq => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    obtain ⟨h1, h2⟩ := hL x hx
    obtain ⟨h3, h4⟩ := feas_iff.1 h2
    exact ⟨h3, h1, h4.1, le_rfl, h4.2⟩
  obtain ⟨h1, h4⟩ := rowT_good hR hC hc hd hn hh (by rwa [Al]) hA'
  set W := rowT C R.g d h A with hW
  have h1' : List.Forall₂ (fun (x : ℤ × ℤ × ℤ) w => x ∈ L ∧ (⟨x.1, x.2.1, x.2.2, x.2.2⟩ : Req).Ok R Note w) L W.val := forall₂_mem (List.forall₂_map_left_iff.1 h1)
  obtain ⟨j1, j2⟩ := joinWayT_spec (A := fun x a => ∃ p N, a.1 = x.1 :: p ∧ a.2.1 = default :: N ∧ R.IsPath x.1 x.2.2 p ∧ R.Noted Note x.1 p N ∧ a.2.2 = R.F R.g true x.1 x.2.2) (fun x => (old x.1 x.2.2).val) (h1'.imp fun x w h => by
    obtain ⟨hx, h⟩ := h
    obtain ⟨r1, ⟨r2, r3⟩, -⟩ := h.parts
    refine ⟨_, _, rfl, rfl, r2, r3, ?_⟩
    have e : headV w.runs = R.turn R.g x.1 x.2.2 := splits_head le_rfl r1.1
    show (old x.1 x.2.2).val + headV w.runs = _
    rw [e, (hold _ _ (hL x hx).2).1]
    unfold Row.turn; ring)
  have ev : (rowPointsT C old R.g d h L).val = (rowPointsT.joinWayT L W.val (L.map fun x => (old x.1 x.2.2).val)).val := by
    simp only [rowPointsT, val_bind, val_mapL, val_traverseL]; rfl
  have ec : (rowPointsT C old R.g d h L).cost = (L.length + 1) + (W.cost + (((L.map fun x => (old x.1 x.2.2).cost).sum + L.length + 1) + (L.length + 1))) := by
    have e : (rowPointsT C old R.g d h L).cost = (L.length + 1) + (W.cost + ((traverseL (fun x : ℤ × ℤ × ℤ => old x.1 x.2.2) L).cost + (rowPointsT.joinWayT L W.val (L.map fun x => (old x.1 x.2.2).val)).cost)) := by
      simp only [rowPointsT, cost_bind, val_mapL, cost_mapL, val_traverseL]; rfl
    rw [e, j2, cost_traverseL]
  refine ⟨by rw [ev]; exact j1, ?_⟩
  have h3 : (L.map fun x => (old x.1 x.2.2).cost).sum ≤ L.length * κ := by
    refine (List.sum_le_length_nsmul _ κ fun y hy => ?_).trans (by rw [List.length_map, smul_eq_mul])
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact (hold _ _ (hL x hx).2).2
  rw [Al] at h4
  set X := (κ + 1) * (φ + 1) * ((R.g + 1) * (L.length + D + 1)) + ∑ k ∈ Finset.range R.g, PG k + ∑ k ∈ Finset.range (R.g + 1), P₀ k with hX
  have h5 : (κ + 1) * (L.length + 1) ≤ X := by
    have : (κ + 1) * (L.length + 1) ≤ (κ + 1) * (φ + 1) * ((R.g + 1) * (L.length + D + 1)) := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) ((by omega : L.length + 1 ≤ L.length + D + 1).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    omega
  have h6 : (κ + 1) * (L.length + 1) = L.length * κ + L.length + κ + 1 := by ring
  have h7 : 8 * X ≤ 8 * (lg n + 2) ^ 3 * X := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
  have h8 : 6058 * (lg n + 2) ^ 3 * X = 6050 * (lg n + 2) ^ 3 * X + 8 * (lg n + 2) ^ 3 * X := by ring
  refine le_trans ?_ (Nat.mul_le_mul_right X (hP n 0))
  show _ ≤ 6058 * (lg n + 2) ^ 3 * X
  rw [ec, h8]
  omega

end RangeLIS.Curve.Pass
