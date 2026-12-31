import RangeLIS.Curve.QRowDefs

/-!
# P6, first row: a row is a product of S2, and the screen is right

**Paper:** `lem:row-screen`, `cor:row-long`, `thm:two-dates`.

`Twin.value`, `Twin.joined`: the profiles at the last cut are the values of the product of the family and the groups, on the domain `l_i ≤ j ≤ e`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

namespace Twin

variable {T : Twin} {D : ℕ}

theorem joined (h : ∀ s, (T.row s).Good D) (i j : ℤ) : Joined T.factor (T.g + 1) i j ↔ T.shape.Feas i j := by
  constructor
  · rintro ⟨Q, ⟨h0, h1⟩, hw⟩
    have h2 := hw 0 (Nat.succ_pos _)
    rw [h0] at h2
    have h3 := (prefix_le (s := true) h h2.1 h0 T.g le_rfl hw).1
    rw [h1] at h3
    exact (feas_iff (R := T.row true) (k := 0)).2 ⟨h2.1, h3⟩
  · intro hf
    obtain ⟨p, hp⟩ := path_exists (T.row true) (i := i) (j := j) hf.2.1
    exact ⟨_, path_walk h hf hp⟩

theorem value (h : ∀ s, (T.row s).Good D) : Value T.factor (T.g + 1) T.last := by
  intro s i j hj
  have hf := (joined h i j).1 hj
  obtain ⟨p, hp⟩ := path_exists (T.row s) (i := i) (j := j) hf.2.1
  have pw := path_walk h hf hp
  refine ⟨⟨_, pw, ?_⟩, ?_⟩
  · rw [path_sum h hf hp T.g le_rfl]
    have : cut i p (T.g + 1) = j := pw.1.2
    rw [this]; rfl
  · rintro v ⟨Q, ⟨⟨h0, h1⟩, hw⟩, rfl⟩
    have h2 := hw 0 (Nat.succ_pos _)
    rw [h0] at h2
    have h3 := (prefix_le (s := s) h h2.1 h0 T.g le_rfl hw).2
    rw [h1] at h3
    exact h3

theorem shape_good (h : ∀ s, (T.row s).Good D) : T.shape.Good := by
  have hc : ∀ i i', T.a ≤ i → i ≤ i' → i' ≤ T.n₁ → T.d ≤ T.l i ∧ T.l i ≤ T.l i' ∧ T.l i' ≤ T.e := (h true).clip
  exact ⟨fun s t hs ht st => (hc s t hs.1 st (Int.lt_add_one_iff.1 ht.2)).2.1, fun z hz => Int.lt_add_one_iff.2 (hc z z hz.1 le_rfl (Int.lt_add_one_iff.1 hz.2)).2.2⟩

end Twin

/-- Larger prices and more flags. -/
theorem _root_.RangeLIS.Curve.Screen.Good.looser {Q : Screen} {S : Shape} {D : Mat} {κ κ' φ φ' ρ ρ' : ℕ} (h : Q.Good S D κ φ ρ) (h1 : κ ≤ κ') (h2 : φ ≤ φ') (h3 : ρ ≤ ρ') : Q.Good S D κ' φ' ρ' :=
  ⟨fun L hL o => ⟨(h.points L hL o).1, (h.points L hL o).2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h1) h3)⟩,
    fun L hL o => ⟨(h.test L hL o).1, (h.test L hL o).2.1.trans h2, (h.test L hL o).2.2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h1) h3)⟩⟩

theorem lg_pos (n : ℕ) : 1 ≤ lg n := Nat.succ_le_succ (Nat.zero_le _)

/-- **(17), first row, boxes.** -/
def rowScreenGood : {P // RowScreenGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun n _ => 200 * (lg n + 7) ^ 2 * (walkGood.1.unit n 0 + 1) := by cheap
  refine ⟨P, fun ν _ R C Note low old test κ φ κt D K n d h e e' c PG P₀ N τ H => ?_⟩
  intro g F X ρ
  have hR' : ∀ s, ((Twin.of R).row s).Good D := fun s => H.twins.good (H.rows s)
  obtain ⟨can, hW⟩ := walker_good H.twins H.rows H.crews H.events H.plain H.low H.old H.size.1 H.size.2 H.pairs.1 H.pairs.2 H.price H.tests
  have gS : ((R false).shape 0).Good := Twin.shape_good hR'
  have hc : ∀ x, ((R false).shape 0).Row x → (R false).d ≤ ((R false).shape 0).adm x := fun x hx => ((hR' true).clip x x hx.1 le_rfl (Int.lt_add_one_iff.1 hx.2)).1
  have key := longScreen_good (Twin.factor_good hR') (Twin.value hR') gS (Twin.joined hR') hc H.masks (e := e) (by
    have := H.names.1
    show (R false).n₁ + 1 - (R false).a 0 ≤ 2 ^ e
    omega) hW (g := e') (by
    have := H.axes.1
    show 2 * ((R false).n₁ + 1 - 1 - (R false).a 0) + 2 * ((R false).e + 1 - 1 - (R false).d) + 1 ≤ 2 ^ e'
    linarith)
  have hu := hP n 0
  dsimp only at hu
  set U := walkGood.1.unit n 0 with hU
  set V := P.unit n 0 with hV
  set l := lg n with hl
  have he := H.names.2
  have he' := H.axes.2
  have p1 : thinκ e' ≤ V := by
    refine le_trans ?_ hu
    have a1 : (e' + 1) * (e' + 1) ≤ (l + 7) * (l + 7) := Nat.mul_le_mul (by omega) (by omega)
    have a2 : 200 * (l + 7) ^ 2 ≤ 200 * (l + 7) ^ 2 * (U + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    unfold thinκ; nlinarith
  have p2 : thinρ e' (prodκ (g + 1) e κt (U * ((κ + 1) * (φ + 1) * (g + 1)))) F (prodρ (g + 1) (U * ((κ + 1) * (φ + 1) * ((g + 1) * (D + 1)) + ∑ k ∈ Finset.range g, PG k + ∑ k ∈ Finset.range (g + 1), P₀ k)) τ) ≤ ρ := by
    set A := (g + 1) * (κt + 1 + X) with hA
    set B := X * ((g + 1) * (D + 1)) + ∑ k ∈ Finset.range g, PG k + ∑ k ∈ Finset.range (g + 1), P₀ k with hB
    set st := ∑ k ∈ Finset.range (g + 1), τ k with hst
    have hg1 : 1 ≤ g + 1 := Nat.succ_pos _
    have hA1 : κt + 1 ≤ A := (Nat.le_add_right _ X).trans (Nat.le_mul_of_pos_left _ hg1)
    -- the price of one member of a compressed list
    have b1 : prodκ (g + 1) e κt (U * ((κ + 1) * (φ + 1) * (g + 1))) ≤ (l + 40) * (U + 1) * A := by
      have x1 : (g + 1) * (κt + 4) ≤ 4 * A := by
        have : κt + 4 ≤ 4 * (κt + 1 + X) := by omega
        calc _ ≤ (g + 1) * (4 * (κt + 1 + X)) := Nat.mul_le_mul_left _ this
          _ = _ := by rw [hA]; ring
      have x2 : e * (κt + 1) ≤ (l + 2) * A := Nat.mul_le_mul he hA1
      have x3 : 8 * (U * ((κ + 1) * (φ + 1) * (g + 1))) ≤ 8 * (U * A) := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
        rw [hA, Nat.mul_comm (g + 1)]
        exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
      have x4 : 3 * κt + 24 ≤ 24 * A := by omega
      have x5 : (l + 40) * (U + 1) * A = (l + 40) * A + (l + 40) * (U * A) := by ring
      have x6 : 8 * (U * A) ≤ (l + 40) * (U * A) := Nat.mul_le_mul_right _ (by omega)
      have x7 : (l + 40) * A = 4 * A + (l + 2) * A + 34 * A := by ring
      unfold prodκ; omega
    have b2 : prodρ (g + 1) (U * B) τ ≤ 8 * ((U + 1) * (B + st)) := by
      have x1 : (U + 1) * (B + st) = U * B + (B + st + U * st) := by ring
      show 8 * (U * B) + st ≤ _
      omega
    set k₀ := prodκ (g + 1) e κt (U * ((κ + 1) * (φ + 1) * (g + 1)))
    set r₀ := prodρ (g + 1) (U * B) τ
    have b3 : thinρ e' k₀ F r₀ ≤ (l + 7) * (4 * (k₀ * (F + 1)) + 3 * r₀ + 16 * (F + 1)) := by
      have y1 : (e' + 1) * (k₀ * (2 * F + 2) + r₀ + 16 * F + 13) ≤ (l + 4) * (2 * (k₀ * (F + 1)) + r₀ + 16 * (F + 1)) := by
        have : k₀ * (2 * F + 2) = 2 * (k₀ * (F + 1)) := by ring
        exact Nat.mul_le_mul (by omega) (by omega)
      have y2 : (e' + 1) * F + 1 ≤ (l + 4) * (F + 1) := by
        have : (e' + 1) * F ≤ (l + 4) * F := Nat.mul_le_mul_right _ (by omega)
        have : (l + 4) * (F + 1) = (l + 4) * F + (l + 4) := by ring
        omega
      have y3 : k₀ * ((e' + 1) * F + 1) ≤ (l + 4) * (k₀ * (F + 1)) := by
        calc _ ≤ k₀ * ((l + 4) * (F + 1)) := Nat.mul_le_mul_left _ y2
          _ = _ := by ring
      have y4 : (l + 7) * (4 * (k₀ * (F + 1)) + 3 * r₀ + 16 * (F + 1)) = (l + 4) * (2 * (k₀ * (F + 1)) + r₀ + 16 * (F + 1)) + 2 * ((l + 4) * (k₀ * (F + 1))) + (2 * ((l + 4) * r₀) + 3 * (4 * (k₀ * (F + 1)) + 3 * r₀ + 16 * (F + 1))) := by ring
      unfold thinρ; omega
    have hFA : F + 1 ≤ (F + 1) * A := Nat.le_mul_of_pos_right _ (by omega)
    have b4 : k₀ * (F + 1) ≤ (l + 40) * (U + 1) * ((F + 1) * A) := by
      calc _ ≤ (l + 40) * (U + 1) * A * (F + 1) := Nat.mul_le_mul_right _ b1
        _ = _ := by ring
    have b5 : 4 * (k₀ * (F + 1)) + 3 * r₀ + 16 * (F + 1) ≤ 28 * (l + 7) * (U + 1) * ((F + 1) * A + (B + st)) := by
      have z1 : 16 * (F + 1) ≤ 16 * ((U + 1) * ((F + 1) * A)) := Nat.mul_le_mul_left _ (hFA.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      have z2 : 28 * (l + 7) * (U + 1) * ((F + 1) * A + (B + st)) = (28 * l + 196) * ((U + 1) * ((F + 1) * A)) + (28 * l + 196) * ((U + 1) * (B + st)) := by ring
      have z3 : (l + 40) * (U + 1) * ((F + 1) * A) = (l + 40) * ((U + 1) * ((F + 1) * A)) := by ring
      have z4 : 4 * ((l + 40) * ((U + 1) * ((F + 1) * A))) + 16 * ((U + 1) * ((F + 1) * A)) ≤ (28 * l + 196) * ((U + 1) * ((F + 1) * A)) := by
        have : 4 * ((l + 40) * ((U + 1) * ((F + 1) * A))) + 16 * ((U + 1) * ((F + 1) * A)) = (4 * l + 176) * ((U + 1) * ((F + 1) * A)) := by ring
        rw [this]; exact Nat.mul_le_mul_right _ (by omega)
      have z5 : 3 * (8 * ((U + 1) * (B + st))) ≤ (28 * l + 196) * ((U + 1) * (B + st)) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    refine b3.trans ((Nat.mul_le_mul_left _ b5).trans ?_)
    have e1 : (l + 7) * (28 * (l + 7) * (U + 1) * ((F + 1) * A + (B + st))) = 28 * (l + 7) ^ 2 * (U + 1) * ((F + 1) * A + (B + st)) := by ring
    have e2 : ρ = V * ((F + 1) * A + (B + st)) := by
      show V * ((F + 1) * A + X * ((g + 1) * (D + 1)) + ∑ k ∈ Finset.range g, PG k + ∑ k ∈ Finset.range (g + 1), P₀ k + st) = _
      rw [hB]; ring
    rw [e1, e2]
    refine Nat.mul_le_mul_right _ (le_trans ?_ hu)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have big : (rowScreenT C low old test g d h e e').Good (rect ((R false).shape 0) (R false).d) (wide ((R false).shape 0) (gap (Twin.of R).last)) V F ρ :=
    key.looser p1 le_rfl p2
  exact ⟨big, big.narrow hc⟩

end RangeLIS.Curve.Pass
