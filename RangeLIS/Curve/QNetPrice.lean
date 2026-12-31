import RangeLIS.Curve.QNetGood

/-!
# P6, second row of (17): the final screen, its masks and its price

**Paper:** `lem:row-screen`, `cor:row-long`.  `net_screen_good` belongs to `lem:row-screen`.

**`net_screen_good`**: `NetScreenGood`.  **`netMasks`**: "for a physical leg the exterior mask hypothesis is paper 2, event-mask".  **`netPrice`**: the numbers of (17), second row.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Net

open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.PaperText.Below
open DynLIS.CubeOuter (Price lg)

/-- Boxes before the compression, and the compression, in one price: `l = lg n`, `Y` the price of a path and of its places, `F` flags. -/
theorem thin_price {l m h κ κp κt ρp e e' k nr t a K : ℕ} {n : ℕ} (hl : l = lg n) (h1 : 1 ≤ l) (he : e ≤ l + 2) (he' : e' ≤ l + 3) :
    thinκ e' ≤ 3000 * l ^ 2 ∧ thinρ e' (netκ m κ κp κt n e) (nr + 2 * k + 2 * K) (netρ h κ κt ρp n k nr t a) ≤
      3000 * l ^ 2 * ((nr + 2 * k + 2 * K + 1) * (κp + (m + 1) * (κt + κ + 1)) + ρp + t + (κ + 1) * ((h + 1) * (a + 1))) := by
  have l2 : l ≤ l ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ h1
  have ll : 1 ≤ l ^ 2 := h1.trans l2
  constructor
  · have : (e' + 1) * (e' + 1) ≤ 25 * l ^ 2 := by
      calc _ ≤ (5 * l) * (5 * l) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
    unfold thinκ; omega
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = κp + (m + 1) * (κt + κ + 1) := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F, F = nr + 2 * k + 2 * K := ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = (κ + 1) * ((h + 1) * (a + 1)) := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R, R = (F + 1) * Y + ρp + t + Z := ⟨_, rfl⟩
    have y0 : (m + 1) * (κt + κ + 1) ≤ Y := by omega
    have y1 : (κt + 1) * (m + 1) ≤ Y := le_trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)) y0
    have y2 : κ + 1 ≤ Y := le_trans (by omega) ((Nat.le_mul_of_pos_left (κt + κ + 1) (Nat.succ_pos m)).trans y0)
    have y3 : κt + 1 ≤ Y := (Nat.le_mul_of_pos_right _ (Nat.succ_pos m)).trans y1
    have b1 : (κt + 8 * l + 38) * (m + 1) ≤ 46 * (l * Y) := by
      have q : κt + 8 * l + 38 ≤ 46 * l * (κt + 1) := by have : κt ≤ l * κt := Nat.le_mul_of_pos_left _ h1; have : 46 * l * (κt + 1) = 46 * (l * κt) + 46 * l := by ring
                                                         omega
      calc _ ≤ 46 * l * (κt + 1) * (m + 1) := Nat.mul_le_mul_right _ q
        _ = 46 * (l * ((κt + 1) * (m + 1))) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ y1)
    have b2 : 3 * κ + e * (κ + 1) + 30 ≤ 36 * (l * Y) := by
      have q1 : (e + 33) * (κ + 1) ≤ 36 * l * Y := Nat.mul_le_mul (by omega) y2
      have q2 : (e + 33) * (κ + 1) = e * (κ + 1) + 33 * κ + 33 := by ring
      have q3 : 36 * l * Y = 36 * (l * Y) := by ring
      omega
    have b3 : 8 * κp ≤ 8 * (l * Y) := Nat.mul_le_mul_left _ (le_trans (by omega : κp ≤ Y) (Nat.le_mul_of_pos_left _ h1))
    have K1 : netκ m κ κp κt n e ≤ 90 * (l * Y) := by unfold netκ; rw [← hl]; omega
    have r1 : (F + 1) * Y ≤ R := by omega
    have R1 : netρ h κ κt ρp n k nr t a ≤ 63 * (l * R) := by
      have c1 : (4 * l + κt + 30) * k ≤ 34 * (l * ((F + 1) * Y)) := by
        have q : 4 * l + κt + 30 ≤ 34 * l * Y := by
          have q1 : 34 * l * (κt + 1) ≤ 34 * l * Y := Nat.mul_le_mul_left _ y3
          have q2 : 34 * l * (κt + 1) = 34 * (l * κt) + 34 * l := by ring
          have : κt ≤ l * κt := Nat.le_mul_of_pos_left _ h1
          omega
        calc _ ≤ 34 * l * Y * (F + 1) := Nat.mul_le_mul q (by omega)
          _ = _ := by ring
      have c2 : nr ≤ l * ((F + 1) * Y) := le_trans (le_trans (by omega : nr ≤ F + 1) (Nat.le_mul_of_pos_right _ (by omega))) (Nat.le_mul_of_pos_left _ h1)
      have c3 : ρp ≤ l * ρp := Nat.le_mul_of_pos_left _ h1
      have c4 : t ≤ l * t := Nat.le_mul_of_pos_left _ h1
      have c5 : l * R = l * ((F + 1) * Y) + l * ρp + l * t + l * Z := by rw [hR]; ring
      have c6 : 20 * lg n * ((κ + 1) * ((h + 1) * (a + 1))) = 20 * (l * Z) := by rw [← hl, hZ]; ring
      unfold netρ; rw [c6, ← hl]; omega
    rw [← hF, ← hY, ← hZ, ← hR]
    generalize netκ m κ κp κt n e = A at K1 ⊢
    generalize netρ h κ κt ρp n k nr t a = V at R1 ⊢
    have yF : F + 1 ≤ (F + 1) * Y := Nat.le_mul_of_pos_right _ (by omega)
    have s1 : A * (2 * F + 2) ≤ 180 * (l * R) := by
      calc _ ≤ 90 * (l * Y) * (2 * F + 2) := Nat.mul_le_mul_right _ K1
        _ = 180 * (l * ((F + 1) * Y)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ r1)
    have s2 : 16 * F + 13 ≤ 16 * (l * R) := by
      have : R ≤ l * R := Nat.le_mul_of_pos_left _ h1
      omega
    have s3 : (e' + 1) * (A * (2 * F + 2) + V + 16 * F + 13) ≤ 1295 * (l ^ 2 * R) := by
      calc _ ≤ (5 * l) * (259 * (l * R)) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
    have s4 : A * ((e' + 1) * F + 1) ≤ 450 * (l ^ 2 * R) := by
      have q : (e' + 1) * F + 1 ≤ 5 * l * (F + 1) := by
        have : (e' + 1) * F ≤ 5 * l * F := Nat.mul_le_mul_right _ (by omega)
        have : 5 * l * (F + 1) = 5 * l * F + 5 * l := by ring
        omega
      calc _ ≤ 90 * (l * Y) * (5 * l * (F + 1)) := Nat.mul_le_mul K1 q
        _ = 450 * (l ^ 2 * ((F + 1) * Y)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ r1)
    have s5 : V ≤ 63 * (l ^ 2 * R) := R1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ l2))
    have e1 : 3000 * l ^ 2 * R = 3000 * (l ^ 2 * R) := by ring
    unfold thinρ; rw [e1]
    omega

/-- **(17), second row, for boxes of differences between two dates.** -/
theorem net_screen_good : NetScreenGood ⟨3000, 2⟩ := by
  intro ν _ N P Note W h m κ κp κt ρp K n e e' NR τ _ hS T F ρ
  have base : (⟨netValuesT W, netBoxesT W e⟩ : Screen).Good (full N.shape.lo (N.shape.hi - 1) N.d (N.shape.stop - 1)) (wide N.shape (gap fun s => N.last (P s))) (netκ m κ κp κt n e) F (netρ h κ κt ρp n T.length (T.map NR).sum (T.map τ).sum W.log.val.length) :=
    ⟨fun L hL o => values_good hS hL o _ _ _ _, fun L hL o => boxes_good hS hL o⟩
  have he' : 2 * (N.shape.hi - 1 - N.shape.lo) + 2 * (N.shape.stop - 1 - N.d) + 1 ≤ 2 ^ e' := by
    have := hS.axes.1
    show 2 * (N.n₁ + 1 - 1 - N.a) + 2 * (N.e + 1 - 1 - N.d) + 1 ≤ _
    omega
  obtain ⟨p1, p2⟩ := thin_price (l := lg n) (m := m) (h := h) (κ := κ) (κp := κp) (κt := κt) (ρp := ρp) (k := T.length) (nr := (T.map NR).sum) (t := (T.map τ).sum) (a := W.log.val.length) (K := K) rfl (lg_one_le n) hS.names.2 hS.axes.2
  have u : (⟨3000, 2⟩ : Price).unit n 0 = 3000 * lg n ^ 2 := by unfold Price.unit; ring
  have := (thinScreen_good base he').looser (κ' := (⟨3000, 2⟩ : Price).unit n 0) (φ' := F) (ρ' := ρ) (by rw [u]; exact p1) le_rfl (by
    show _ ≤ (⟨3000, 2⟩ : Price).unit n 0 * _
    rw [u]; exact p2)
  exact ⟨this, Screen.Good.narrow (adm_low hS.net) this⟩

/-- **The exterior masks.** -/
theorem netMasks : NetMasks := by
  intro N h m P es hN one ok
  have fan : Low.Fan N.shape N.v N.z :=
    ⟨fun _ _ => rfl, fun i r => (linked_bounds (hN.route i r.1 (Int.lt_add_one_iff.1 r.2))).1, fun i i' r r' q => (hN.order i i' r.1 q (Int.lt_add_one_iff.1 r'.2)).symm⟩
  have := fan.near (w := (N.v N.n₁).1) (d := N.d) (e₁ := N.e) (fun i r => ⟨(hN.order i N.n₁ r.1 (Int.lt_add_one_iff.1 r.2) le_rfl).2, (hN.labels i r.1 (Int.lt_add_one_iff.1 r.2)).1⟩) rfl es P one ok
  exact this.masks

/-- **The numbers of (17), second row.** -/
theorem netPrice : NetPrice := by
  intro U X h B D a K m κ κp κt ρp SP T NR τ c PR hU hX hh ha hK hm hκ hκt hκp hρp hT hc hr F
  have sums : (T.map NR).sum ≤ X * (T.map c).sum ∧ (T.map τ).sum ≤ U * (X * ((T.map c).sum + T.length) + (T.map PR).sum) := by
    clear hT hc F
    induction T with
    | nil => simp
    | cons r T ih =>
      obtain ⟨i1, i2⟩ := ih fun r' h' => hr r' (List.mem_cons_of_mem _ h')
      obtain ⟨g1, g2⟩ := hr r List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      refine ⟨(Nat.add_le_add g1 i1).trans (by rw [← Nat.mul_add]), (Nat.add_le_add g2 i2).trans (le_of_eq (by ring))⟩
  obtain ⟨s1, s2⟩ := sums
  obtain ⟨G, hG⟩ : ∃ G, G = h * a := ⟨_, rfl⟩
  rw [← hG] at hT hc ⊢
  have aG : a ≤ G := hG ▸ Nat.le_mul_of_pos_left _ hh
  have GX : G ≤ X * G := Nat.le_mul_of_pos_left _ hX
  have hF : F ≤ 5 * (X * G) := by
    have : X * (T.map c).sum ≤ X * G := Nat.mul_le_mul_left _ hc
    show (T.map NR).sum + 2 * T.length + 2 * K ≤ _
    omega
  refine ⟨hF.trans (le_of_eq (by ring)), ?_⟩
  obtain ⟨E, hE⟩ : ∃ E, E = X ^ 2 * h * (B * (D + 1)) := ⟨_, rfl⟩
  have hB : 1 ≤ B := by omega
  have XX : X ≤ X ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hX
  have m1 : (F + 1) * (κp + (m + 1) * (κt + κ + 1)) ≤ 15 * (U * E) := by
    have q1 : F + 1 ≤ 5 * (X * (h * (D + 1))) := by
      have : X * (h * (D + 1)) = X * (h * D) + X * h := by ring
      have : X * G ≤ X * (h * D) := hG ▸ Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha)
      have : 1 ≤ X * h := Nat.mul_pos hX hh
      omega
    have q2 : (m + 1) * (κt + κ + 1) ≤ B * (2 * (U * X)) := Nat.mul_le_mul hm (by have : U ≤ U * X := Nat.le_mul_of_pos_right _ hX; omega)
    calc _ ≤ 5 * (X * (h * (D + 1))) * (U * (X * B) + B * (2 * (U * X))) := Nat.mul_le_mul q1 (Nat.add_le_add hκp q2)
      _ = 15 * (U * (X ^ 2 * h * (B * (D + 1)))) := by ring
      _ = _ := by rw [hE]
  have m2 : ρp ≤ U * E + U * SP := by
    refine hρp.trans ?_
    rw [Nat.mul_add]
    refine Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _
    rw [hE]; exact Nat.mul_le_mul_right _ (XX.trans (Nat.le_mul_of_pos_right _ hh))
  have small : X * G ≤ E := by
    rw [hE, hG]
    calc X * (h * a) ≤ X ^ 2 * (h * (B * (D + 1))) := Nat.mul_le_mul XX (Nat.mul_le_mul_left _ (ha.trans ((Nat.le_succ D).trans (Nat.le_mul_of_pos_left _ hB))))
      _ = _ := by ring
  have m3 : (T.map τ).sum ≤ 2 * (U * E) + U * (T.map PR).sum := by
    have q : X * ((T.map c).sum + T.length) ≤ 2 * E := by
      have q1 : X * ((T.map c).sum + T.length) ≤ X * (2 * G) := Nat.mul_le_mul_left _ (by omega)
      have q2 : X * (2 * G) = 2 * (X * G) := by ring
      omega
    calc _ ≤ U * (2 * E + (T.map PR).sum) := s2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right q _))
      _ = _ := by ring
  have m4 : (κ + 1) * ((h + 1) * (a + 1)) ≤ 2 * (U * E) := by
    have q : (h + 1) * (a + 1) ≤ 2 * E := by
      calc _ ≤ (2 * h) * (D + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (2 * h) * (X ^ 2 * (B * (D + 1))) := Nat.mul_le_mul_left _ (((Nat.le_mul_of_pos_left _ hB)).trans (Nat.le_mul_of_pos_left _ (by positivity)))
        _ = _ := by rw [hE]; ring
    calc _ ≤ U * (2 * E) := Nat.mul_le_mul hκ q
      _ = _ := by ring
  calc _ ≤ U * (20 * (U * E) + U * (SP + (T.map PR).sum)) := Nat.mul_le_mul_left _ (by rw [Nat.mul_add U SP]; omega)
    _ = 20 * (U ^ 2 * E) + U ^ 2 * (SP + (T.map PR).sum) := by ring
    _ ≤ 40 * (U ^ 2 * E) + U ^ 2 * (SP + (T.map PR).sum) := by omega
    _ = _ := by rw [hE]; ring

def netScreenGood : {Q // NetScreenGood Q} := ⟨_, net_screen_good⟩

end RangeLIS.Curve.Net
