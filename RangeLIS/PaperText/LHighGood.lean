import RangeLIS.PaperText.LHigh

/-!
# The contract of a high rectangle, for any small piece

`highA_good`: start `u(m_* + R·R⁶)`, an event in the span `uS` on average, a query `uS`, with `u = 60000 k²` for `k = kitPrice`.  `highA_query`: a query takes only **`u R³`** steps (a section of an earlier version of the text: "It is found in `Õ(R³)` time").
-/

namespace RangeLIS.PaperText.Below.All
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf (layersS layersS_spec layersS_cost Entry)
open RangeLIS.BelowHalf.Piece (PieceOps PieceInv PieceGood)
open RangeLIS.BelowHalf.Frame (Ctx unit Born side_pos small_R TermGood)
open RangeLIS.BelowHalf.Route (four_eq)
open RangeLIS.BelowHalf.Odds (gridN)
open RangeLIS.BelowHalf.Scale (side)
open DynLIS.CubeOuter (Price)

variable {a c : ℕ} {C : Ctx a c} {s t : ℕ} {en : Entry} {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {V : PieceInv ι γ τ ν} {Pr : Price} {φ : ℕ} {x : (ℤ × ℤ) × List (TPair Twin (VerO ι γ) (NmO ν))}

/-! ### Prices, with `u ≥ κ` and `u ≥ Q + 1` -/

section prices
variable {u κ m s Q g b : ℕ}

theorem high_build_price' (hu : κ ≤ u) (k3 : 3 ≤ κ) (hQ : Q ≤ u) (hs : 1 ≤ s) (hg : g ≤ 45 * u * (m + 1))
    (hb : b ≤ (122 * κ * (m + 15 * s ^ 3 * s ^ 4) + 4032 * s ^ 4 + 1) * Q + 1) : g + b ≤ 60000 * u ^ 2 * (m + s * s ^ 6) := by
  refine high_build_price hu k3 hQ hs hg (hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _)) ?_) 1)) 1))
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
  · have : 4030 * (2 * s) ^ 4 = 64480 * s ^ 4 := by ring
    omega

theorem high_edit_price' (hu : κ ≤ u) (k3 : 3 ≤ κ) (hQ : Q ≤ u) (hs : 1 ≤ s) : (3480 * κ * s ^ 4 + 1) * Q + 1 ≤ 60000 * u ^ 2 * s ^ 4 := by
  refine le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) 1)) 1) (high_edit_price hu k3 hQ hs)

theorem high_ask_price' (hu : κ ≤ u) (k3 : 3 ≤ κ) (hQ : Q ≤ u) (hs : 1 ≤ s) : (s ^ 3 * (2 * κ + 3) + 4) * Q + 1 ≤ 60000 * u ^ 2 * s ^ 3 := by
  have t0 : 1 ≤ s ^ 3 := Nat.pow_pos hs
  generalize s ^ 3 = T at *
  have a1 : u ≤ u ^ 2 * T := (Nat.le_self_pow (by norm_num) u).trans (Nat.le_mul_of_pos_right _ t0)
  calc _ ≤ (T * (3 * u) + 4) * u + 1 := Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 4) hQ) 1
    _ = 3 * (u ^ 2 * T) + 4 * u + 1 := by ring
    _ ≤ 60000 * (u ^ 2 * T) := by omega
    _ = _ := by ring

end prices

/-! ### The operations -/

theorem highA_build (hV : PieceGood O V Pr) (h : Born C s en) (hk : en.term.kind = .high) (hs : s ≤ C.zs.length) {u : ℕ}
    (hu : kitPrice Pr (gridN C.n) C.ws.length ≤ u) (hQ : C.ws.length + 1 ≤ u) : let r := (highA O).build C.env en
    HighA V Pr C s s en r.val 0 ∧ r.cost ≤ 60000 * u ^ 2 * (en.pts.length + side C.n * side C.n ^ 6) := by
  intro r
  let one := layerA O C.env en.term.l en.term.w (en.pts.map half)
  have made : ∀ vs ∈ (layersS 256 C.ws en.pts).val.2, RowsAt V Pr C s s en.term.l en.term.w vs (one vs).val 0 ∧
      (one vs).cost ≤ 122 * kitPrice Pr (gridN C.n) C.ws.length * (en.pts.length + 15 * side C.n ^ 3 * side C.n ^ 4) + 4032 * side C.n ^ 4 := fun vs hv => layerA_spec hV h hk hs hv
  have ev : r.val = ((en.term.l, en.term.w), (layersS 256 C.ws en.pts).val.2.map fun vs => (one vs).val) := by
    simp only [r, highA, val_bind, val_pure, val_traverseL, val_mapL, one]; rfl
  have ec : r.cost = (layersS 256 C.ws en.pts).cost + ((en.pts.length + 1) + (traverseL one (layersS 256 C.ws en.pts).val.2).cost) := by
    simp only [r, highA, cost_bind, cost_pure, Nat.add_zero, val_mapL, cost_mapL, one]; rfl
  refine ⟨by rw [ev]; exact ⟨⟨h, hk⟩, ⟨le_rfl, Nat.le_add_right _ _, hs⟩, rfl, 0, le_rfl, .build fun vs hv => (made vs hv).1⟩, ?_⟩
  have k3 : 2 * DynLIS.CubeOuter.lg (gridN C.n) + 3 ≤ kitPrice Pr (gridN C.n) C.ws.length := Nat.le_add_left _ _
  have g := layersS_cost (B := 256) (N := gridN C.n) (h.size.trans (by unfold gridN; omega)) C.ws
  have g' : (layersS 256 C.ws en.pts).cost + (en.pts.length + 1) ≤ 45 * u * (en.pts.length + 1) := by
    refine (Nat.add_le_add_right g _).trans ?_
    calc _ = (40 * DynLIS.CubeOuter.lg (gridN C.n) + 5 * C.ws.length + 1) * (en.pts.length + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have b := cost_traverseL_le one _ _ fun vs hv => (made vs hv).2
  rw [layers_len h] at b
  rw [ec, ← Nat.add_assoc]
  exact high_build_price' hu (by omega) (by omega) (side_pos _) g' b

theorem highA_keep (hV : PieceGood O V Pr) (H : HighA V Pr C s t en x φ) (hE : t < s + side C.n ^ 5) (ht : t < C.zs.length) (see : ¬ en.term.Sees C.zs[t].head.2) : HighA V Pr C s (t + 1) en x φ := by
  obtain ⟨φ', f1, f2⟩ := H.rows
  obtain ⟨φ₁, g1, g2⟩ := AllAt.keep (A' := RowsAt V Pr C s (t + 1) en.term.l en.term.w) (fun vs hv p ψ hp => by
    obtain ⟨ψ', a1, a2⟩ := rows_event hV H.born.1 H.born.2 H.dates.1 ht hv hp
    have out : ¬ (en.term.l < (half C.zs[t].head).2 ∧ (half C.zs[t].head).2 ≤ en.term.w) := see
    rw [twoEv_out _ _ _ _ out] at a1 a2
    rw [ite_eq_right see] at a2
    exact ⟨ψ', (Nat.le_add_left _ _).trans a2, a1⟩) f2
  exact ⟨H.born, ⟨by have := H.dates; omega, by omega, ht⟩, H.span, φ₁, g1.trans f1, g2⟩

theorem highA_edit (hV : PieceGood O V Pr) (H : HighA V Pr C s t en x φ) (hE : t < s + side C.n ^ 5) (ht : t < C.zs.length) (see : en.term.Sees C.zs[t].head.2) {u : ℕ}
    (hu : kitPrice Pr (gridN C.n) C.ws.length ≤ u) (hQ : C.ws.length + 1 ≤ u) : let r := (highA O).edit C.env x C.zs[t].head C.zs[t].fill
    ∃ φ', HighA V Pr C s (t + 1) en r.val φ' ∧ r.cost + φ' ≤ φ + 60000 * u ^ 2 * side C.n ^ 4 := by
  intro r
  obtain ⟨φ', f1, f2⟩ := H.rows
  let one := fun p : TPair Twin (VerO ι γ) (NmO ν) => twoEv (kitE O C.env) (side C.n ^ 4) (nY C) en.term.l en.term.w (xP C) p (half C.zs[t].head) C.zs[t].fill
  obtain ⟨φ₁, g1, g2⟩ := AllAt.edit (g := one) (A' := RowsAt V Pr C s (t + 1) en.term.l en.term.w) (k := 3480 * kitPrice Pr (gridN C.n) C.ws.length * side C.n ^ 4) (fun vs hv p ψ hp => by
    have := rows_event hV H.born.1 H.born.2 H.dates.1 ht hv hp
    rwa [ite_eq_left see] at this) f2
  have ev : r.val = (x.1, (traverseL one x.2).val) := by
    simp only [r, highA, val_bind, val_pure, one, lastS_eq, ← four_eq, H.span]; rfl
  have ec : r.cost = (traverseL one x.2).cost := by
    simp only [r, highA, cost_bind, cost_pure, Nat.add_zero, one, lastS_eq, ← four_eq, H.span]; rfl
  have k3 : 2 * DynLIS.CubeOuter.lg (gridN C.n) + 3 ≤ kitPrice Pr (gridN C.n) C.ws.length := Nat.le_add_left _ _
  refine ⟨φ₁, by rw [ev]; exact ⟨H.born, ⟨by have := H.dates; omega, by omega, ht⟩, H.span, φ₁, le_rfl, g1⟩, ?_⟩
  rw [layers_len H.born.1] at g2
  have p := high_edit_price' hu (by omega) (show C.ws.length ≤ u by omega) (side_pos C.n)
  rw [ec]
  omega

/-- **A query in a high rectangle**: right, and in `Õ(R³)` steps. -/
theorem highA_query (hV : PieceGood O V Pr) (H : HighA V Pr C s t en x φ) {i j : ℤ} (hij : en.term.Has i j) {u : ℕ}
    (hu : kitPrice Pr (gridN C.n) C.ws.length ≤ u) (hQ : C.ws.length + 1 ≤ u) : let r := (highA O).ask C.env x i j
    r.val = C.H t i j ∧ r.cost ≤ 60000 * u ^ 2 * side C.n ^ 3 := by
  intro r
  obtain ⟨φ', f1, f2⟩ := H.rows
  obtain ⟨d1, d2, d3⟩ := H.dates
  obtain ⟨g1, g2, g3, g4⟩ := askRows_spec hV H.born.1 H.born.2 d1 d3 (x := i) (z := j) hij.1 hij.2.2.2.1 0 (fun _ h => h) f2 (by positivity)
  obtain ⟨vs, hv, p, hp, q1, q2, e⟩ := best_pivot H.born.1 H.born.2 d1 d2 d3 hij
  have low := g3 vs hv p hp q1 q2
  rw [e] at low
  have k3 : 2 * DynLIS.CubeOuter.lg (gridN C.n) + 3 ≤ kitPrice Pr (gridN C.n) C.ws.length := Nat.le_add_left _ _
  refine ⟨(le_antisymm g2 low).trans (scoreP C t i j).symm, ?_⟩
  rw [layers_len H.born.1] at g4
  exact g4.trans (high_ask_price' hu (by omega) (by omega) (side_pos C.n))

/-- **The high rectangles keep the contract of a term**, for one constant and one power of the logarithm. -/
theorem highA_good (hV : PieceGood O V Pr) {K e : ℕ} (hK : ∀ C : Ctx a c, kitPrice Pr (gridN C.n) C.ws.length ≤ unit K e C.n ∧ C.ws.length + 1 ≤ unit K e C.n) :
    TermGood (a := a) (c := c) (highA O) (HighA V Pr) .high (60000 * K ^ 2) (2 * e) := by
  have ex : ∀ n, unit (60000 * K ^ 2) (2 * e) n = 60000 * unit K e n ^ 2 := fun n => by unfold unit; ring
  exact {
    build := fun C s en hs hb hk => by rw [ex]; exact highA_build hV hb hk hs (hK C).1 (hK C).2
    keep := fun C s t en x φ H _ hE h see => highA_keep hV H hE h see
    edit := fun C s t en x φ H _ hE h see => by rw [ex]; exact highA_edit hV H hE h see (hK C).1 (hK C).2
    ask := fun C s t en x φ H _ _ i j hij => by
      rw [ex]
      exact (highA_query hV H hij (hK C).1 (hK C).2).imp id (·.trans (Nat.mul_le_mul_left _ (small_R C.n).2.2)) }

end RangeLIS.PaperText.Below.All
