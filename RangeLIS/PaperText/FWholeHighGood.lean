import RangeLIS.PaperText.FWholeHigh

/-!
# The contract of a high rectangle

`highW_good`: start `u(m_* + R·R⁶)`, an event in the span `uS` on average, a query `uS`, with `u = 60000 k²` for `k = kitPrice` (one factor for an operation, one for the number `Q` of layers).
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf (layersS layersS_spec layersS_cost Entry)
open RangeLIS.BelowHalf.Piece (pieceOps innerK PieceGood)
open RangeLIS.BelowHalf.Frame (Ctx unit Born side_pos small_R TermGood)
open RangeLIS.BelowHalf.Odds (gridN)
open RangeLIS.BelowHalf.Scale (side)
open DynLIS.CubeOuter (Price)

variable {a c : ℕ} {C : Ctx a c} {s t : ℕ} {en : Entry} {V : PInv} {Pr : Price} {φ : ℕ} {x : (ℤ × ℤ) × List (TPair Twin VerT NmT)}

theorem layers_len (h : Born C s en) : (layersS 256 C.ws en.pts).val.2.length = C.ws.length := by
  have sP : WaveLIS.Sorted en.pts := h.view ▸ C.sorted_view ..
  rw [(layersS_spec sP _).2, List.length_map]

/-! ### Prices, with `u ≥ κ` and `u ≥ Q + 1` -/

section prices
variable {u κ m s Q g b : ℕ}

theorem high_build_price (hu : κ ≤ u) (k3 : 3 ≤ κ) (hQ : Q ≤ u) (hs : 1 ≤ s) (hg : g ≤ 45 * u * (m + 1))
    (hb : b ≤ (122 * κ * (m + 15 * (2 * s) ^ 3 * s ^ 4) + 4030 * (2 * s) ^ 4 + 1) * Q + 1) : g + b ≤ 60000 * u ^ 2 * (m + s * s ^ 6) := by
  have s7 : s ^ 4 ≤ s * s ^ 6 := by rw [← pow_succ']; exact Nat.pow_le_pow_right hs (by norm_num)
  have e1 : 15 * (2 * s) ^ 3 * s ^ 4 = 120 * (s * s ^ 6) := by ring
  have e2 : 4030 * (2 * s) ^ 4 = 64480 * s ^ 4 := by ring
  have t0 : 1 ≤ s * s ^ 6 := Nat.mul_pos hs (Nat.pow_pos hs)
  rw [e1, e2] at hb
  generalize s * s ^ 6 = T at *
  have a1 : 122 * κ * (m + 120 * T) + 64480 * s ^ 4 + 1 ≤ 36200 * u * (m + T) := by
    calc _ ≤ 122 * u * (120 * (m + T)) + 21494 * u * (m + T) := by
          have x1 : 122 * κ * (m + 120 * T) ≤ 122 * u * (120 * (m + T)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) (by omega)
          have x2 : 64480 * s ^ 4 + 1 ≤ 21494 * 3 * T := by omega
          have x3 : 21494 * 3 * T ≤ 21494 * u * (m + T) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_left _ _)
          omega
      _ ≤ _ := by rw [show 122 * u * (120 * (m + T)) + 21494 * u * (m + T) = 36134 * (u * (m + T)) by ring, show 36200 * u * (m + T) = 36200 * (u * (m + T)) by ring]; omega
  have a2 := Nat.mul_le_mul a1 hQ
  have a3 : u * (m + 1) ≤ u ^ 2 * (m + T) := Nat.mul_le_mul (Nat.le_self_pow (by norm_num) u) (by omega)
  have a4 : 1 ≤ u ^ 2 * (m + T) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  calc g + b ≤ 45 * (u * (m + 1)) + (36200 * u * (m + T) * u + 1) := by have : 45 * u * (m + 1) = 45 * (u * (m + 1)) := by ring
                                                                        omega
    _ = 45 * (u * (m + 1)) + 36200 * (u ^ 2 * (m + T)) + 1 := by ring
    _ ≤ 60000 * (u ^ 2 * (m + T)) := by omega
    _ = _ := by ring

theorem high_edit_price (hu : κ ≤ u) (k3 : 3 ≤ κ) (hQ : Q ≤ u) (hs : 1 ≤ s) : (53880 * κ * s ^ 4 + 1) * Q + 1 ≤ 60000 * u ^ 2 * s ^ 4 := by
  have t0 : 1 ≤ s ^ 4 := Nat.pow_pos hs
  generalize s ^ 4 = T at *
  have a1 : u ≤ u ^ 2 * T := (Nat.le_self_pow (by norm_num) u).trans (Nat.le_mul_of_pos_right _ t0)
  calc _ ≤ (53880 * u * T + 1) * u + 1 := Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)) 1) hQ) 1
    _ = 53880 * (u ^ 2 * T) + u + 1 := by ring
    _ ≤ 60000 * (u ^ 2 * T) := by omega
    _ = _ := by ring

theorem high_ask_price (hu : κ ≤ u) (k3 : 3 ≤ κ) (hQ : Q ≤ u) (hs : 1 ≤ s) : (s ^ 3 * (2 * κ + 3) + 4) * Q + 1 ≤ 60000 * u ^ 2 * s ^ 4 := by
  have t0 : 1 ≤ s ^ 4 := Nat.pow_pos hs
  have t1 : s ^ 3 ≤ s ^ 4 := Nat.pow_le_pow_right hs (by norm_num)
  generalize s ^ 4 = T at *
  have a1 : u ≤ u ^ 2 * T := (Nat.le_self_pow (by norm_num) u).trans (Nat.le_mul_of_pos_right _ t0)
  calc _ ≤ (T * (3 * u) + 4) * u + 1 := Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul t1 (by omega)) 4) hQ) 1
    _ = 3 * (u ^ 2 * T) + 4 * u + 1 := by ring
    _ ≤ 60000 * (u ^ 2 * T) := by omega
    _ = _ := by ring

end prices

/-! ### The operations -/

theorem highW_build (hV : PieceGood (pieceOps innerK) V Pr) (h : Born C s en) (hk : en.term.kind = .high) (hs : s ≤ C.zs.length) {u : ℕ}
    (hu : kitPrice Pr (gridN C.n) C.ws.length ≤ u) (hQ : C.ws.length + 1 ≤ u) : let r := highW.build C.env en
    HighW V Pr C s s en r.val 0 ∧ r.cost ≤ 60000 * u ^ 2 * (en.pts.length + side C.n * side C.n ^ 6) := by
  intro r
  let one := fun vs => twoT (kitW C.env) (staticT (gridN C.n)) (2 * side C.n) (side C.n ^ 4) (nY C) en.term.l en.term.w (wX C) vs en.pts
  have made : ∀ vs ∈ (layersS 256 C.ws en.pts).val.2, RowsAt V Pr C s s en.term.l en.term.w vs (one vs).val 0 ∧
      (one vs).cost ≤ 122 * kitPrice Pr (gridN C.n) C.ws.length * (en.pts.length + 15 * (2 * side C.n) ^ 3 * side C.n ^ 4) + 4030 * (2 * side C.n) ^ 4 := fun vs hv => by
    have hr := row_high h hk hv
    have g := two_good hr (born_top h) (nY_le C) le_rfl hs
    rw [evsF_self] at g
    have := twoAt_birth hV hr (born_top h) (by exact_mod_cast nY_le C) (ptsF_one C s) (slots_in C s) g
    rw [← kitW_eq, ← born_pts h] at this
    unfold RowsAt; rw [evsF_self]; exact this
  have ev : r.val = ((en.term.l, en.term.w), (layersS 256 C.ws en.pts).val.2.map fun vs => (one vs).val) := by
    simp only [r, highW, val_bind, val_pure, val_traverseL, one, ← BelowHalf.Route.four_eq]; rfl
  have ec : r.cost = (layersS 256 C.ws en.pts).cost + (traverseL one (layersS 256 C.ws en.pts).val.2).cost := by
    simp only [r, highW, cost_bind, cost_pure, Nat.add_zero, one, ← BelowHalf.Route.four_eq]; rfl
  refine ⟨by rw [ev]; exact ⟨⟨h, hk⟩, ⟨le_rfl, Nat.le_add_right _ _, hs⟩, rfl, 0, le_rfl, .build fun vs hv => (made vs hv).1⟩, ?_⟩
  have k3 : 2 * DynLIS.CubeOuter.lg (gridN C.n) + 3 ≤ kitPrice Pr (gridN C.n) C.ws.length := Nat.le_add_left _ _
  have g := layersS_cost (B := 256) (N := gridN C.n) (h.size.trans (by unfold gridN; omega)) C.ws
  have g' : (layersS 256 C.ws en.pts).cost ≤ 45 * u * (en.pts.length + 1) := g.trans (Nat.mul_le_mul_right _ (by omega))
  have b := cost_traverseL_le one _ _ fun vs hv => (made vs hv).2
  rw [layers_len h] at b
  rw [ec]
  exact high_build_price hu (by omega) (by omega) (side_pos _) g' b

theorem highW_keep (hV : PieceGood (pieceOps innerK) V Pr) (H : HighW V Pr C s t en x φ) (hE : t < s + side C.n ^ 5) (ht : t < C.zs.length) (see : ¬ en.term.Sees C.zs[t].head.2) : HighW V Pr C s (t + 1) en x φ := by
  obtain ⟨φ', f1, f2⟩ := H.rows
  obtain ⟨φ₁, g1, g2⟩ := AllAt.keep (A' := RowsAt V Pr C s (t + 1) en.term.l en.term.w) (fun vs hv p ψ hp => by
    obtain ⟨ψ', a1, a2⟩ := rows_event hV H.born.1 H.born.2 H.dates.1 ht hv hp
    rw [twoEv_out _ _ _ _ see] at a1 a2
    rw [ite_eq_right see] at a2
    exact ⟨ψ', (Nat.le_add_left _ _).trans a2, a1⟩) f2
  exact ⟨H.born, ⟨by have := H.dates; omega, by omega, ht⟩, H.span, φ₁, g1.trans f1, g2⟩

theorem highW_edit (hV : PieceGood (pieceOps innerK) V Pr) (H : HighW V Pr C s t en x φ) (hE : t < s + side C.n ^ 5) (ht : t < C.zs.length) (see : en.term.Sees C.zs[t].head.2) {u : ℕ}
    (hu : kitPrice Pr (gridN C.n) C.ws.length ≤ u) (hQ : C.ws.length + 1 ≤ u) : let r := highW.edit C.env x C.zs[t].head C.zs[t].fill
    ∃ φ', HighW V Pr C s (t + 1) en r.val φ' ∧ r.cost + φ' ≤ φ + 60000 * u ^ 2 * side C.n ^ 4 := by
  intro r
  obtain ⟨φ', f1, f2⟩ := H.rows
  let one := fun p : TPair Twin VerT NmT => twoEv (kitW C.env) (side C.n ^ 4) (nY C) en.term.l en.term.w (wX C) p C.zs[t].head C.zs[t].fill
  obtain ⟨φ₁, g1, g2⟩ := AllAt.edit (g := one) (A' := RowsAt V Pr C s (t + 1) en.term.l en.term.w) (k := 53880 * kitPrice Pr (gridN C.n) C.ws.length * side C.n ^ 4) (fun vs hv p ψ hp => by
    have := rows_event hV H.born.1 H.born.2 H.dates.1 ht hv hp
    rwa [ite_eq_left see] at this) f2
  have ev : r.val = (x.1, (traverseL one x.2).val) := by
    simp only [r, highW, val_bind, val_pure, one, ← BelowHalf.Route.four_eq, H.span]; rfl
  have ec : r.cost = (traverseL one x.2).cost := by
    simp only [r, highW, cost_bind, cost_pure, Nat.add_zero, one, ← BelowHalf.Route.four_eq, H.span]; rfl
  have k3 : 2 * DynLIS.CubeOuter.lg (gridN C.n) + 3 ≤ kitPrice Pr (gridN C.n) C.ws.length := Nat.le_add_left _ _
  refine ⟨φ₁, by rw [ev]; exact ⟨H.born, ⟨by have := H.dates; omega, by omega, ht⟩, H.span, φ₁, le_rfl, g1⟩, ?_⟩
  rw [layers_len H.born.1] at g2
  have p := high_edit_price hu (by omega) (show C.ws.length ≤ u by omega) (side_pos C.n)
  rw [ec]
  omega

theorem highW_ask (hV : PieceGood (pieceOps innerK) V Pr) (H : HighW V Pr C s t en x φ) {i j : ℤ} (hij : en.term.Has i j) {u : ℕ}
    (hu : kitPrice Pr (gridN C.n) C.ws.length ≤ u) (hQ : C.ws.length + 1 ≤ u) : let r := highW.ask C.env x i j
    r.val = C.H t i j ∧ r.cost ≤ 60000 * u ^ 2 * side C.n ^ 4 := by
  intro r
  obtain ⟨φ', f1, f2⟩ := H.rows
  obtain ⟨d1, d2, d3⟩ := H.dates
  obtain ⟨g1, g2, g3, g4⟩ := askRows_spec hV H.born.1 H.born.2 d1 d3 (x := i) (z := j) hij.1 hij.2.2.2.1 0 (fun _ h => h) f2 (by positivity)
  obtain ⟨vs, hv, p, hp, q1, q2, e⟩ := best_pivot H.born.1 H.born.2 d1 d2 d3 hij
  have low := g3 vs hv p hp q1 q2
  rw [e] at low
  have k3 : 2 * DynLIS.CubeOuter.lg (gridN C.n) + 3 ≤ kitPrice Pr (gridN C.n) C.ws.length := Nat.le_add_left _ _
  refine ⟨(le_antisymm g2 low).trans (score_tr C t i j).symm, ?_⟩
  rw [layers_len H.born.1] at g4
  exact g4.trans (high_ask_price hu (by omega) (by omega) (side_pos C.n))

/-- **The high rectangles of the text keep the contract of a term**, for one constant and one power of the logarithm. -/
theorem highW_good (hV : PieceGood (pieceOps innerK) V Pr) {K e : ℕ} (hK : ∀ C : Ctx a c, kitPrice Pr (gridN C.n) C.ws.length ≤ unit K e C.n ∧ C.ws.length + 1 ≤ unit K e C.n) :
    TermGood (a := a) (c := c) highW (HighW V Pr) .high (60000 * K ^ 2) (2 * e) := by
  have ex : ∀ n, unit (60000 * K ^ 2) (2 * e) n = 60000 * unit K e n ^ 2 := fun n => by unfold unit; ring
  exact {
    build := fun C s en hs hb hk => by rw [ex]; exact highW_build hV hb hk hs (hK C).1 (hK C).2
    keep := fun C s t en x φ H _ hE h see => highW_keep hV H hE h see
    edit := fun C s t en x φ H _ hE h see => by rw [ex]; exact highW_edit hV H hE h see (hK C).1 (hK C).2
    ask := fun C s t en x φ H _ _ i j hij => by rw [ex]; exact highW_ask hV H hij (hK C).1 (hK C).2 }

end RangeLIS.PaperText.Below
