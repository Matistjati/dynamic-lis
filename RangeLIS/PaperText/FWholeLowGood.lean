import RangeLIS.PaperText.FWholeLow

/-!
# The contract of a low rectangle

`lowW_good`: start `u(m_* + R·R⁶)`, an event in the span `uS` on average, an event outside of it changes nothing, a query (`LowQuery`) `uS`, with `u = 3000000 k²` for `k = kitPrice` (one factor `k` for an operation, one for the
binary searches of `Save` and `LowQuery`).
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf (Entry)
open RangeLIS.BelowHalf.Piece (pieceOps innerK PieceGood)
open RangeLIS.BelowHalf.Frame (Ctx unit Born side_pos TermGood)
open RangeLIS.BelowHalf.Odds (gridN)
open RangeLIS.BelowHalf.Scale (side)
open DynLIS.CubeOuter (Price)

variable {a c : ℕ} {C : Ctx a c} {s t : ℕ} {en : Entry} {V : PInv} {Pr : Price} {φ : ℕ} {x : LowData × TLow Twin VerT TktT NmT}

section prices
variable {u κ l m s g g' : ℕ}

theorem two_powers (hu : κ ≤ u) (hl : 2 * l + 3 ≤ κ) (y : ℕ) : 200 * (κ * l) * y ≤ 100 * u ^ 2 * y := by
  refine Nat.mul_le_mul_right _ ?_
  calc 200 * (κ * l) = 100 * (κ * (2 * l)) := by ring
    _ ≤ 100 * (u * u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hu (by omega))
    _ = _ := by ring

theorem save_words (hs : 1 ≤ s) (hg : g ≤ 24 * s) : (513 * s ^ 6 + 1) * (g + 1) ≤ 12850 * s ^ 4 * s ^ 3 := by
  have h6 : 1 ≤ s ^ 6 := Nat.pow_pos hs
  calc _ ≤ (514 * s ^ 6) * (25 * s) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

theorem low_build_price (hu : κ ≤ u) (hl : 2 * l + 3 ≤ κ) (hs : 1 ≤ s) (hg : g ≤ 24 * s) (hg' : g' ≤ 24 * s) :
    70 * (2 * s) ^ 3 + 200 * (κ * l) * (m + (g + g' + 2) * s ^ 4 + (513 * s ^ 6 + 1) * (g + 1)) ≤ 3000000 * u ^ 2 * (m + s * s ^ 6) := by
  have w := save_words hs hg
  have e : 12850 * s ^ 4 * s ^ 3 = 12850 * (s * s ^ 6) := by ring
  rw [e] at w
  have p : (g + g' + 2) * s ^ 4 ≤ 50 * (s * s ^ 6) := by
    calc _ ≤ (50 * s) * s ^ 6 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hs (by norm_num))
      _ = _ := by ring
  have q : 70 * (2 * s) ^ 3 ≤ 560 * (s * s ^ 6) := by
    calc _ = 560 * s ^ 3 := by ring
      _ ≤ 560 * s ^ 7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (by norm_num))
      _ = _ := by ring
  generalize s * s ^ 6 = T at *
  have a1 := two_powers hu hl (m + (g + g' + 2) * s ^ 4 + (513 * s ^ 6 + 1) * (g + 1))
  have a2 : 100 * u ^ 2 * (m + (g + g' + 2) * s ^ 4 + (513 * s ^ 6 + 1) * (g + 1)) ≤ 100 * u ^ 2 * (12900 * (m + T)) := Nat.mul_le_mul_left _ (by omega)
  have a3 : T ≤ u ^ 2 * (m + T) := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have a4 : 100 * u ^ 2 * (12900 * (m + T)) = 1290000 * (u ^ 2 * (m + T)) := by ring
  rw [Nat.mul_assoc 3000000]
  omega

theorem low_edit_price (hu : κ ≤ u) (hl : 2 * l + 3 ≤ κ) (hs : 1 ≤ s) (hg : g ≤ 24 * s) (hg' : g' ≤ 24 * s) :
    200 * (κ * l) * (s ^ 4 + g + g' + (513 * s ^ 6 + 1) * (g + 1) / s ^ 3 + 1) ≤ 3000000 * u ^ 2 * s ^ 4 := by
  have w := Nat.div_le_of_le_mul ((save_words hs hg).trans (le_of_eq (Nat.mul_comm _ _)))
  have p : s ≤ s ^ 4 := Nat.le_self_pow (by norm_num) s
  have a1 := two_powers hu hl (s ^ 4 + g + g' + (513 * s ^ 6 + 1) * (g + 1) / s ^ 3 + 1)
  have a2 : 100 * u ^ 2 * (s ^ 4 + g + g' + (513 * s ^ 6 + 1) * (g + 1) / s ^ 3 + 1) ≤ 100 * u ^ 2 * (12900 * s ^ 4) := Nat.mul_le_mul_left _ (by omega)
  have a4 : 100 * u ^ 2 * (12900 * s ^ 4) = 1290000 * (u ^ 2 * s ^ 4) := by ring
  rw [Nat.mul_assoc 3000000]
  omega

theorem low_ask_price (hu : κ ≤ u) (hl : 2 * l + 3 ≤ κ) (hg : g ≤ 24 * s) (hs : 1 ≤ s) : 200 * (κ * l) * (s ^ 3 * (g + 1)) ≤ 3000000 * u ^ 2 * s ^ 4 := by
  have a1 := two_powers hu hl (s ^ 3 * (g + 1))
  have a2 : 100 * u ^ 2 * (s ^ 3 * (g + 1)) ≤ 100 * u ^ 2 * (s ^ 3 * (25 * s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have a4 : 100 * u ^ 2 * (s ^ 3 * (25 * s)) = 2500 * (u ^ 2 * s ^ 4) := by ring
  rw [Nat.mul_assoc 3000000]
  omega

end prices

theorem lowW_build (hV : PieceGood (pieceOps innerK) V Pr) (h : Born C s en) (hk : en.term.kind = .low) (hs : s ≤ C.zs.length) {u : ℕ} (hu : kitPrice Pr (gridN C.n) C.ws.length ≤ u) : let r := lowW.build C.env en
    LowW V Pr C s s en r.val 0 ∧ r.cost ≤ 3000000 * u ^ 2 * (en.pts.length + side C.n * side C.n ^ 6) := by
  intro r
  have F := low_fits h hk
  have T := low_tools hV (chiOf C.ws) F
  have good := low_all h hk le_rfl hs
  rw [evsF_self] at good
  have m := low_max h hk le_rfl (Nat.le_add_right _ _) hs
  have hκ : 2 * DynLIS.CubeOuter.lg (gridN C.n) + 3 ≤ kitPrice Pr (gridN C.n) C.ws.length := Nat.le_add_left _ _
  obtain ⟨s1, s2, s3⟩ := startT_spec (W := lowMax C.n) F.toLowPlan T.good hκ T.covF T.covB F.one good m T.startF T.startB
  have ek : kitW C.env = kitT (gridN C.n) (lowD C en).S (chiOf C.ws) := kitW_eq C
  have ep : (lowD C en).fwd.points (ptsF C s) = en.pts := (born_pts h).symm
  rw [← ek, ep] at s1 s3
  obtain ⟨p1, p2⟩ := singleT_spec (R := 2 * side C.n) (S := side C.n ^ 4) (X := (wX C : ℕ)) (by have := side_pos C.n; omega) (Nat.one_le_pow _ _ (side_pos _)) (by positivity) (wX_scale C)
  have e3 : side C.n * side C.n * side C.n = side C.n ^ 3 := by ring
  have er : r = lowT (kitW C.env) (staticT (gridN C.n)) (2 * side C.n) (side C.n ^ 4) (side C.n ^ 3) (wX C) (nY C) en.term.l en.term.v en.term.w en.pts := by
    rw [← e3, ← BelowHalf.Route.four_eq]; rfl
  have ev : r.val = (lowD C en, (startT (kitW C.env) (staticT (gridN C.n)) (lowD C en) en.pts).val) := by rw [er]; simp only [lowT, val_bind, val_pure, p1]; rfl
  have ec : r.cost = (singleT (2 * side C.n) (side C.n ^ 4) (wX C)).cost + (startT (kitW C.env) (staticT (gridN C.n)) (lowD C en) en.pts).cost := by
    rw [er]; simp only [lowT, cost_bind, cost_pure, p1, Nat.add_zero]; rfl
  refine ⟨by rw [ev]; exact ⟨⟨h, hk⟩, ⟨le_rfl, Nat.le_add_right _ _, hs⟩, rfl, by unfold lowSt; rw [evsF_self]; exact s1, by unfold lowSt; rw [evsF_self]; exact s2.le⟩, ?_⟩
  have g := low_path C en
  have b := start_sum (D := lowD C en) (W := lowMax C.n) (m := en.pts.length) hκ le_rfl (Nat.one_le_pow _ _ (side_pos C.n))
  rw [ec]
  exact (Nat.add_le_add p2 (s3.trans b)).trans (low_build_price hu hκ (side_pos _) g.1 g.2)

theorem lowW_edit (hV : PieceGood (pieceOps innerK) V Pr) (H : LowW V Pr C s t en x φ) (hE : t < s + side C.n ^ 5) (ht : t < C.zs.length) (see : en.term.Sees C.zs[t].head.2) {u : ℕ} (hu : kitPrice Pr (gridN C.n) C.ws.length ≤ u) :
    let r := lowW.edit C.env x C.zs[t].head C.zs[t].fill
    ∃ φ', LowW V Pr C s (t + 1) en r.val φ' ∧ r.cost + φ' ≤ φ + 3000000 * u ^ 2 * side C.n ^ 4 := by
  intro r
  obtain ⟨φ', a1, a2⟩ := lowW_event hV H hE ht
  rw [ite_eq_left see] at a2
  have hκ : 2 * DynLIS.CubeOuter.lg (gridN C.n) + 3 ≤ kitPrice Pr (gridN C.n) C.ws.length := Nat.le_add_left _ _
  have b := event_sum (D := lowD C en) (W := lowMax C.n) hκ le_rfl (Nat.one_le_pow _ _ (side_pos C.n))
  have g := low_path C en
  have p := b.trans (low_edit_price hu hκ (side_pos C.n) g.1 g.2)
  have ec : r.cost = (eventL (kitW C.env) x.1 x.2 ⟨C.zs[t].head, C.zs[t].fill⟩).cost := by simp only [r, lowW, cost_bind, cost_pure, Nat.add_zero]
  exact ⟨φ', a1, by rw [ec]; omega⟩

theorem lowW_keep (hV : PieceGood (pieceOps innerK) V Pr) (H : LowW V Pr C s t en x φ) (hE : t < s + side C.n ^ 5) (ht : t < C.zs.length) (see : ¬ en.term.Sees C.zs[t].head.2) : LowW V Pr C s (t + 1) en x φ := by
  obtain ⟨φ', a1, a2⟩ := lowW_event hV H hE ht
  have eq : eventL (kitW C.env) x.1 x.2 ⟨C.zs[t].head, C.zs[t].fill⟩ = pure x.2 := by
    rw [H.data]; unfold eventL; exact ite_eq_right see
  rw [ite_eq_right see] at a2
  rw [eq] at a1 a2
  exact { a1 with pot := a1.pot.trans ((Nat.le_add_left _ _).trans a2) }

theorem lowW_ask (hV : PieceGood (pieceOps innerK) V Pr) (H : LowW V Pr C s t en x φ) {i j : ℤ} (hij : en.term.Has i j) {u : ℕ} (hu : kitPrice Pr (gridN C.n) C.ws.length ≤ u) : let r := lowW.ask C.env x i j
    r.val = C.H t i j ∧ r.cost ≤ 3000000 * u ^ 2 * side C.n ^ 4 := by
  intro r
  obtain ⟨⟨h, hk⟩, ⟨d1, d2, d3⟩, hd, ⟨⟨Ps, I⟩, -, ⟨P₀, vs₀, vs, -, -, f3, f4⟩, f5, f6, f7⟩, -⟩ := H
  have F := low_fits h hk
  have T := low_tools hV (chiOf C.ws) F
  have cr := h.ok.cross (by rw [hk]; exact BelowHalf.Kind.noConfusion)
  have hκ : 2 * DynLIS.CubeOuter.lg (gridN C.n) + 3 ≤ kitPrice Pr (gridN C.n) C.ws.length := Nat.le_add_left _ _
  have eP : (lowSt C s t en).P = ptsF C t := (LowData.run_P _ _).trans (since C d1 d3).1
  obtain ⟨a1, a2⟩ := queryT_spec F.ok T.good (by omega) I.one (x := i) (z := j) hij.1 (by change i < en.term.v; have := hij.2.1; omega) hij.2.2.1 hij.2.2.2.1 f3 f5 f6 f4
  have short := I.short
  rw [← f7.2] at short
  have ek : kitW C.env = kitT (gridN C.n) (lowD C en).S (chiOf C.ws) := kitW_eq C
  have er : r = queryT (kitT (gridN C.n) (lowD C en).S (chiOf C.ws)) (lowD C en).x₁ x.2 i j := by rw [← ek, ← hd]; rfl
  rw [← er] at a1 a2
  rw [eP] at a1
  exact ⟨a1.trans (score_tr C t i j).symm, (a2.trans (query_sum hκ le_rfl short)).trans (low_ask_price hu hκ (low_path C en).1 (side_pos _))⟩

/-- **The low rectangles of the text keep the contract of a term**, for one constant and one power of the logarithm. -/
theorem lowW_good (hV : PieceGood (pieceOps innerK) V Pr) {K e : ℕ} (hK : ∀ C : Ctx a c, kitPrice Pr (gridN C.n) C.ws.length ≤ unit K e C.n ∧ C.ws.length + 1 ≤ unit K e C.n) :
    TermGood (a := a) (c := c) lowW (LowW V Pr) .low (3000000 * K ^ 2) (2 * e) := by
  have ex : ∀ n, unit (3000000 * K ^ 2) (2 * e) n = 3000000 * unit K e n ^ 2 := fun n => by unfold unit; ring
  exact {
    build := fun C s en hs hb hk => by rw [ex]; exact lowW_build hV hb hk hs (hK C).1
    keep := fun C s t en x φ H _ hE h see => lowW_keep hV H hE h see
    edit := fun C s t en x φ H _ hE h see => by rw [ex]; exact lowW_edit hV H hE h see (hK C).1
    ask := fun C s t en x φ H _ _ i j hij => by rw [ex]; exact lowW_ask hV H hij (hK C).1 }

end RangeLIS.PaperText.Below
