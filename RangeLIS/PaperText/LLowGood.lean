import RangeLIS.PaperText.LLow
import RangeLIS.PaperText.FWholeLowGood

/-!
# The contract of a low rectangle, for any small piece

`lowA_good`: start `u(m_* + R·R⁶)`, an event in the span `uS` on average, an event outside of it changes nothing, a query (`LowQuery`) `uS`, with `u = 3000000 k²` for `k = kitPrice`.
-/

namespace RangeLIS.PaperText.Below.All
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf (Entry)
open RangeLIS.BelowHalf.Piece (PieceOps PieceInv PieceGood)
open RangeLIS.BelowHalf.Frame (Ctx unit Born side_pos TermGood)
open RangeLIS.BelowHalf.Odds (gridN)
open RangeLIS.BelowHalf.Scale (side)
open DynLIS.CubeOuter (Price)

variable {a c : ℕ} {C : Ctx a c} {s t : ℕ} {en : Entry} {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {V : PieceInv ι γ τ ν} {Pr : Price} {φ : ℕ} {x : LowData × TLow Twin (VerO ι γ) (TktO ι γ τ) (NmO ν)}

theorem low_build_price' {u κ l m s g g' : ℕ} (hu : κ ≤ u) (hl : 2 * l + 3 ≤ κ) (hs : 1 ≤ s) (hg : g ≤ 12 * s) (hg' : g' ≤ 12 * s) :
    m + 1 + (70 * s ^ 3 + 200 * (κ * l) * (m + (g + g' + 2) * s ^ 4 + (513 * s ^ 6 + 1) * (g + 1))) ≤ 3000000 * u ^ 2 * (m + s * s ^ 6) := by
  have w := save_words hs (show g ≤ 24 * s by omega)
  have e : 12850 * s ^ 4 * s ^ 3 = 12850 * (s * s ^ 6) := by ring
  rw [e] at w
  have p : (g + g' + 2) * s ^ 4 ≤ 50 * (s * s ^ 6) := by
    calc _ ≤ (50 * s) * s ^ 6 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hs (by norm_num))
      _ = _ := by ring
  have q : 70 * s ^ 3 ≤ 70 * (s * s ^ 6) := by
    calc _ ≤ 70 * s ^ 7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (by norm_num))
      _ = _ := by ring
  have t0 : 1 ≤ s * s ^ 6 := Nat.mul_pos hs (Nat.pow_pos hs)
  generalize s * s ^ 6 = T at *
  have a1 := two_powers hu hl (m + (g + g' + 2) * s ^ 4 + (513 * s ^ 6 + 1) * (g + 1))
  have a2 : 100 * u ^ 2 * (m + (g + g' + 2) * s ^ 4 + (513 * s ^ 6 + 1) * (g + 1)) ≤ 100 * u ^ 2 * (12900 * (m + T)) := Nat.mul_le_mul_left _ (by omega)
  have a3 : m + T ≤ u ^ 2 * (m + T) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have a4 : 100 * u ^ 2 * (12900 * (m + T)) = 1290000 * (u ^ 2 * (m + T)) := by ring
  rw [Nat.mul_assoc 3000000]
  omega

theorem lowA_build (hV : PieceGood O V Pr) (h : Born C s en) (hk : en.term.kind = .low) (hs : s ≤ C.zs.length) {u : ℕ} (hu : kitPrice Pr (gridN C.n) C.ws.length ≤ u) : let r := (lowA O).build C.env en
    LowA V Pr C s s en r.val 0 ∧ r.cost ≤ 3000000 * u ^ 2 * (en.pts.length + side C.n * side C.n ^ 6) := by
  intro r
  have F := low_fits h hk
  have T := low_tools hV (chiOf C.ws) F
  have good := low_all h hk le_rfl hs
  rw [evsP_self] at good
  have m := low_max h hk le_rfl (Nat.le_add_right _ _) hs
  have hκ : 2 * DynLIS.CubeOuter.lg (gridN C.n) + 3 ≤ kitPrice Pr (gridN C.n) C.ws.length := Nat.le_add_left _ _
  obtain ⟨s1, s2, s3⟩ := startT_spec (W := lowMax C.n) F.toLowPlan T.good hκ T.covF T.covB F.one good m T.startF T.startB
  have ek : kitE O C.env = kitO O (gridN C.n) (lowD C en).S (chiOf C.ws) := kitE_eq O C
  have ep : (lowD C en).fwd.points (ptsP C s) = en.pts.map half := (born_pts h).symm
  rw [← ek, ep, List.length_map] at s3
  rw [← ek, ep] at s1
  obtain ⟨p1, p2⟩ := singleT_spec (R := side C.n) (S := side C.n ^ 4) (X := (xP C : ℕ)) (side_pos C.n) (Nat.one_le_pow _ _ (side_pos _)) (by positivity) (xP_scale C)
  have e3 : side C.n * side C.n * side C.n = side C.n ^ 3 := by ring
  have er : r = (do let Z ← mapL half en.pts; lowT (kitE O C.env) (staticT (gridN C.n)) (side C.n) (side C.n ^ 4) (side C.n ^ 3) (xP C) (nY C) en.term.l en.term.v en.term.w Z) := by
    simp only [r, lowA, lastS_eq]
    rw [← e3, ← BelowHalf.Route.four_eq]; rfl
  have ev : r.val = (lowD C en, (startT (kitE O C.env) (staticT (gridN C.n)) (lowD C en) (en.pts.map half)).val) := by rw [er]; simp only [lowT, val_bind, val_pure, val_mapL, p1]; rfl
  have ec : r.cost = (en.pts.length + 1) + ((singleT (side C.n) (side C.n ^ 4) (xP C)).cost + (startT (kitE O C.env) (staticT (gridN C.n)) (lowD C en) (en.pts.map half)).cost) := by
    rw [er]; simp only [lowT, cost_bind, cost_pure, cost_mapL, val_mapL, p1, Nat.add_zero]; rfl
  refine ⟨by rw [ev]; exact ⟨⟨h, hk⟩, ⟨le_rfl, Nat.le_add_right _ _, hs⟩, rfl, by unfold lowSt; rw [evsP_self]; exact s1, by unfold lowSt; rw [evsP_self]; exact s2.le⟩, ?_⟩
  have g := low_path C en
  have b := start_sum (D := lowD C en) (W := lowMax C.n) (m := en.pts.length) hκ le_rfl (Nat.one_le_pow _ _ (side_pos C.n))
  rw [ec]
  exact (Nat.add_le_add_left (Nat.add_le_add p2 (s3.trans b)) _).trans (low_build_price' hu hκ (side_pos _) g.1 g.2)

theorem lowA_edit (hV : PieceGood O V Pr) (H : LowA V Pr C s t en x φ) (hE : t < s + side C.n ^ 5) (ht : t < C.zs.length) (see : en.term.Sees C.zs[t].head.2) {u : ℕ} (hu : kitPrice Pr (gridN C.n) C.ws.length ≤ u) :
    let r := (lowA O).edit C.env x C.zs[t].head C.zs[t].fill
    ∃ φ', LowA V Pr C s (t + 1) en r.val φ' ∧ r.cost + φ' ≤ φ + 3000000 * u ^ 2 * side C.n ^ 4 := by
  intro r
  obtain ⟨φ', a1, a2⟩ := lowA_event hV H hE ht
  rw [ite_eq_left see] at a2
  have hκ : 2 * DynLIS.CubeOuter.lg (gridN C.n) + 3 ≤ kitPrice Pr (gridN C.n) C.ws.length := Nat.le_add_left _ _
  have b := event_sum (D := lowD C en) (W := lowMax C.n) hκ le_rfl (Nat.one_le_pow _ _ (side_pos C.n))
  have g := low_path C en
  have p := b.trans (low_edit_price hu hκ (side_pos C.n) (g.1.trans (Nat.mul_le_mul_right _ (by norm_num))) (g.2.trans (Nat.mul_le_mul_right _ (by norm_num))))
  have ec : r.cost = (eventL (kitE O C.env) x.1 x.2 ⟨half C.zs[t].head, C.zs[t].fill⟩).cost := by simp only [r, lowA, cost_bind, cost_pure, Nat.add_zero]
  exact ⟨φ', a1, by rw [ec]; omega⟩

theorem lowA_keep (hV : PieceGood O V Pr) (H : LowA V Pr C s t en x φ) (hE : t < s + side C.n ^ 5) (ht : t < C.zs.length) (see : ¬ en.term.Sees C.zs[t].head.2) : LowA V Pr C s (t + 1) en x φ := by
  obtain ⟨φ', a1, a2⟩ := lowA_event hV H hE ht
  have eq : eventL (kitE O C.env) x.1 x.2 ⟨half C.zs[t].head, C.zs[t].fill⟩ = pure x.2 := by
    rw [H.data]; unfold eventL; exact ite_eq_right see
  rw [ite_eq_right see] at a2
  rw [eq] at a1 a2
  exact { a1 with pot := a1.pot.trans ((Nat.le_add_left _ _).trans a2) }

theorem lowA_ask (hV : PieceGood O V Pr) (H : LowA V Pr C s t en x φ) {i j : ℤ} (hij : en.term.Has i j) {u : ℕ} (hu : kitPrice Pr (gridN C.n) C.ws.length ≤ u) : let r := (lowA O).ask C.env x i j
    r.val = C.H t i j ∧ r.cost ≤ 3000000 * u ^ 2 * side C.n ^ 4 := by
  intro r
  obtain ⟨⟨h, hk⟩, ⟨d1, d2, d3⟩, hd, ⟨⟨Ps, I⟩, -, ⟨P₀, vs₀, vs, -, -, f3, f4⟩, f5, f6, f7⟩, -⟩ := H
  have F := low_fits h hk
  have T := low_tools hV (chiOf C.ws) F
  have cr := h.ok.cross (by rw [hk]; exact BelowHalf.Kind.noConfusion)
  have hκ : 2 * DynLIS.CubeOuter.lg (gridN C.n) + 3 ≤ kitPrice Pr (gridN C.n) C.ws.length := Nat.le_add_left _ _
  have eP : (lowSt C s t en).P = ptsP C t := (LowData.run_P _ _).trans (sinceP C d1 d3).1
  obtain ⟨a1, a2⟩ := queryT_spec F.ok T.good (by omega) I.one (x := i) (z := j) hij.1 (by change i < en.term.v; have := hij.2.1; omega) hij.2.2.1 hij.2.2.2.1 f3 f5 f6 f4
  have short := I.short
  rw [← f7.2] at short
  have ek : kitE O C.env = kitO O (gridN C.n) (lowD C en).S (chiOf C.ws) := kitE_eq O C
  have er : r = queryT (kitO O (gridN C.n) (lowD C en).S (chiOf C.ws)) (lowD C en).x₁ x.2 i j := by rw [← ek, ← hd]; rfl
  rw [← er] at a1 a2
  rw [eP] at a1
  exact ⟨a1.trans (scoreP C t i j).symm, (a2.trans (query_sum hκ le_rfl short)).trans (low_ask_price hu hκ ((low_path C en).1.trans (Nat.mul_le_mul_right _ (by norm_num))) (side_pos _))⟩

/-- **The low rectangles of the text keep the contract of a term**, for one constant and one power of the logarithm. -/
theorem lowA_good (hV : PieceGood O V Pr) {K e : ℕ} (hK : ∀ C : Ctx a c, kitPrice Pr (gridN C.n) C.ws.length ≤ unit K e C.n ∧ C.ws.length + 1 ≤ unit K e C.n) :
    TermGood (a := a) (c := c) (lowA O) (LowA V Pr) .low (3000000 * K ^ 2) (2 * e) := by
  have ex : ∀ n, unit (3000000 * K ^ 2) (2 * e) n = 3000000 * unit K e n ^ 2 := fun n => by unfold unit; ring
  exact {
    build := fun C s en hs hb hk => by rw [ex]; exact lowA_build hV hb hk hs (hK C).1
    keep := fun C s t en x φ H _ hE h see => lowA_keep hV H hE h see
    edit := fun C s t en x φ H _ hE h see => by rw [ex]; exact lowA_edit hV H hE h see (hK C).1
    ask := fun C s t en x φ H _ _ i j hij => by rw [ex]; exact lowA_ask hV H hij (hK C).1 }

end RangeLIS.PaperText.Below.All
