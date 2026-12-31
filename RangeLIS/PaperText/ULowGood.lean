import RangeLIS.PaperText.ULow
import RangeLIS.PaperText.LLowGood

/-!
# The contract of a low rectangle, with free sizes

`lowU_good`: with `u = 20000000 k²` for `k = kitPrice` (one factor `k` for an operation, one for the binary searches of `Save` and `LowQuery`),
the birth takes `u (m + S²)` steps, an event in the span `u S` on average, an event outside of it changes nothing, and **a query (`LowQuery`) takes `u R G ≤ u (R⁴ + √(n/S))`**, for all `n^(3/7) ≤ S ≤ n`.

Where the sizes are used (`Sized`): birth: `R³ ≤ 8S`, `HR ≤ 8S²`; event: `HR ≤ 24 S G`; query: `GR ≤ A`.
-/

namespace RangeLIS.PaperText.Below.Trade
open Finset RangeLIS.Steps RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf (Entry Kind)
open RangeLIS.BelowHalf.Piece (PieceOps PieceInv PieceGood)
open RangeLIS.BelowHalf.Frame (Ctx unit)
open RangeLIS.BelowHalf.Odds (gridN)
open DynLIS.CubeOuter (Price)

variable {a c : ℕ} {C : Run a c} {s t : ℕ} {en : Entry} {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {V : PieceInv ι γ τ ν} {Pr : Price} {φ : ℕ} {x : LowData × TLow Twin (VerO ι γ) (TktO ι γ τ) (NmO ν)}

/-! ### The three prices.  `r = R`, `g`, `g'` the numbers of pieces, `h = H`, `m` the points at the birth. -/

section prices
variable {u κ l m S r g g' h G A : ℕ}

/-- A `Save` moves `≤ 513H + 1` times through `≤ 12R + 1` places. -/
theorem save_free (hr : 1 ≤ r) (hh : 1 ≤ h) (hg : g ≤ 12 * r) : (513 * h + 1) * (g + 1) ≤ 6682 * (h * r) := by
  calc _ ≤ (514 * h) * (13 * r) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

theorem build_free (hu : κ ≤ u) (hl : 2 * l + 3 ≤ κ) (hS : 1 ≤ S) (hr : 1 ≤ r) (hh : 1 ≤ h) (hg : g ≤ 12 * r) (hg' : g' ≤ 12 * r) (cube : r ^ 3 ≤ 8 * S) (first : h * r ≤ 8 * S ^ 2) :
    1 + (m + 1 + (70 * r ^ 3 + 200 * (κ * l) * (m + (g + g' + 2) * S + (513 * h + 1) * (g + 1)))) ≤ 20000000 * u ^ 2 * (m + S * S) := by
  have w := (save_free hr hh hg).trans (Nat.mul_le_mul_left _ first)
  have S2 : S ≤ S * S := Nat.le_mul_of_pos_left _ hS
  have r3 : r ≤ r ^ 3 := Nat.le_self_pow (by norm_num) r
  have p : (g + g' + 2) * S ≤ 210 * (S * S) := by
    calc _ ≤ (210 * S) * S := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  rw [pow_two] at w
  generalize S * S = T at *
  have a1 := two_powers hu hl (m + (g + g' + 2) * S + (513 * h + 1) * (g + 1))
  have a2 : 100 * u ^ 2 * (m + (g + g' + 2) * S + (513 * h + 1) * (g + 1)) ≤ 100 * u ^ 2 * (60000 * (m + T)) := Nat.mul_le_mul_left _ (by omega)
  have a3 : m + T ≤ u ^ 2 * (m + T) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have a4 : 100 * u ^ 2 * (60000 * (m + T)) = 6000000 * (u ^ 2 * (m + T)) := by ring
  rw [Nat.mul_assoc 20000000]
  omega

theorem edit_free (hu : κ ≤ u) (hl : 2 * l + 3 ≤ κ) (hS : 1 ≤ S) (hr : 1 ≤ r) (hh : 1 ≤ h) (hg : g ≤ 12 * r) (hg' : g' ≤ 12 * r) (cube : r ^ 3 ≤ 8 * S) (save : h * r ≤ 24 * (S * G)) :
    200 * (κ * l) * (S + g + g' + (513 * h + 1) * (g + 1) / G + 1) ≤ 20000000 * u ^ 2 * S := by
  have w : (513 * h + 1) * (g + 1) / G ≤ 160368 * S := Nat.div_le_of_le_mul (((save_free hr hh hg).trans (Nat.mul_le_mul_left _ save)).trans (le_of_eq (by ring)))
  have r3 : r ≤ r ^ 3 := Nat.le_self_pow (by norm_num) r
  have a1 := two_powers hu hl (S + g + g' + (513 * h + 1) * (g + 1) / G + 1)
  have a2 : 100 * u ^ 2 * (S + g + g' + (513 * h + 1) * (g + 1) / G + 1) ≤ 100 * u ^ 2 * (170000 * S) := Nat.mul_le_mul_left _ (by omega)
  have a4 : 100 * u ^ 2 * (170000 * S) = 17000000 * (u ^ 2 * S) := by ring
  rw [Nat.mul_assoc 20000000]
  omega

theorem ask_free (hu : κ ≤ u) (hl : 2 * l + 3 ≤ κ) (hr : 1 ≤ r) (hg : g ≤ 12 * r) (low : G * r ≤ A) : 200 * (κ * l) * (G * (g + 1)) ≤ 20000000 * u ^ 2 * A := by
  have a1 := two_powers hu hl (G * (g + 1))
  have p : G * (g + 1) ≤ 13 * A := by
    calc _ ≤ G * (13 * r) := Nat.mul_le_mul_left _ (by omega)
      _ = 13 * (G * r) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ low
  have a2 : 100 * u ^ 2 * (G * (g + 1)) ≤ 100 * u ^ 2 * (13 * A) := Nat.mul_le_mul_left _ p
  have a4 : 100 * u ^ 2 * (13 * A) = 1300 * (u ^ 2 * A) := by ring
  rw [Nat.mul_assoc 20000000]
  omega

end prices

theorem not_leaf (hk : en.term.kind = .low) : en.term.kind ≠ .leaf := by rw [hk]; exact Kind.noConfusion

/-! ### The operations -/

theorem lowU_build (hV : PieceGood O V Pr) (h : Born C s en) (hk : en.term.kind = .low) (hs : s ≤ C.zs.length) {u : ℕ} (hu : kitPrice Pr (gridN C.n) C.ws.length ≤ u) : let r := (lowU O).build C.par en
    LowU V Pr C s s en r.val 0 ∧ r.cost ≤ 20000000 * u ^ 2 * (en.pts.length + C.S * C.S) := by
  intro r
  have F := lowQ_fits h hk
  have T := All.low_tools hV (chiOf C.ws) F
  have good := lowQ_all h hk le_rfl hs
  rw [evsP_self] at good
  have m := lowQ_max h hk le_rfl (Nat.le_add_right _ _) hs
  have hκ : 2 * DynLIS.CubeOuter.lg (gridN C.n) + 3 ≤ kitPrice Pr (gridN C.n) C.ws.length := Nat.le_add_left _ _
  obtain ⟨s1, s2, s3⟩ := startT_spec (W := maxU C.n C.S) F.toLowPlan T.good hκ T.covF T.covB F.one good m T.startF T.startB
  have ek : kitU O C.par = kitO O (gridN C.n) (lowQ C en).S (chiOf C.ws) := kitU_eq O C
  have ep : (lowQ C en).fwd.points (ptsP C.toCtx s) = en.pts.map half := h.pts.symm
  rw [← ek, ep, List.length_map] at s3
  rw [← ek, ep] at s1
  obtain ⟨p1, p2⟩ := singleT_spec (R := sizeR C.n C.S) (S := C.S) (X := (xP C.toCtx : ℕ)) C.sized.R_one (S_one C) (by positivity) (xP_free C)
  have er : r = (do tick; let Z ← mapL half en.pts; lowT (kitU O C.par) (staticT (gridN C.n)) (sizeR C.n C.S) C.S (sizeG C.n C.S) (xP C.toCtx) (nY C.toCtx) en.term.l en.term.v en.term.w Z) := by
    simp only [r, lowU, lastS_par]; rfl
  have ev : r.val = (lowQ C en, (startT (kitU O C.par) (staticT (gridN C.n)) (lowQ C en) (en.pts.map half)).val) := by rw [er]; simp only [lowT, val_bind, val_pure, val_mapL, p1]; rfl
  have ec : r.cost = 1 + ((en.pts.length + 1) + ((singleT (sizeR C.n C.S) C.S (xP C.toCtx)).cost + (startT (kitU O C.par) (staticT (gridN C.n)) (lowQ C en) (en.pts.map half)).cost)) := by
    rw [er]; simp only [lowT, cost_bind, cost_pure, cost_mapL, cost_tick, val_mapL, p1, Nat.add_zero]; rfl
  refine ⟨by rw [ev]; exact ⟨⟨h, hk⟩, ⟨le_rfl, Nat.le_add_right _ _, hs⟩, rfl, by unfold lowStU; rw [evsP_self]; exact s1, by unfold lowStU; rw [evsP_self]; exact s2.le⟩, ?_⟩
  have g := lowQ_path C en (h.two (not_leaf hk))
  have b := start_sum (D := lowQ C en) (W := maxU C.n C.S) (m := en.pts.length) hκ le_rfl (S_one C)
  have z := C.sized
  rw [ec]
  exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add p2 (s3.trans b)) _) _).trans (build_free hu hκ (S_one C) z.R_one z.H_pos g.1 g.2 z.R_cube z.first)

theorem lowU_edit (hV : PieceGood O V Pr) (H : LowU V Pr C s t en x φ) (hE : t < s + sizeE C.n C.S) (ht : t < C.zs.length) (see : en.term.Sees C.zs[t].head.2) {u : ℕ} (hu : kitPrice Pr (gridN C.n) C.ws.length ≤ u) :
    let r := (lowU O).edit C.par x C.zs[t].head C.zs[t].fill
    ∃ φ', LowU V Pr C s (t + 1) en r.val φ' ∧ r.cost + φ' ≤ φ + 20000000 * u ^ 2 * C.S := by
  intro r
  obtain ⟨φ', a1, a2⟩ := lowU_event hV H hE ht
  rw [ite_eq_left see] at a2
  have hκ : 2 * DynLIS.CubeOuter.lg (gridN C.n) + 3 ≤ kitPrice Pr (gridN C.n) C.ws.length := Nat.le_add_left _ _
  have z := C.sized
  have b := event_sum (D := lowQ C en) (W := maxU C.n C.S) hκ le_rfl z.G_one
  have g := lowQ_path C en (H.born.1.two (not_leaf H.born.2))
  have p : lowPrice (lowQ C en) (kitPrice Pr (gridN C.n) C.ws.length) (gridN C.n) (maxU C.n C.S) + 1 ≤ 20000000 * u ^ 2 * C.S := b.trans (edit_free hu hκ (S_one C) z.R_one z.H_pos g.1 g.2 z.R_cube z.save)
  have ec : r.cost = (eventL (kitU O C.par) x.1 x.2 ⟨half C.zs[t].head, C.zs[t].fill⟩).cost := by simp only [r, lowU, cost_bind, cost_pure, Nat.add_zero]
  exact ⟨φ', a1, by rw [ec]; omega⟩

theorem lowU_keep (hV : PieceGood O V Pr) (H : LowU V Pr C s t en x φ) (hE : t < s + sizeE C.n C.S) (ht : t < C.zs.length) (see : ¬ en.term.Sees C.zs[t].head.2) : LowU V Pr C s (t + 1) en x φ := by
  obtain ⟨φ', a1, a2⟩ := lowU_event hV H hE ht
  have eq : eventL (kitU O C.par) x.1 x.2 ⟨half C.zs[t].head, C.zs[t].fill⟩ = pure x.2 := by
    rw [H.data]; unfold eventL; exact ite_eq_right see
  rw [ite_eq_right see] at a2
  rw [eq] at a1 a2
  exact { a1 with pot := a1.pot.trans ((Nat.le_add_left _ _).trans a2) }

/-- **`LowQuery`** returns `T(x,z)`, in `Õ(GR)` steps: "replay the at most `G` later events … on the query's own copy … in `Õ(GR)`". -/
theorem lowU_ask (hV : PieceGood O V Pr) (H : LowU V Pr C s t en x φ) {i j : ℤ} (hij : en.term.Has i j) {u : ℕ} (hu : kitPrice Pr (gridN C.n) C.ws.length ≤ u) : let r := (lowU O).ask C.par x i j
    r.val = C.H t i j ∧ r.cost ≤ 20000000 * u ^ 2 * (sizeG C.n C.S * sizeR C.n C.S) := by
  intro r
  obtain ⟨⟨h, hk⟩, ⟨d1, d2, d3⟩, hd, ⟨⟨Ps, I⟩, -, ⟨P₀, vs₀, vs, -, -, f3, f4⟩, f5, f6, f7⟩, -⟩ := H
  have F := lowQ_fits h hk
  have T := All.low_tools hV (chiOf C.ws) F
  have cr := h.ok.cross (not_leaf hk)
  have hκ : 2 * DynLIS.CubeOuter.lg (gridN C.n) + 3 ≤ kitPrice Pr (gridN C.n) C.ws.length := Nat.le_add_left _ _
  have eP : (lowStU C s t en).P = ptsP C.toCtx t := (LowData.run_P _ _).trans (sinceP C.toCtx d1 d3).1
  obtain ⟨a1, a2⟩ := queryT_spec F.ok T.good (by omega) I.one (x := i) (z := j) hij.1 (by change i < en.term.v; have := hij.2.1; omega) hij.2.2.1 hij.2.2.2.1 f3 f5 f6 f4
  have short := I.short
  rw [← f7.2] at short
  have ek : kitU O C.par = kitO O (gridN C.n) (lowQ C en).S (chiOf C.ws) := kitU_eq O C
  have er : r = queryT (kitO O (gridN C.n) (lowQ C en).S (chiOf C.ws)) (lowQ C en).x₁ x.2 i j := by rw [← ek, ← hd]; rfl
  rw [← er] at a1 a2
  rw [eP] at a1
  have z := C.sized
  exact ⟨a1.trans (scoreP C.toCtx t i j).symm, (a2.trans (query_sum hκ le_rfl short)).trans (ask_free hu hκ z.R_one (lowQ_path C en (h.two (not_leaf hk))).1 le_rfl)⟩

/-- **The low rectangles with free sizes keep the contract of a term** (`TermGood` of `QSpec.lean`), for one constant and one power of the logarithm.  `kit_unit Pr a c` (`FWholeOps.lean`) gives `K`, `e` with `hK`. -/
theorem lowU_good (hV : PieceGood O V Pr) {K e : ℕ} (hK : ∀ C : Ctx a c, kitPrice Pr (gridN C.n) C.ws.length ≤ unit K e C.n ∧ C.ws.length + 1 ≤ unit K e C.n) :
    TermGood (a := a) (c := c) (lowU O) (LowU V Pr) .low (20000000 * K ^ 2) (2 * e) := by
  have ex : ∀ n, unit (20000000 * K ^ 2) (2 * e) n = 20000000 * unit K e n ^ 2 := fun n => by unfold unit; ring
  exact {
    build := fun C s en hs hb hk => by rw [ex, hk]; exact lowU_build hV hb hk hs (hK C.toCtx).1
    keep := fun C s t en x φ H _ hE h see => lowU_keep hV H hE h see
    edit := fun C s t en x φ H _ hE h see => by rw [ex]; exact lowU_edit hV H hE h see (hK C.toCtx).1
    ask := fun C s t en x φ H _ _ i j hij => by
      obtain ⟨a1, a2⟩ := lowU_ask hV H hij (hK C.toCtx).1
      exact ⟨a1, by rw [ex]; exact a2.trans (Nat.mul_le_mul_left _ C.sized.low)⟩ }

/-- A larger constant and a larger power are allowed. -/
theorem TermGood.up {T : BelowHalf.Frame.TermOps} {Inv : Run a c → ℕ → ℕ → Entry → T.State → ℕ → Prop} {k : Kind} {K K' e e' : ℕ} (h : TermGood T Inv k K e) (hK : K ≤ K') (he : e ≤ e') : TermGood T Inv k K' e' := by
  have um : ∀ n m, unit K e n * m ≤ unit K' e' n * m := fun n m => Nat.mul_le_mul_right _ (Nat.mul_le_mul hK (Nat.pow_le_pow_right (lg_pos n) he))
  exact {
    build := fun C s en h1 h2 h3 => (h.build C s en h1 h2 h3).imp id (·.trans (um _ _))
    keep := h.keep
    edit := fun C s t en x φ h1 h2 h3 h4 h5 => by
      obtain ⟨φ', a1, a2⟩ := h.edit C s t en x φ h1 h2 h3 h4 h5
      exact ⟨φ', a1, a2.trans (Nat.add_le_add_left (um _ _) _)⟩
    ask := fun C s t en x φ h1 h2 h3 i j h4 => (h.ask C s t en x φ h1 h2 h3 i j h4).imp id (·.trans (um _ _)) }

/-- **For `Parts`**: with any small piece that has the contract of `lem:piece`, and for each number of operations and each error, the low rectangles have the contract, with `K` and `e` that depend on nothing else. -/
theorem low_part (hO : ∃ (V : PieceInv ι γ τ ν) (P : Price), PieceGood O V P) (a c : ℕ) : ∃ Inv, ∃ K e : ℕ, TermGood (a := a) (c := c) (lowU O) Inv .low K e := by
  obtain ⟨V, Pr, hV⟩ := hO
  obtain ⟨K, e, hK⟩ := kit_unit Pr a c
  exact ⟨LowU V Pr, _, _, lowU_good hV hK⟩

/-- The library's small piece is one. -/
theorem low_lib (a c : ℕ) : ∃ Inv, ∃ K e : ℕ, TermGood (a := a) (c := c) (lowU (BelowHalf.Piece.pieceOps BelowHalf.Piece.innerK)) Inv .low K e := by
  obtain ⟨Pr, V, hV⟩ := BelowHalf.Piece.pieceGood
  exact low_part ⟨V, Pr, hV⟩ a c

end RangeLIS.PaperText.Below.Trade
