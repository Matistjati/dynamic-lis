import RangeLIS.PaperText.LOps
import RangeLIS.PaperText.LSince

/-!
# A high rectangle in the whole algorithm, for any small piece and with the division of the text

As `FWholeHigh.lean`, for `highA O`: any small piece `O` with the contract of `lem:piece`, and slots in steps of one.  So each route has the main cuts of `lem:tiling`: the multiples of `S²`, and every `R²`-th source.
`rows_event`: one event at a layer.  `askRows_spec`: the best offer of the pivots, **in `Õ(R³)` steps**.
-/

namespace RangeLIS.PaperText.Below.All
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf (layersS layersS_spec layersS_cost Entry)
open RangeLIS.BelowHalf.Piece (PieceOps PieceInv PieceGood)
open RangeLIS.BelowHalf.Frame (Ctx Born layer_marks side_pos small_R)
open RangeLIS.BelowHalf.Route (four_eq)
open RangeLIS.BelowHalf.Odds (gridN)
open RangeLIS.BelowHalf.Scale (side)
open DynLIS.CubeOuter (Price)

variable {a c : ℕ} {C : Ctx a c} {s t : ℕ} {en : Entry} {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {V : PieceInv ι γ τ ν} {Pr : Price}

theorem kitE_eq (O : PieceOps ι γ τ ν) (C : Ctx a c) : kitE O C.env = kitO O (gridN C.n) (side C.n ^ 4) (chiOf C.ws) := by
  unfold kitE
  rw [ofFn_chi, four_eq]; rfl

theorem lastS_eq (C : Ctx a c) : lastS C.env = (xP C : ℕ) := by
  unfold lastS xP
  exact congrArg Nat.cast (Nat.mul_div_cancel_left C.f.length (by norm_num))

/-- A layer with its two routes, for the time from `s` to `t`. -/
def RowsAt (V : PieceInv ι γ τ ν) (Pr : Price) (C : Ctx a c) (s t : ℕ) (l w : ℤ) (vs : List Pt) (p : TPair Twin (VerO ι γ) (NmO ν)) (φ : ℕ) : Prop :=
  TwoAt V Pr (chiOf C.ws) (side C.n) (side C.n ^ 4) (gridN C.n) (nY C) l w (xP C) (vs.map half) (ptsP C s) (evsP C s t) p φ

/-- **A high rectangle at the date `t`**, born at the date `s`. -/
structure HighA (V : PieceInv ι γ τ ν) (Pr : Price) (C : Ctx a c) (s t : ℕ) (en : Entry) (x : (ℤ × ℤ) × List (TPair Twin (VerO ι γ) (NmO ν))) (φ : ℕ) : Prop where
  born : Born C s en ∧ en.term.kind = .high
  dates : s ≤ t ∧ t ≤ s + side C.n ^ 5 ∧ t ≤ C.zs.length
  span : x.1 = (en.term.l, en.term.w)
  rows : ∃ φ' ≤ φ, AllAt (RowsAt V Pr C s t en.term.l en.term.w) (layersS 256 C.ws en.pts).val.2 x.2 φ'

theorem two_good {R S n : ℕ} {l w : ℤ} {vs : List Pt} (h : Row R S n l w (xP C) vs) (h1 : w ≤ (nY C : ℕ)) (h2 : nY C ≤ n) (hs : s ≤ t) (ht : t ≤ C.zs.length) :
    TwoGood (chiOf C.ws) R S (nY C) l w (xP C) vs (ptsP C s) (evsP C s t) := by
  obtain ⟨-, -, g1, g2⟩ := sinceP C hs ht
  exact twoGood_of_hist h h1 h2 g1 g2

/-- One event at a layer, in the span or not: `Õ(S + R³·R + R²·R²)`, equation (pairs). -/
theorem rows_event (hV : PieceGood O V Pr) (h : Born C s en) (hk : en.term.kind = .high) (hs : s ≤ t) (ht : t < C.zs.length) {vs : List Pt} (hv : vs ∈ (layersS 256 C.ws en.pts).val.2)
    {p : TPair Twin (VerO ι γ) (NmO ν)} {φ : ℕ} (hp : RowsAt V Pr C s t en.term.l en.term.w vs p φ) :
    let q := twoEv (kitE O C.env) (side C.n ^ 4) (nY C) en.term.l en.term.w (xP C) p (half C.zs[t].head) C.zs[t].fill
    ∃ φ', RowsAt V Pr C s (t + 1) en.term.l en.term.w vs q.val φ' ∧ q.cost + φ' ≤ φ + if en.term.Sees C.zs[t].head.2 then 3480 * kitPrice Pr (gridN C.n) C.ws.length * side C.n ^ 4 else 0 := by
  have hr := row_high h hk hv
  have ok := (sinceP C (hs.trans (Nat.le_succ t)) ht).2.1
  have g := two_good hr (born_top h) (nY_le C) (hs.trans (Nat.le_succ t)) ht
  rw [evsP_succ C hs ht] at ok g
  intro q
  have e := twoAt_event hV hr (born_top h) (by exact_mod_cast nY_le C) (ptsP_one C s) (slots_in C s) ok g (head_slot C ht) hp
  rw [← kitE_eq] at e
  obtain ⟨φ', e1, e2⟩ := e
  refine ⟨φ', by unfold RowsAt; rw [evsP_succ C hs ht]; exact e1, e2.trans (Nat.add_le_add_left (le_of_eq ?_) _)⟩
  have m : 120 * kitPrice Pr (gridN C.n) C.ws.length * (side C.n ^ 4 + 28 * side C.n ^ 4) = 3480 * kitPrice Pr (gridN C.n) C.ws.length * side C.n ^ 4 := by ring
  rw [m]; rfl

/-! ### Queries -/

/-- **The best offer of the pivots of all layers**, "found in `Õ(R³)` time, without looking at any piece". -/
theorem askRows_spec (hV : PieceGood O V Pr) (h : Born C s en) (hk : en.term.kind = .high) (hs : s ≤ t) (ht : t ≤ C.zs.length) {x z : ℤ} (hx : en.term.l ≤ x) (hz : z ≤ en.term.w) :
    ∀ {L : List (List Pt)} {rows : List (TPair Twin (VerO ι γ) (NmO ν))} {φ : ℕ} (m : ℤ), (∀ vs ∈ L, vs ∈ (layersS 256 C.ws en.pts).val.2) → AllAt (RowsAt V Pr C s t en.term.l en.term.w) L rows φ → m ≤ tr (ptsP C t) 0 (xP C) x z →
    let r := askRows (kitE O C.env) (nY C) x z rows m
    m ≤ r.val ∧ r.val ≤ tr (ptsP C t) 0 (xP C) x z ∧ (∀ vs ∈ L, ∀ p ∈ vs.map half, x ≤ p.2 → p.2 ≤ z → (offer (ptsP C t) 0 (xP C) x z p : ℤ) ≤ r.val) ∧
      r.cost ≤ (side C.n ^ 3 * (2 * kitPrice Pr (gridN C.n) C.ws.length + 3) + 4) * L.length + 1
  | [], [], _, m, _, .nil, hm => ⟨le_rfl, hm, fun _ h => absurd h List.not_mem_nil, by simp [askRows]⟩
  | vs :: L, p :: rows, _, m, hL, .cons h1 h2, hm => by
    have hv := hL vs List.mem_cons_self
    have hr := row_high h hk hv
    obtain ⟨ts, t1, t2⟩ := twoAt_ask hV hr (born_top h) (by exact_mod_cast nY_le C) h1
    rw [(sinceP C hs ht).1] at t1
    rw [← kitE_eq] at t1 t2
    obtain ⟨a1, a2⟩ := t2 x z m
    obtain ⟨o1, o2, o3, o4⟩ := offersT_spec (K := kitE O C.env) (n := nY C) hx hz m t1
    rw [← a1] at o1 o2 o3
    have top : (askTwo (kitE O C.env) (nY C) x z p m).val ≤ tr (ptsP C t) 0 (xP C) x z := by
      rcases o3 with o3 | ⟨q, hq, q1, q2, o3⟩
      · rw [o3]; exact hm
      · rw [o3]
        exact_mod_cast offer_le (ptsP_one C t).slotInj (hr.slot q hq).1 (hr.slot q hq).2 q1 q2
    obtain ⟨g1, g2, g3, g4⟩ := askRows_spec hV h hk hs ht hx hz (askTwo (kitE O C.env) (nY C) x z p m).val (fun vs h => hL vs (List.mem_cons_of_mem _ h)) h2 top
    intro r
    have ev : r.val = (askRows (kitE O C.env) (nY C) x z rows (askTwo (kitE O C.env) (nY C) x z p m).val).val := by simp only [r, askRows, val_bind]
    have ec : r.cost = 1 + ((askTwo (kitE O C.env) (nY C) x z p m).cost + (askRows (kitE O C.env) (nY C) x z rows (askTwo (kitE O C.env) (nY C) x z p m).val).cost) := by simp only [r, askRows, cost_bind, cost_tick]
    rw [ev, ec]
    refine ⟨o1.trans g1, g2, fun vs' hv' q hq q1 q2 => ?_, ?_⟩
    · rcases List.mem_cons.1 hv' with rfl | hv'
      · exact (o2 q hq q1 q2).trans g1
      · exact g3 vs' hv' q hq q1 q2
    · have f := (layer_marks h hk hv).few
      rw [List.length_map] at a2 o4
      have k : vs.length * (2 * kitPrice Pr (gridN C.n) C.ws.length + 3) ≤ side C.n ^ 3 * (2 * kitPrice Pr (gridN C.n) C.ws.length + 3) := Nat.mul_le_mul_right _ f
      have k' : vs.length * (2 * kitPrice Pr (gridN C.n) C.ws.length + 3) = vs.length * (2 * kitPrice Pr (gridN C.n) C.ws.length + 1) + 2 * vs.length := by ring
      rw [List.length_cons, Nat.mul_add, Nat.mul_one, a2]
      omega

/-! ### The start -/

/-- One layer: the pivots with halved slots, and both routes. -/
theorem layerA_spec (hV : PieceGood O V Pr) (h : Born C s en) (hk : en.term.kind = .high) (hs : s ≤ C.zs.length) {vs : List Pt} (hv : vs ∈ (layersS 256 C.ws en.pts).val.2) :
    let r := layerA O C.env en.term.l en.term.w (en.pts.map half) vs
    RowsAt V Pr C s s en.term.l en.term.w vs r.val 0 ∧ r.cost ≤ 122 * kitPrice Pr (gridN C.n) C.ws.length * (en.pts.length + 15 * side C.n ^ 3 * side C.n ^ 4) + 4032 * side C.n ^ 4 := by
  intro r
  have hr := row_high h hk hv
  have g := two_good hr (born_top h) (nY_le C) le_rfl hs
  rw [evsP_self] at g
  have := twoAt_birth hV hr (born_top h) (by exact_mod_cast nY_le C) (ptsP_one C s) (slots_in C s) g
  rw [← kitE_eq, ← born_pts h] at this
  obtain ⟨a1, a2⟩ := this
  have e : r = (do let us ← mapL half vs; twoT (kitE O C.env) (staticT (gridN C.n)) (side C.n) (side C.n ^ 4) (nY C) en.term.l en.term.w (xP C) us (en.pts.map half)) := by
    simp only [r, layerA, lastS_eq, ← four_eq]; rfl
  refine ⟨?_, ?_⟩
  · unfold RowsAt; rw [evsP_self, e, val_bind, val_mapL]; exact a1
  · rw [e, cost_bind, val_mapL, cost_mapL]
    rw [List.length_map] at a2
    have f := (layer_marks h hk hv).few
    have R34 := (small_R C.n).2.2
    have R4 : 1 ≤ side C.n ^ 4 := Nat.pow_pos (side_pos _)
    omega

end RangeLIS.PaperText.Below.All
