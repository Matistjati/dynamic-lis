import RangeLIS.PaperText.VHigh

/-!
# One layer of a high rectangle in time

With `κ` = `kitPrice` (an operation of a profile), `F` = `lg + 2` (levels of the halving trees), `U` = `pickV` (the unit price of the selector):
* `layerV_build`: `52 κF² (m + (12R + k + 1) S) + U (1 + k + 2Λ) + 4k + 4` steps for `m` points and `k` pivots.
* **`layerV_event`**: an event in the span: `2600 κF² S + U (1 + k + 2S) + 5k + 5` steps, with the account.
* `layerV_keep`: another event changes nothing.
* `layerV_read`: the best offer of the pivots of the layer, `U (1 + min(D,k))` steps.
-/

namespace RangeLIS.PaperText.Below.Trade
open Finset RangeLIS.Steps RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf (layersS Entry Kind)
open RangeLIS.BelowHalf.Route (back back_spec)
open RangeLIS.BelowHalf.Piece (PieceOps PieceInv PieceGood)
open RangeLIS.BelowHalf.Odds (gridN)
open DynLIS.CubeOuter (Price lg)

variable {a c : ℕ} {C : Run a c} {s t : ℕ} {en : Entry} {vs : List Pt} {ι γ τ ν ζ : Type} {O : PieceOps ι γ τ ν} {V : PieceInv ι γ τ ν} {Pr R : Price} {P : PickOps (Array (TPivot Twin)) ζ}
  {inv : PickInv (Array (TPivot Twin)) ζ} {φ : ℕ} {x : TPair Twin (VerO ι γ) (NmO ν) × ζ}

/-- "since the birth of the route all high rectangles of the pieces are good at all dates while they are in use" (`lem:route`): so it is for both routes of a layer. -/
theorem goodV (h : Born C s en) (hk : en.term.kind = .high) (hv : vs ∈ (layersS 256 C.ws en.pts).val.2) (hs : s ≤ t) (ht : t ≤ C.zs.length) :
    TwoGoodV (chiOf C.ws) (lg (gridN C.n)) (12 * sizeR C.n C.S) C.S (nY C.toCtx : ℕ) en.term.l en.term.w (xP C.toCtx : ℕ) (vs.map half) (ptsP C.toCtx s) (evsP C.toCtx s t) := by
  obtain ⟨-, -, g1, g2⟩ := sinceP C.toCtx hs ht
  have r := rowV_high h hk hv
  have top := h.top
  have t := r.turned top (by exact_mod_cast nY_le C.toCtx)
  exact ⟨RouteData.allGood_of_hist r.ok ⟨rfl, r.range.1, top, fun i => (r.slot _ (List.getElem_mem i.2)).1⟩ g1 _ [] _ rfl (RouteData.start_birth r.ok []) rfl,
    RouteData.allGood_of_hist t.ok ⟨rfl, t.range.1, by change ((nY C.toCtx : ℕ) : ℤ) - en.term.l ≤ (nY C.toCtx : ℕ); have := r.range.1; omega, fun i => (t.slot _ (List.getElem_mem i.2)).1⟩ g2 _ [] _ rfl
      (RouteData.start_birth t.ok []) rfl⟩

/-- **The array of the profiles**: in `3k + 3` steps, and the selector can read the legs. -/
theorem legs_ok (hV : PieceGood O V Pr) (h : Born C s en) (hk : en.term.kind = .high) (hv : vs ∈ (layersS 256 C.ws en.pts).val.2) (hs : s ≤ t) (ht : t ≤ C.zs.length)
    {p : TPair Twin (VerO ι γ) (NmO ν)} (hp : PairAtV V Pr C s t en vs p φ) : (legsT p).cost = 3 * vs.length + 3 ∧
      PickReads (legsQ O C.par) (readV Pr C) (boxV C en) 0 (xP C.toCtx : ℕ) (vs.map half).length (pivOf (vs.map half)) (legsT p).val (spanV (ptsP C.toCtx t) en.term.l en.term.w) := by
  have r := rowV_high h hk hv
  obtain ⟨a1, a2, a3⟩ := pairV_read hV r h.top (by exact_mod_cast nY_le C.toCtx) hp
  rw [(sinceP C.toCtx hs ht).1] at a2
  obtain ⟨l1, l2⟩ := legsT_spec rfl a3 a1 a2.length_eq.symm
  rw [List.length_map] at l2
  refine ⟨l2, ?_⟩
  rw [l1, legsQ_eq]
  exact legsV_reads a2 ⟨rfl, rfl⟩ r.inside

/-- **A layer at its birth.** -/
theorem layerV_build (hV : PieceGood O V Pr) (hO : LayerPick P inv R) (h : Born C s en) (hk : en.term.kind = .high) (hv : vs ∈ (layersS 256 C.ws en.pts).val.2) (hs : s ≤ C.zs.length) :
    let r := layerV O P C.par (lg (gridN C.n)) (boxV C en) (en.pts.map half) vs
    RowsAtV O V Pr R inv C s s en vs r.val 0 ∧ r.cost ≤ 52 * kitPrice Pr (gridN C.n) C.ws.length * (lg (gridN C.n) + 2) ^ 2 * (en.pts.length + (12 * sizeR C.n C.S + vs.length + 1) * C.S) +
      pickV Pr R C * (1 + vs.length + 2 * lamV en) + 4 * vs.length + 4 := by
  intro r
  have rw' := rowV_high h hk hv
  have g := goodV h hk hv le_rfl hs
  rw [evsP_self] at g
  have b := pairV_birth hV rw' h.top (by exact_mod_cast nY_le C.toCtx) (ptsP_one C.toCtx s) (All.slots_in C.toCtx s) g
  rw [← kitU_eq, ← h.pts] at b
  obtain ⟨b1, b2⟩ := b
  set p := pairV (kitU O C.par) (staticT (gridN C.n)) (lg (gridN C.n)) (12 * sizeR C.n C.S) C.S (nY C.toCtx : ℕ) en.term.l en.term.w (xP C.toCtx : ℕ) (vs.map half) (en.pts.map half) with hp
  have b1' : PairAtV V Pr C s s en vs p.val 0 := by unfold PairAtV; rw [evsP_self]; exact b1
  obtain ⟨l1, l2⟩ := legs_ok hV h hk hv le_rfl hs b1'
  obtain ⟨o1, -, -⟩ := hO (boxV C en) (legsQ O C.par) (readV Pr C) 0 (xP C.toCtx : ℕ) (vs.map half).length (2 * lamV en) (pivOf (vs.map half)) (layer_ok h hk hv)
  obtain ⟨o2, o3⟩ := o1 (legsT p.val).val _ (span_ok h hk le_rfl (Nat.le_add_right _ _) hs) l2
  rw [pivList_of] at o2 o3
  have er : r = (do
      let us ← mapL half vs
      let p ← pairV (kitU O C.par) (staticT (gridN C.n)) (lg (gridN C.n)) (12 * sizeR C.n C.S) C.S (nY C.toCtx : ℕ) en.term.l en.term.w (xP C.toCtx : ℕ) us (en.pts.map half)
      let a ← legsT p
      let st ← P.build (boxV C en) (legsQ O C.par) us a
      return (p, st)) := by simp only [r, layerV, lastS_par]; rfl
  have ev : r.val = (p.val, (P.build (boxV C en) (legsQ O C.par) (vs.map half) (legsT p.val).val).val) := by rw [er]; simp only [val_bind, val_pure, val_mapL, ← hp]
  have ec : r.cost = vs.length + 1 + (p.cost + ((legsT p.val).cost + (P.build (boxV C en) (legsQ O C.par) (vs.map half) (legsT p.val).val).cost)) := by
    rw [er]; simp only [cost_bind, cost_pure, val_mapL, cost_mapL, ← hp, Nat.add_zero]
  refine ⟨⟨0, 0, by rw [Nat.mul_zero], by rw [ev]; exact b1', _, by rw [ev]; exact o2⟩, ?_⟩
  rw [List.length_map] at o3
  rw [List.length_map, List.length_map] at b2
  have o3' : (P.build (boxV C en) (legsQ O C.par) (vs.map half) (legsT p.val).val).cost ≤ pickV Pr R C * (1 + vs.length + 2 * lamV en) := o3
  rw [ec, l1]
  omega

/-- `2Λ ≤ 2S · D`. -/
theorem period_sum (h : Born C s en) (hk : en.term.kind = .high) : 2 * lamV en ≤ 2 * C.S * perV C.S (lamV en) := by
  have big := h.big hk
  have SH : C.S ≤ sizeH C.n C.S := by rw [C.sized.H_eq]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos C.sized.R_one)
  have := (perV_spec (S_one C) (show C.S ≤ lamV en by omega)).2.1
  calc 2 * lamV en ≤ 2 * (C.S * perV C.S (lamV en)) := Nat.mul_le_mul_left _ this
    _ = _ := by ring

/-- **An event in the span, at one layer**: `Õ(S)` with the account. -/
theorem layerV_event (hV : PieceGood O V Pr) (hO : LayerPick P inv R) (h : Born C s en) (hk : en.term.kind = .high) (hv : vs ∈ (layersS 256 C.ws en.pts).val.2) (hs : s ≤ t) (hE : t < s + sizeE C.n C.S)
    (ht : t < C.zs.length) (see : en.term.Sees C.zs[t].head.2) (hx : RowsAtV O V Pr R inv C s t en vs x φ) : let r := eventV O P C.par (boxV C en) (half C.zs[t].head) C.zs[t].fill x
    ∃ φ', RowsAtV O V Pr R inv C s (t + 1) en vs r.val φ' ∧ r.cost + φ' ≤ φ + (2600 * kitPrice Pr (gridN C.n) C.ws.length * (lg (gridN C.n) + 2) ^ 2 * C.S + pickV Pr R C * (1 + vs.length + 2 * C.S) + 5 * vs.length + 5) := by
  intro r
  obtain ⟨φ₁, j, rfl, x1, legs, x2⟩ := hx
  have hs1 := hs.trans (Nat.le_succ t)
  have rw' := rowV_high h hk hv
  have ok := (sinceP C.toCtx hs1 ht).2.1
  have g := goodV h hk hv hs1 ht
  rw [evsP_succ C.toCtx hs ht] at ok g
  have e := pairV_event hV rw' h.top (by exact_mod_cast nY_le C.toCtx) (ptsP_one C.toCtx s) (All.slots_in C.toCtx s) ok g (All.head_slot C.toCtx ht) see x1
  rw [← kitU_eq, (sinceP C.toCtx hs ht.le).1, ← evsP_succ C.toCtx hs ht, (sinceP C.toCtx hs1 ht).1] at e
  obtain ⟨⟨φ₂, e1, e2⟩, ws, w1, w2, w3⟩ := e
  set p := twoEvV (kitU O C.par) C.S (nY C.toCtx : ℕ) en.term.l en.term.w (xP C.toCtx : ℕ) x.1 (evH C.zs[t]).c (evH C.zs[t]).ins with hp
  obtain ⟨l1, l2⟩ := legs_ok hV h hk hv hs1 ht e1
  obtain ⟨b1, b2⟩ := back_spec p.val.2.2 []
  rw [List.append_nil, w2] at b1
  have lw := w3.length_eq
  rw [List.length_map] at lw
  have lb : p.val.2.2.length = vs.length := by
    have := congrArg List.length w2
    rw [List.length_reverse, List.length_map] at this; omega
  obtain ⟨q1, q2⟩ := reportT_spec (nY C.toCtx : ℕ) ws
  rw [← w1] at q1 q2
  have ch := reportT_changed (q := boxV C en) w3 ⟨rfl, rfl⟩ rw'.inside
  obtain ⟨-, o1, -⟩ := hO (boxV C en) (legsQ O C.par) (readV Pr C) 0 (xP C.toCtx : ℕ) (vs.map half).length (2 * lamV en) (pivOf (vs.map half)) (layer_ok h hk hv)
  have o := o1 _ _ _ j (legsT p.val.1).val _ _ x2 (span_ok h hk hs1 hE ht) (span_step ht see) l2 ch
  set rep := ws.map fun w => (bandOf (nY C.toCtx : ℕ) w.2, jumpOf w.1) with hrep
  have er : r = (do
      let r ← twoEvV (kitU O C.par) C.S (nY C.toCtx : ℕ) en.term.l en.term.w (xP C.toCtx : ℕ) x.1 (evH C.zs[t]).c (evH C.zs[t]).ins
      let a ← legsT r.1
      let us ← back r.2.2 []
      let rep ← reportT (nY C.toCtx : ℕ) r.2.1 us
      let st ← P.event (boxV C en) (legsQ O C.par) x.2 a rep
      return (r.1, st)) := by simp only [r, eventV, lastS_par]; rfl
  have ev : r.val = (p.val.1, (P.event (boxV C en) (legsQ O C.par) x.2 (legsT p.val.1).val rep).val) := by
    rw [er]; simp only [val_bind, val_pure, ← hp, b1, q1]
  have ec : r.cost = p.cost + ((legsT p.val.1).cost + (vs.length + 1 + (vs.length + 1 + (P.event (boxV C en) (legsQ O C.par) x.2 (legsT p.val.1).val rep).cost))) := by
    rw [er]; simp only [cost_bind, cost_pure, ← hp, b1, b2, lb, q1, q2, ← lw, Nat.add_zero]
  have e2' : p.cost + φ₂ ≤ φ₁ + 2600 * kitPrice Pr (gridN C.n) C.ws.length * (lg (gridN C.n) + 2) ^ 2 * C.S := e2
  rcases o with ⟨-, o2, o3⟩ | ⟨o1, o2, o3⟩
  · refine ⟨φ₂ + pickV Pr R C * (2 * C.S) * (j + 1), ⟨φ₂, j + 1, rfl, by rw [ev]; exact e1, _, by rw [ev]; exact o2⟩, ?_⟩
    have o3' : (P.event (boxV C en) (legsQ O C.par) x.2 (legsT p.val.1).val rep).cost ≤ pickV Pr R C * (1 + vs.length) := by rw [List.length_map] at o3; exact o3
    have m1 : pickV Pr R C * (2 * C.S) * (j + 1) = pickV Pr R C * (2 * C.S) * j + pickV Pr R C * (2 * C.S) := by ring
    have m2 : pickV Pr R C * (1 + vs.length + 2 * C.S) = pickV Pr R C * (1 + vs.length) + pickV Pr R C * (2 * C.S) := by ring
    rw [ec, l1]
    omega
  · refine ⟨φ₂, ⟨φ₂, 0, by rw [Nat.mul_zero]; rfl, by rw [ev]; exact e1, _, by rw [ev]; exact o2⟩, ?_⟩
    have o3' : (P.event (boxV C en) (legsQ O C.par) x.2 (legsT p.val.1).val rep).cost ≤ pickV Pr R C * (1 + vs.length + 2 * lamV en) := by rw [List.length_map] at o3; exact o3
    have o1' : j + 1 = perV C.S (lamV en) := o1
    have per := period_sum h hk
    rw [← o1'] at per
    have m0 : pickV Pr R C * (2 * lamV en) ≤ pickV Pr R C * (2 * C.S * (j + 1)) := Nat.mul_le_mul_left _ per
    have m1 : pickV Pr R C * (2 * C.S * (j + 1)) = pickV Pr R C * (2 * C.S) * j + pickV Pr R C * (2 * C.S) := by ring
    have m2 : pickV Pr R C * (1 + vs.length + 2 * C.S) = pickV Pr R C * (1 + vs.length) + pickV Pr R C * (2 * C.S) := by ring
    have m3 : pickV Pr R C * (1 + vs.length + 2 * lamV en) = pickV Pr R C * (1 + vs.length) + pickV Pr R C * (2 * lamV en) := by ring
    rw [ec, l1]
    omega

/-- An event outside of the span changes nothing. -/
theorem layerV_keep (hV : PieceGood O V Pr) (h : Born C s en) (hk : en.term.kind = .high) (hv : vs ∈ (layersS 256 C.ws en.pts).val.2) (hs : s ≤ t)
    (ht : t < C.zs.length) (see : ¬ en.term.Sees C.zs[t].head.2) (hx : RowsAtV O V Pr R inv C s t en vs x φ) : RowsAtV O V Pr R inv C s (t + 1) en vs x φ := by
  obtain ⟨φ₁, j, rfl, x1, legs, x2⟩ := hx
  have hs1 := hs.trans (Nat.le_succ t)
  have ok := (sinceP C.toCtx hs1 ht).2.1
  have g := goodV h hk hv hs1 ht
  rw [evsP_succ C.toCtx hs ht] at ok g
  refine ⟨φ₁, j, rfl, ?_, legs, by rw [span_same ht see]; exact x2⟩
  unfold PairAtV
  rw [evsP_succ C.toCtx hs ht]
  exact pairV_out (e := evH C.zs[t]) hV (rowV_high h hk hv) h.top (by exact_mod_cast nY_le C.toCtx) (ptsP_one C.toCtx s) (All.slots_in C.toCtx s) see ok g (All.head_slot C.toCtx ht) x1

/-- **A query at one layer**: the best offer of its pivots, or nothing if no pivot has a height in `[y,z]`. -/
theorem layerV_read (hO : LayerPick P inv R) (h : Born C s en) (hk : en.term.kind = .high) (hv : vs ∈ (layersS 256 C.ws en.pts).val.2) (hx : RowsAtV O V Pr R inv C s t en vs x φ)
    {y z : ℤ} (hyz : en.term.Has y z) : let r := P.read (boxV C en) (legsQ O C.par) x.2 y z
    (∀ v ∈ r.val, ∃ p ∈ vs.map half, y ≤ p.2 ∧ p.2 ≤ z ∧ v = (offer (ptsP C.toCtx t) 0 (xP C.toCtx) y z p : ℕ)) ∧
      (∀ p ∈ vs.map half, y ≤ p.2 → p.2 ≤ z → ∃ v ∈ r.val, ((offer (ptsP C.toCtx t) 0 (xP C.toCtx) y z p : ℕ) : ℤ) ≤ v) ∧ r.cost ≤ pickV Pr R C * (1 + min (perV C.S (lamV en)) vs.length) := by
  intro r
  obtain ⟨φ₁, j, rfl, x1, legs, x2⟩ := hx
  obtain ⟨-, -, o1⟩ := hO (boxV C en) (legsQ O C.par) (readV Pr C) 0 (xP C.toCtx : ℕ) (vs.map half).length (2 * lamV en) (pivOf (vs.map half)) (layer_ok h hk hv)
  obtain ⟨a1, a2⟩ := o1 _ _ _ j y z x2 hyz.1 hyz.2.1 hyz.2.2.1 hyz.2.2.2.1
  rw [List.length_map] at a2
  have ins := (rowV_high h hk hv).inside
  have val : ∀ i : ℕ, (hi : i < (vs.map half).length) → ((E.ch (spanV (ptsP C.toCtx t) en.term.l en.term.w) (0, y) (pivOf (vs.map half) (i + 1)) : ℤ) +
      E.ch (spanV (ptsP C.toCtx t) en.term.l en.term.w) (pivOf (vs.map half) (i + 1)) ((xP C.toCtx : ℕ), z)) = (offer (ptsP C.toCtx t) 0 (xP C.toCtx) y z (vs.map half)[i] : ℕ) := fun i hi => by
    have b := ins _ (List.getElem_mem hi)
    rw [pivOf_get hi, ch_eq, ch_eq, ch_spanV hyz.1 b.2, ch_spanV b.1 hyz.2.2.2.1]
    unfold offer; push_cast; rfl
  have a1' : PickAnswer 0 (xP C.toCtx : ℕ) (vs.map half).length (pivOf (vs.map half)) (spanV (ptsP C.toCtx t) en.term.l en.term.w) y z r.val := a1
  refine ⟨?_, ?_, a2⟩
  · intro v hv'
    rw [Option.mem_def.1 hv'] at a1'
    obtain ⟨i, hi, i1, e⟩ := a1'.1
    rw [val i hi] at e
    rw [pivOf_get hi] at i1
    exact ⟨_, List.getElem_mem hi, i1.1, i1.2, e⟩
  · intro p hp p1 p2
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    rcases hr : r.val with - | v
    · rw [hr] at a1'
      exact absurd (by rw [pivOf_get hi]; exact ⟨p1, p2⟩) (a1' i hi)
    · rw [hr] at a1'
      exact ⟨v, rfl, a1'.2 ⟨i, hi, by rw [pivOf_get hi]; exact ⟨p1, p2⟩, (val i hi).symm⟩⟩

end RangeLIS.PaperText.Below.Trade
