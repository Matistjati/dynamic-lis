import RangeLIS.PaperText.FWholeOps

/-!
# A high rectangle in the whole algorithm

`highW_good`: the program `highW` keeps the contract of a term of the outer partition (`Frame.TermGood`): with `u = Õ(1)`, the start of an epoch takes `u(m_* + R·R⁶)` steps for the `m_*` points of the rectangle, an event in the span `uS` steps on
average, an event outside of it changes nothing, and a query returns `T(x,z)` in `uS` steps.  No hypothesis about routes is left: `row_high` and `since` supply all of them.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf (layersS Entry wide band mem_layer layer_rising)
open RangeLIS.BelowHalf.Piece (pieceOps innerK PieceGood)
open RangeLIS.BelowHalf.Frame (Ctx unit Born Marks layer_marks side_pos small_R scale_le TermGood)
open RangeLIS.BelowHalf.Odds (gridN)
open RangeLIS.BelowHalf.Scale (side)
open DynLIS.CubeOuter (Price)

variable {a c : ℕ} {C : Ctx a c} {s t : ℕ} {en : Entry} {V : PInv} {Pr : Price}

theorem nY_le (C : Ctx a c) : nY C ≤ gridN C.n := by unfold nY gridN; omega
theorem wX_le (C : Ctx a c) : wX C ≤ gridN C.n := by have := C.width; unfold wX gridN; omega

/-- `X ≤ 12·(2R)·S²`: the sizes of the text for `2R` instead of `R`. -/
theorem wX_scale (C : Ctx a c) : ((wX C : ℕ) : ℤ) ≤ 12 * (2 * side C.n * (side C.n ^ 4) ^ 2 : ℕ) := by
  have h1 := C.width
  have h2 : C.n ≤ side C.n ^ 9 := BelowHalf.Scale.le_pow_side C.n
  have e : 2 * side C.n * (side C.n ^ 4) ^ 2 = 2 * side C.n ^ 9 := by ring
  rw [e]; unfold wX
  exact_mod_cast (by omega : 2 * C.f.length ≤ 12 * (2 * side C.n ^ 9))

/-- **The pivots of each layer satisfy the conditions of the routes.** -/
theorem row_high (h : Born C s en) (hk : en.term.kind = .high) {vs : List Pt} (hv : vs ∈ (layersS 256 C.ws en.pts).val.2) :
    Row (2 * side C.n) (side C.n ^ 4) (gridN C.n) en.term.l en.term.w (wX C) vs := by
  have m := layer_marks h hk hv
  have sp := h.span
  have R1 := side_pos C.n
  obtain ⟨-, -, r3⟩ := small_R C.n
  have r8 : side C.n ^ 3 ≤ (2 * side C.n) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  exact {
    one := by omega
    scale := Nat.one_le_pow _ _ R1
    size := scale_le C.pos
    width := ⟨by positivity, wX_scale C, by exact_mod_cast wX_le C⟩
    range := ⟨sp.1, sp.2.1, sp.2.2.trans (by rw [← nY_eq]; exact_mod_cast nY_le C)⟩
    few := ⟨m.few.trans r8, m.few.trans r3⟩
    order := m.chain
    slot := fun p hp => by rw [wX_eq]; exact (m.inn p hp).1
    inside := fun p hp => (m.inn p hp).2 }

/-- The points that the partition hands to a term: those of its span, by slots. -/
theorem born_pts (h : Born C s en) : en.pts = pl ((ptsF C s).filter fun p => en.term.l < p.2 ∧ p.2 ≤ en.term.w) := by
  rw [h.ok.pts]
  refine sorted_ext ((C.sorted s).filter _) (pl_sorted ((ptsF_one C s).slotInj.subset (filter_subset _ _))) fun p => ?_
  rw [band, List.mem_filter, mem_pl, mem_filter, ptsF, List.mem_toFinset, decide_eq_true_eq]

/-- A layer with its two routes, for the time from `s` to `t`. -/
def RowsAt (V : PInv) (Pr : Price) (C : Ctx a c) (s t : ℕ) (l w : ℤ) (vs : List Pt) (p : TPair Twin VerT NmT) (φ : ℕ) : Prop :=
  TwoAt V Pr (chiOf C.ws) (2 * side C.n) (side C.n ^ 4) (gridN C.n) (nY C) l w (wX C) vs (ptsF C s) (evsF C s t) p φ

/-- **A high rectangle at the date `t`**, born at the date `s`. -/
structure HighW (V : PInv) (Pr : Price) (C : Ctx a c) (s t : ℕ) (en : Entry) (x : (ℤ × ℤ) × List (TPair Twin VerT NmT)) (φ : ℕ) : Prop where
  born : Born C s en ∧ en.term.kind = .high
  dates : s ≤ t ∧ t ≤ s + side C.n ^ 5 ∧ t ≤ C.zs.length
  span : x.1 = (en.term.l, en.term.w)
  rows : ∃ φ' ≤ φ, AllAt (RowsAt V Pr C s t en.term.l en.term.w) (layersS 256 C.ws en.pts).val.2 x.2 φ'

theorem born_top (h : Born C s en) : en.term.w ≤ (nY C : ℕ) := by rw [nY_eq]; exact h.span.2.2

theorem two_good {R S n : ℕ} {l w : ℤ} {vs : List Pt} (h : Row R S n l w (wX C) vs) (h1 : w ≤ (nY C : ℕ)) (h2 : nY C ≤ n) (hs : s ≤ t) (ht : t ≤ C.zs.length) :
    TwoGood (chiOf C.ws) R S (nY C) l w (wX C) vs (ptsF C s) (evsF C s t) := by
  obtain ⟨-, -, g1, g2⟩ := since C hs ht
  exact twoGood_of_hist h h1 h2 g1 g2

theorem slots_in (C : Ctx a c) (s : ℕ) : ∀ p ∈ ptsF C s, 1 ≤ p.1 ∧ p.1 ≤ (wX C : ℕ) := fun p hp => (ptsF_inside C s p hp).1

/-- One event at a layer, in the span or not. -/
theorem rows_event (hV : PieceGood (pieceOps innerK) V Pr) (h : Born C s en) (hk : en.term.kind = .high) (hs : s ≤ t) (ht : t < C.zs.length) {vs : List Pt} (hv : vs ∈ (layersS 256 C.ws en.pts).val.2)
    {p : TPair Twin VerT NmT} {φ : ℕ} (hp : RowsAt V Pr C s t en.term.l en.term.w vs p φ) :
    let q := twoEv (kitW C.env) (side C.n ^ 4) (nY C) en.term.l en.term.w (wX C) p C.zs[t].head C.zs[t].fill
    ∃ φ', RowsAt V Pr C s (t + 1) en.term.l en.term.w vs q.val φ' ∧ q.cost + φ' ≤ φ + if en.term.Sees C.zs[t].head.2 then 53880 * kitPrice Pr (gridN C.n) C.ws.length * side C.n ^ 4 else 0 := by
  have hr := row_high h hk hv
  have ok := (since C (hs.trans (Nat.le_succ t)) ht).2.1
  have g := two_good hr (born_top h) (nY_le C) (hs.trans (Nat.le_succ t)) ht
  rw [evsF_succ C hs ht] at ok g
  intro q
  have e := twoAt_event hV hr (born_top h) (by exact_mod_cast nY_le C) (ptsF_one C s) (slots_in C s) ok g (head_slot C ht) hp
  rw [← kitW_eq] at e
  obtain ⟨φ', e1, e2⟩ := e
  refine ⟨φ', by unfold RowsAt; rw [evsF_succ C hs ht]; exact e1, e2.trans (Nat.add_le_add_left (le_of_eq ?_) _)⟩
  have m : 120 * kitPrice Pr (gridN C.n) C.ws.length * (side C.n ^ 4 + 28 * (2 * side C.n) ^ 4) = 53880 * kitPrice Pr (gridN C.n) C.ws.length * side C.n ^ 4 := by ring
  rw [m]; rfl

/-! ### Queries -/

/-- **The best offer of the pivots of all layers.** -/
theorem askRows_spec (hV : PieceGood (pieceOps innerK) V Pr) (h : Born C s en) (hk : en.term.kind = .high) (hs : s ≤ t) (ht : t ≤ C.zs.length) {x z : ℤ} (hx : en.term.l ≤ x) (hz : z ≤ en.term.w) :
    ∀ {L : List (List Pt)} {rows : List (TPair Twin VerT NmT)} {φ : ℕ} (m : ℤ), (∀ vs ∈ L, vs ∈ (layersS 256 C.ws en.pts).val.2) → AllAt (RowsAt V Pr C s t en.term.l en.term.w) L rows φ → m ≤ tr (ptsF C t) 0 (wX C) x z →
    let r := askRows (kitW C.env) (nY C) x z rows m
    m ≤ r.val ∧ r.val ≤ tr (ptsF C t) 0 (wX C) x z ∧ (∀ vs ∈ L, ∀ p ∈ vs, x ≤ p.2 → p.2 ≤ z → (offer (ptsF C t) 0 (wX C) x z p : ℤ) ≤ r.val) ∧
      r.cost ≤ (side C.n ^ 3 * (2 * kitPrice Pr (gridN C.n) C.ws.length + 3) + 4) * L.length + 1
  | [], [], _, m, _, .nil, hm => ⟨le_rfl, hm, fun _ h => absurd h List.not_mem_nil, by simp [askRows]⟩
  | vs :: L, p :: rows, _, m, hL, .cons h1 h2, hm => by
    have hv := hL vs List.mem_cons_self
    have hr := row_high h hk hv
    obtain ⟨ts, t1, t2⟩ := twoAt_ask hV hr (born_top h) (by exact_mod_cast nY_le C) h1
    rw [(since C hs ht).1] at t1
    rw [← kitW_eq] at t1 t2
    obtain ⟨a1, a2⟩ := t2 x z m
    obtain ⟨o1, o2, o3, o4⟩ := offersT_spec (K := kitW C.env) (n := nY C) hx hz m t1
    rw [← a1] at o1 o2 o3
    have top : (askTwo (kitW C.env) (nY C) x z p m).val ≤ tr (ptsF C t) 0 (wX C) x z := by
      rcases o3 with o3 | ⟨q, hq, q1, q2, o3⟩
      · rw [o3]; exact hm
      · rw [o3]
        exact_mod_cast offer_le (ptsF_one C t).slotInj (hr.slot q hq).1 (hr.slot q hq).2 q1 q2
    obtain ⟨g1, g2, g3, g4⟩ := askRows_spec hV h hk hs ht hx hz (askTwo (kitW C.env) (nY C) x z p m).val (fun vs h => hL vs (List.mem_cons_of_mem _ h)) h2 top
    intro r
    have ev : r.val = (askRows (kitW C.env) (nY C) x z rows (askTwo (kitW C.env) (nY C) x z p m).val).val := by simp only [r, askRows, val_bind]
    have ec : r.cost = 1 + ((askTwo (kitW C.env) (nY C) x z p m).cost + (askRows (kitW C.env) (nY C) x z rows (askTwo (kitW C.env) (nY C) x z p m).val).cost) := by simp only [r, askRows, cost_bind, cost_tick]
    rw [ev, ec]
    refine ⟨o1.trans g1, g2, fun vs' hv' q hq q1 q2 => ?_, ?_⟩
    · rcases List.mem_cons.1 hv' with rfl | hv'
      · exact (o2 q hq q1 q2).trans g1
      · exact g3 vs' hv' q hq q1 q2
    · have f := (layer_marks h hk hv).few
      have k : vs.length * (2 * kitPrice Pr (gridN C.n) C.ws.length + 3) ≤ side C.n ^ 3 * (2 * kitPrice Pr (gridN C.n) C.ws.length + 3) := Nat.mul_le_mul_right _ f
      have k' : vs.length * (2 * kitPrice Pr (gridN C.n) C.ws.length + 3) = vs.length * (2 * kitPrice Pr (gridN C.n) C.ws.length + 1) + 2 * vs.length := by ring
      rw [List.length_cons, Nat.mul_add, Nat.mul_one, a2]
      omega

/-- The scores of the library are the transfers of the text. -/
theorem score_tr (C : Ctx a c) (t : ℕ) (x z : ℤ) : C.H t x z = tr (ptsF C t) 0 (wX C) x z := by
  unfold Ctx.H
  rw [← ptsF_pl, ← wX_eq]; exact strip_tr (ptsF_one C t).slotInj _ _ _ _

/-- **The rectangle is good, so some pivot offers `T(x,z)`** (a section of an earlier version of the text, equation (high-query)). -/
theorem best_pivot (h : Born C s en) (hk : en.term.kind = .high) (hs : s ≤ t) (hE : t ≤ s + side C.n ^ 5) (ht : t ≤ C.zs.length) {x z : ℤ} (hxz : en.term.Has x z) :
    ∃ vs ∈ (layersS 256 C.ws en.pts).val.2, ∃ p ∈ vs, x ≤ p.2 ∧ p.2 ≤ z ∧ offer (ptsF C t) 0 (wX C) x z p = tr (ptsF C t) 0 (wX C) x z := by
  have cert := h.cert hs hE ht hk x z hxz
  have pos : 0 < ((layersS 256 C.ws en.pts).val.2.filter fun M => decide (BelowHalf.Attains (C.pts t) 0 (wide C.f) M x z)).length := by omega
  obtain ⟨M, hM⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨k1, k2⟩ := List.mem_filter.1 hM
  have k3 := of_decide_eq_true k2
  rw [← ptsF_pl, ← wX_eq] at k3
  obtain ⟨p, hp, q1, q2, e⟩ := (attains_iff (L := M.toFinset) (ptsF_one C t).slotInj fun p => List.mem_toFinset.symm).1 k3
  exact ⟨M, k1, p, List.mem_toFinset.1 hp, q1, q2, e⟩

end RangeLIS.PaperText.Below
