import RangeLIS.PaperText.VLayer

/-!
# The contract of a high rectangle with free sizes

**`highV_good`**: for any small piece `O` (`PieceGood`) and any selector `P` (`LayerPick`): the birth takes `u (m + S²)` steps, an event in the span `u S` on average, an event outside of it changes nothing, and a query takes `u (√(n/S) + 1)` steps (`highV_ask`), with `u = 6000 v²`,
where `v` bounds the price of a profile with the levels of the trees (`κF²`), the unit price of the selector and the number of layers.
-/

namespace RangeLIS.PaperText.Below.Trade
open Finset RangeLIS.Steps RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf (layersS layersS_cost Entry Kind)
open RangeLIS.BelowHalf.Piece (PieceOps PieceInv PieceGood)
open RangeLIS.BelowHalf.Frame (Ctx TermOps unit)
open RangeLIS.BelowHalf.Odds (gridN)
open RangeLIS.SqrtIndel (digitsS digitsS_spec)
open DynLIS.CubeOuter (Price lg)

variable {a c : ℕ} {C : Run a c} {s t : ℕ} {en : Entry} {ι γ τ ν ζ : Type} {O : PieceOps ι γ τ ν} {V : PieceInv ι γ τ ν} {Pr R : Price} {P : PickOps (Array (TPivot Twin)) ζ}
  {inv : PickInv (Array (TPivot Twin)) ζ} {φ : ℕ} {x : PickBox × List (TPair Twin (VerO ι γ) (NmO ν) × ζ)}

/-- **A high rectangle at the date `t`**, born at the date `s`. -/
structure HighV (O : PieceOps ι γ τ ν) (V : PieceInv ι γ τ ν) (Pr R : Price) (inv : PickInv (Array (TPivot Twin)) ζ) (C : Run a c) (s t : ℕ) (en : Entry) (x : PickBox × List (TPair Twin (VerO ι γ) (NmO ν) × ζ)) (φ : ℕ) : Prop where
  born : Born C s en ∧ en.term.kind = .high
  dates : s ≤ t ∧ t ≤ s + sizeE C.n C.S ∧ t ≤ C.zs.length
  box : x.1 = boxV C en
  rows : ∃ φ' ≤ φ, AllAt (RowsAtV O V Pr R inv C s t en) (layersS 256 C.ws en.pts).val.2 x.2 φ'

/-- The bound `v` for the prices. -/
structure RoomV (Pr R : Price) (C : Run a c) (v : ℕ) : Prop where
  kit : kitPrice Pr (gridN C.n) C.ws.length * (lg (gridN C.n) + 2) ^ 2 ≤ v
  pick : pickV Pr R C ≤ v
  layers : C.ws.length + 1 ≤ v

/-! ### Prices: `m` points, `k` pivots, `r = R`, `l = Λ`, `Q` layers -/

section prices
variable {v κ F U m k r l S Q A g q : ℕ}

theorem build_price' (hκ : κ * F ^ 2 ≤ v) (hU : U ≤ v) (hv : 1 ≤ v) (hS : 1 ≤ S) (hr : r ≤ 8 * S) (hk : k ≤ S) (hl : l ≤ m) :
    52 * κ * F ^ 2 * (m + (12 * r + k + 1) * S) + U * (1 + k + 2 * l) + 4 * k + 4 ≤ 5200 * v * (m + S * S) := by
  have S2 : S ≤ S * S := Nat.le_mul_of_pos_left _ hS
  have a : (12 * r + k + 1) * S ≤ 98 * (S * S) := by
    calc _ ≤ (98 * S) * S := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  generalize S * S = T at *
  have b1 : 52 * κ * F ^ 2 * (m + (12 * r + k + 1) * S) ≤ 52 * v * (98 * (m + T)) := by
    refine Nat.mul_le_mul ?_ (by omega)
    calc 52 * κ * F ^ 2 = 52 * (κ * F ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hκ
  have b2 : U * (1 + k + 2 * l) ≤ v * (2 * (m + T)) := Nat.mul_le_mul hU (by omega)
  have b3 : m + T ≤ v * (m + T) := Nat.le_mul_of_pos_left _ hv
  have e1 : 52 * v * (98 * (m + T)) = 5096 * (v * (m + T)) := by ring
  have e2 : v * (2 * (m + T)) = 2 * (v * (m + T)) := by ring
  have e3 : 5200 * v * (m + T) = 5200 * (v * (m + T)) := by ring
  rw [e3]
  omega

theorem build_all (hv : 1 ≤ v) (hS : 1 ≤ S) (hQ : Q ≤ v) (hg : g ≤ 47 * v * (m + 1)) (hq : q ≤ (5200 * v * (m + S * S) + 1) * Q + 1) : g + q ≤ 6000 * v ^ 2 * (m + S * S) := by
  have T1 : 1 ≤ S * S := Nat.mul_pos hS hS
  generalize S * S = T at *
  have b0 : v ≤ v ^ 2 := Nat.le_self_pow (by norm_num) v
  have b1 : 47 * v * (m + 1) ≤ 47 * v ^ 2 * (m + T) := Nat.mul_le_mul (Nat.mul_le_mul_left _ b0) (by omega)
  have b2 : (5200 * v * (m + T) + 1) * Q ≤ (5200 * v * (m + T) + 1) * v := Nat.mul_le_mul_left _ hQ
  have b3 : v ^ 2 ≤ v ^ 2 * (m + T) := Nat.le_mul_of_pos_right _ (by omega)
  have e1 : (5200 * v * (m + T) + 1) * v = 5200 * (v ^ 2 * (m + T)) + v := by ring
  have e2 : 47 * v ^ 2 * (m + T) = 47 * (v ^ 2 * (m + T)) := by ring
  have e3 : 6000 * v ^ 2 * (m + T) = 6000 * (v ^ 2 * (m + T)) := by ring
  rw [e3]
  omega

theorem edit_price' (hκ : κ * F ^ 2 ≤ v) (hU : U ≤ v) (hv : 1 ≤ v) (hS : 1 ≤ S) (hk : k ≤ S) (hQ : Q ≤ v) :
    (2600 * κ * F ^ 2 * S + U * (1 + k + 2 * S) + 5 * k + 5 ≤ 2700 * v * S) ∧ (2700 * v * S + 1) * Q + 1 ≤ 6000 * v ^ 2 * S := by
  constructor
  · have b1 : 2600 * κ * F ^ 2 * S ≤ 2600 * v * S := by
      refine Nat.mul_le_mul_right _ ?_
      calc 2600 * κ * F ^ 2 = 2600 * (κ * F ^ 2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hκ
    have b2 : U * (1 + k + 2 * S) ≤ v * (4 * S) := Nat.mul_le_mul hU (by omega)
    have b3 : S ≤ v * S := Nat.le_mul_of_pos_left _ hv
    have e1 : 2600 * v * S = 2600 * (v * S) := by ring
    have e2 : v * (4 * S) = 4 * (v * S) := by ring
    have e3 : 2700 * v * S = 2700 * (v * S) := by ring
    rw [e3]
    omega
  · have b0 : v ≤ v ^ 2 := Nat.le_self_pow (by norm_num) v
    have b2 : (2700 * v * S + 1) * Q ≤ (2700 * v * S + 1) * v := Nat.mul_le_mul_left _ hQ
    have b3 : v ^ 2 ≤ v ^ 2 * S := Nat.le_mul_of_pos_right _ hS
    have e1 : (2700 * v * S + 1) * v = 2700 * (v ^ 2 * S) + v := by ring
    have e3 : 6000 * v ^ 2 * S = 6000 * (v ^ 2 * S) := by ring
    rw [e3]
    omega

theorem ask_price' (hU : U ≤ v) (hv : 1 ≤ v) (hQ : Q ≤ v) (hm : k ≤ 23 * (q + 1)) : (U * (1 + k) + 1) * Q + 1 ≤ 6000 * v ^ 2 * (q + 1) := by
  have b0 : v ≤ v ^ 2 := Nat.le_self_pow (by norm_num) v
  have b1 : U * (1 + k) ≤ v * (24 * (q + 1)) := Nat.mul_le_mul hU (by omega)
  have b2 : (U * (1 + k) + 1) * Q ≤ (v * (24 * (q + 1)) + 1) * v := Nat.mul_le_mul (by omega) hQ
  have b3 : v ^ 2 ≤ v ^ 2 * (q + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have e1 : (v * (24 * (q + 1)) + 1) * v = 24 * (v ^ 2 * (q + 1)) + v := by ring
  have e3 : 6000 * v ^ 2 * (q + 1) = 6000 * (v ^ 2 * (q + 1)) := by ring
  rw [e3]
  omega

end prices

/-! ### The operations -/

theorem highV_build (hV : PieceGood O V Pr) (hO : LayerPick P inv R) (h : Born C s en) (hk : en.term.kind = .high) (hs : s ≤ C.zs.length) {v : ℕ} (hv : RoomV Pr R C v) : let r := (highV O P).build C.par en
    HighV O V Pr R inv C s s en r.val 0 ∧ r.cost ≤ 6000 * v ^ 2 * (en.pts.length + C.S * C.S) := by
  intro r
  have v1 : 1 ≤ v := by have := hv.layers; omega
  let one := layerV O P C.par (lg (gridN C.n)) (boxV C en) (en.pts.map half)
  have lm : lamV en ≤ en.pts.length := by
    unfold lamV; exact (DynLIS.lis_le_length _).trans_eq (List.length_map _)
  have R8 : sizeR C.n C.S ≤ 8 * C.S := (Nat.le_self_pow (by norm_num) _).trans C.sized.R_cube
  have made : ∀ vs ∈ (layersS 256 C.ws en.pts).val.2, RowsAtV O V Pr R inv C s s en vs (one vs).val 0 ∧ (one vs).cost ≤ 5200 * v * (en.pts.length + C.S * C.S) := fun vs hv' =>
    (layerV_build hV hO h hk hv' hs).imp id (·.trans (build_price' hv.kit hv.pick v1 (S_one C) R8 (h.pivots' hk hv') lm))
  obtain ⟨d1, d2⟩ := digitsS_spec (gridN C.n + 2)
  rw [levels_grid] at d1 d2
  have er : r = (do
      let L ← layersS 256 C.ws en.pts
      let Z ← mapL half en.pts
      let f ← digitsS (gridN C.n + 2)
      let q : PickBox := ⟨en.term.l, en.term.h, en.term.v, en.term.w, perV C.S L.1, gridN C.n⟩
      let rows ← traverseL (layerV O P C.par f q Z) L.2
      return (q, rows)) := rfl
  have eb : (⟨en.term.l, en.term.h, en.term.v, en.term.w, perV C.S (layersS 256 C.ws en.pts).val.1, gridN C.n⟩ : PickBox) = boxV C en := by rw [h.layers.1]; rfl
  have ev : r.val = (boxV C en, (layersS 256 C.ws en.pts).val.2.map fun vs => (one vs).val) := by
    rw [er]; simp only [val_bind, val_pure, val_traverseL, val_mapL, d1, eb, one]; rfl
  have ec : r.cost = (layersS 256 C.ws en.pts).cost + ((en.pts.length + 1) + ((lg (gridN C.n) + 1) + (traverseL one (layersS 256 C.ws en.pts).val.2).cost)) := by
    rw [er]; simp only [cost_bind, cost_pure, Nat.add_zero, val_mapL, cost_mapL, d1, d2, eb, one]
  refine ⟨by rw [ev]; exact ⟨⟨h, hk⟩, ⟨le_rfl, Nat.le_add_right _ _, hs⟩, rfl, 0, le_rfl, .build fun vs hv => (made vs hv).1⟩, ?_⟩
  have k3 : 2 * lg (gridN C.n) + 3 ≤ v := by
    have a : 2 * lg (gridN C.n) + 3 ≤ kitPrice Pr (gridN C.n) C.ws.length := Nat.le_add_left _ _
    have b := hv.kit
    have q : 1 ≤ (lg (gridN C.n) + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    generalize kitPrice Pr (gridN C.n) C.ws.length = κ at a b
    generalize (lg (gridN C.n) + 2) ^ 2 = F at b q
    exact (a.trans (Nat.le_mul_of_pos_right κ q)).trans b
  have g := layersS_cost (B := 256) (N := gridN C.n) (h.size.trans (by unfold gridN; omega)) C.ws
  have g' : (layersS 256 C.ws en.pts).cost + (en.pts.length + 1) + (lg (gridN C.n) + 1) ≤ 47 * v * (en.pts.length + 1) := by
    have a : lg (gridN C.n) + 1 ≤ v * (en.pts.length + 1) := (show lg (gridN C.n) + 1 ≤ v by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
    have b : (40 * lg (gridN C.n) + 5 * C.ws.length) * (en.pts.length + 1) + (en.pts.length + 1) ≤ 46 * v * (en.pts.length + 1) := by
      calc _ = (40 * lg (gridN C.n) + 5 * C.ws.length + 1) * (en.pts.length + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by have := hv.layers; omega)
    have e : 47 * v * (en.pts.length + 1) = 46 * v * (en.pts.length + 1) + v * (en.pts.length + 1) := by ring
    omega
  have b := cost_traverseL_le one _ _ fun vs hv => (made vs hv).2
  rw [h.layers.2, List.length_map, ← h.layers.2] at b
  rw [ec, ← Nat.add_assoc, ← Nat.add_assoc]
  exact build_all v1 (S_one C) (by have := hv.layers; omega) g' b

theorem highV_keep (hV : PieceGood O V Pr) (H : HighV O V Pr R inv C s t en x φ) (hE : t < s + sizeE C.n C.S) (ht : t < C.zs.length) (see : ¬ en.term.Sees C.zs[t].head.2) : HighV O V Pr R inv C s (t + 1) en x φ := by
  obtain ⟨φ', f1, f2⟩ := H.rows
  obtain ⟨φ₁, g1, g2⟩ := AllAt.keep (A' := RowsAtV O V Pr R inv C s (t + 1) en) (fun vs hv p ψ hp => ⟨ψ, le_rfl, layerV_keep hV H.born.1 H.born.2 hv H.dates.1 ht see hp⟩) f2
  exact ⟨H.born, ⟨by have := H.dates; omega, by omega, ht⟩, H.box, φ₁, g1.trans f1, g2⟩

theorem highV_edit (hV : PieceGood O V Pr) (hO : LayerPick P inv R) (H : HighV O V Pr R inv C s t en x φ) (hE : t < s + sizeE C.n C.S) (ht : t < C.zs.length) (see : en.term.Sees C.zs[t].head.2) {v : ℕ} (hv : RoomV Pr R C v) :
    let r := (highV O P).edit C.par x C.zs[t].head C.zs[t].fill
    ∃ φ', HighV O V Pr R inv C s (t + 1) en r.val φ' ∧ r.cost + φ' ≤ φ + 6000 * v ^ 2 * C.S := by
  intro r
  obtain ⟨φ', f1, f2⟩ := H.rows
  have v1 : 1 ≤ v := by have := hv.layers; omega
  let one := eventV O P C.par (boxV C en) (half C.zs[t].head) C.zs[t].fill
  obtain ⟨φ₁, g1, g2⟩ := AllAt.edit (g := one) (A' := RowsAtV O V Pr R inv C s (t + 1) en) (k := 2700 * v * C.S) (fun vs hv' p ψ hp => by
    obtain ⟨ψ', a1, a2⟩ := layerV_event hV hO H.born.1 H.born.2 hv' H.dates.1 hE ht see hp
    exact ⟨ψ', a1, a2.trans (Nat.add_le_add_left (edit_price' (Q := 0) hv.kit hv.pick v1 (S_one C) (H.born.1.pivots' H.born.2 hv') (Nat.zero_le _)).1 _)⟩) f2
  have er : r = (do let rows ← traverseL one x.2; return (x.1, rows)) := by simp only [r, one, ← H.box]; rfl
  have ev : r.val = (x.1, (traverseL one x.2).val) := by rw [er]; simp only [val_bind, val_pure]; rfl
  have ec : r.cost = (traverseL one x.2).cost := by rw [er]; simp only [cost_bind, cost_pure, Nat.add_zero]
  refine ⟨φ₁, by rw [ev]; exact ⟨H.born, ⟨by have := H.dates; omega, by omega, ht⟩, H.box, φ₁, le_rfl, g1⟩, ?_⟩
  rw [H.born.1.layers.2, List.length_map] at g2
  have p := (edit_price' (κ := 0) (F := 0) (U := 0) (k := 0) (Q := C.ws.length) (v := v) (S := C.S) (by omega) (by omega) v1 (S_one C) (by omega) (by have := hv.layers; omega)).2
  rw [ec]
  omega

/-- **The best answer of the selectors of all layers.** -/
theorem bestV_spec (hO : LayerPick P inv R) (h : Born C s en) (hk : en.term.kind = .high) {v : ℕ} (hv : RoomV Pr R C v) {y z : ℤ} (hyz : en.term.Has y z) :
    ∀ {L : List (List Pt)} {rows : List (TPair Twin (VerO ι γ) (NmO ν) × ζ)} {φ : ℕ} (m : ℤ), (∀ vs ∈ L, vs ∈ (layersS 256 C.ws en.pts).val.2) → AllAt (RowsAtV O V Pr R inv C s t en) L rows φ → m ≤ tr (ptsP C.toCtx t) 0 (xP C.toCtx) y z →
    let r := bestV O P C.par (boxV C en) y z rows m
    m ≤ r.val ∧ r.val ≤ tr (ptsP C.toCtx t) 0 (xP C.toCtx) y z ∧ (∀ vs ∈ L, ∀ p ∈ vs.map half, y ≤ p.2 → p.2 ≤ z → ((offer (ptsP C.toCtx t) 0 (xP C.toCtx) y z p : ℕ) : ℤ) ≤ r.val) ∧
      r.cost ≤ (v * (1 + 23 * (Nat.sqrt (C.n / C.S) + 1)) + 1) * L.length + 1
  | [], [], _, m, _, .nil, hm => ⟨le_rfl, hm, fun _ h => absurd h List.not_mem_nil, by simp [bestV]⟩
  | vs :: L, w :: rows, _, m, hL, .cons h1 h2, hm => by
    have hv' := hL vs List.mem_cons_self
    obtain ⟨o1, o2, o3⟩ := layerV_read hO h hk hv' h1 hyz
    have rr := rowV_high h hk hv'
    set o := P.read (boxV C en) (legsQ O C.par) w.2 y z with ho
    have mx : m ≤ joinV m o.val ∧ joinV m o.val ≤ tr (ptsP C.toCtx t) 0 (xP C.toCtx) y z ∧
        ∀ v ∈ o.val, v ≤ joinV m o.val := by
      rcases ho' : o.val with - | u
      · exact ⟨le_rfl, hm, fun v h => by cases h⟩
      · refine ⟨le_max_left _ _, max_le hm ?_, fun v h => by rw [← Option.some.inj (Option.mem_def.1 h)]; exact le_max_right _ _⟩
        obtain ⟨p, hp, p1, p2, e⟩ := o1 u ho'
        rw [e]
        exact_mod_cast offer_le (ptsP_one C.toCtx t).slotInj (rr.slot p hp).1 (rr.slot p hp).2 p1 p2
    set m' := joinV m o.val with hm'
    obtain ⟨g1, g2, g3, g4⟩ := bestV_spec hO h hk hv hyz m' (fun vs h => hL vs (List.mem_cons_of_mem _ h)) h2 mx.2.1
    intro r
    have ev : r.val = (bestV O P C.par (boxV C en) y z rows m').val := by simp only [r, bestV, val_bind, ← ho]; rfl
    have ec : r.cost = 1 + (o.cost + (bestV O P C.par (boxV C en) y z rows m').cost) := by simp only [r, bestV, cost_bind, cost_tick, ← ho]; rfl
    rw [ev, ec]
    refine ⟨mx.1.trans g1, g2, fun vs' hv'' q hq q1 q2 => ?_, ?_⟩
    · rcases List.mem_cons.1 hv'' with rfl | hv''
      · obtain ⟨u, u1, u2⟩ := o2 q hq q1 q2
        exact (u2.trans (mx.2.2 u u1)).trans g1
      · exact g3 vs' hv'' q hq q1 q2
    · have big := h.big hk
      have SH : C.S ≤ sizeH C.n C.S := by rw [C.sized.H_eq]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos C.sized.R_one)
      have mn := min_ask (S_one C) (perV_spec (S_one C) (show C.S ≤ lamV en by omega)).2.2 (h.width hv') h.size
      have oc : o.cost ≤ v * (1 + 23 * (Nat.sqrt (C.n / C.S) + 1)) := o3.trans (Nat.mul_le_mul hv.pick (by omega))
      rw [List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- **A query in a high rectangle**: right, and in `Õ(√(n/S) + 1)` steps. -/
theorem highV_ask (hO : LayerPick P inv R) (H : HighV O V Pr R inv C s t en x φ) {i j : ℤ} (hij : en.term.Has i j) {v : ℕ} (hv : RoomV Pr R C v) : let r := (highV O P).ask C.par x i j
    r.val = C.H t i j ∧ r.cost ≤ 6000 * v ^ 2 * (Nat.sqrt (C.n / C.S) + 1) := by
  intro r
  obtain ⟨φ', f1, f2⟩ := H.rows
  obtain ⟨d1, d2, d3⟩ := H.dates
  have v1 : 1 ≤ v := by have := hv.layers; omega
  obtain ⟨g1, g2, g3, g4⟩ := bestV_spec hO H.born.1 H.born.2 hv hij 0 (fun _ h => h) f2 (by positivity)
  obtain ⟨vs, hv', p, hp, q1, q2, e⟩ := best_pivotV H.born.1 H.born.2 d1 d2 d3 hij
  have low := g3 vs hv' p hp q1 q2
  rw [e] at low
  have er : r = bestV O P C.par (boxV C en) i j x.2 0 := by simp only [r, ← H.box]; rfl
  rw [er]
  refine ⟨(le_antisymm g2 low).trans (scoreP C.toCtx t i j).symm, ?_⟩
  rw [H.born.1.layers.2, List.length_map] at g4
  exact g4.trans (ask_price' (k := 23 * (Nat.sqrt (C.n / C.S) + 1)) le_rfl v1 (by have := hv.layers; omega) le_rfl)

/-- **The high rectangles with free sizes keep the contract of a term**, for one constant and one power of the logarithm. -/
theorem highV_good (hV : PieceGood O V Pr) (hO : LayerPick P inv R) {K e : ℕ} (hK : ∀ C : Run a c, RoomV Pr R C (unit K e C.n)) :
    TermGood (a := a) (c := c) (highV O P) (HighV O V Pr R inv) .high (12000 * K ^ 2) (2 * e) := by
  have ex : ∀ n, unit (12000 * K ^ 2) (2 * e) n = 2 * (6000 * unit K e n ^ 2) := fun n => by unfold unit; ring
  exact {
    build := fun C s en hs hb hk => by
      rw [ex, hk]
      exact (highV_build hV hO hb hk hs (hK C)).imp id (·.trans (Nat.mul_le_mul_right _ (by omega)))
    keep := fun C s t en x φ H _ hE h see => highV_keep hV H hE h see
    edit := fun C s t en x φ H _ hE h see => by
      rw [ex]
      obtain ⟨φ', a1, a2⟩ := highV_edit hV hO H hE h see (hK C)
      exact ⟨φ', a1, a2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)⟩
    ask := fun C s t en x φ H _ _ i j hij => by
      rw [ex]
      refine (highV_ask hO H hij (hK C)).imp id (·.trans ?_)
      have r1 := C.sized.root
      have r2 := C.sized.A_two
      calc 6000 * unit K e C.n ^ 2 * (Nat.sqrt (C.n / C.S) + 1) ≤ 6000 * unit K e C.n ^ 2 * (2 * sizeA C.n C.S) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring }

end RangeLIS.PaperText.Below.Trade
