module

public import RangeLIS.BelowHalf.HighTermUse

/-!
# Range LIS with both operations below `√n`: the contract of a high rectangle of the outer partition

**`highGood`**: the operations `highOps E` satisfy `TermGood` for the high terms, for any tools `M` (small pieces and first vectors, `RouteTools.lean`), with the constant `11000 K ^ 2` and
the power `2 e` of the logarithm: one unit for a direct operation and one for the number of layers. No other hypotheses.

* `layer_marks`: a layer of a high term has at most `R ^ 3` marks, in the order northwest. `highInv.exact`: some layer attains the score, by `Good.cert`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open Steps WaveLIS
open Route (Layer High)
open Odds (gridN between headAt)
open Scale (side)

variable {a c : ℕ} {E : Gear} {M : Tools a c E} {C : Ctx a c} {s t : ℕ} {en : Entry}

/-! ### The term at its birth -/

theorem Born.ok (h : Born C s en) : TermOk (strip (C.pts s) 0 (wide C.f)) 256 (side C.n ^ 6) ((side C.n ^ 4) ^ 2) 0 (2 * C.n) (C.pts s) en := by
  obtain ⟨p, hp, he⟩ := h
  exact hp.entry en he

theorem Born.view (h : Born C s en) : en.pts = C.view false en.term.l en.term.w s := by rw [h.ok.pts, C.view_band]

theorem Born.span (h : Born C s en) : 0 ≤ en.term.l ∧ en.term.l ≤ en.term.w ∧ en.term.w ≤ 2 * C.n := by
  have := h.ok.bounds; omega

theorem Born.size (h : Born C s en) : en.pts.length ≤ C.n := by
  rw [h.ok.pts]; exact (List.length_filter_le _ _).trans (C.size s)

theorem layer_marks (h : Born C s en) (hk : en.term.kind = .high) {ps : List Point} (hp : ps ∈ (layersS 256 C.ws en.pts).val.2) : Marks C en.term.l en.term.w s ps := by
  have sP : Sorted en.pts := h.view ▸ C.sorted_view ..
  rw [(layersS_spec sP _).2] at hp
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
  refine ⟨fun p hp => h.view ▸ (mem_layer.1 hp).2.1, layer_rising sP (h.view ▸ C.view_heights ..) _, ?_⟩
  have big := (h.ok.high hk).1
  have e : strip (C.pts s) 0 (wide C.f) en.term.l en.term.w = (DynLIS.lis (en.pts.map Prod.snd) : ℤ) := by rw [h.view]; rfl
  rw [e] at big
  exact Scale.marks (Scale.two_le_side C.n) (Scale.le_pow_side C.n) (layer_width (S := side C.n ^ 6) (by norm_num) (by exact_mod_cast big) _) h.size

/-- **Some layer attains the score**, at every date at which at most `W` phases had their point in the span. -/
theorem highInv.exact {x : (highOps E).State} {φ : ℕ} (H : highInv M C s t en x φ) (ht : t ≤ C.zs.length) {i j : ℤ} (hij : en.term.Has i j) :
    ∃ ps ∈ (layersS 256 C.ws en.pts).val.2, ∃ p ∈ ps, (i ≤ p.2 ∧ p.2 ≤ j) ∧ through (C.pts t) 0 (wide C.f) p i j = C.H t i j := by
  obtain ⟨⟨p, hp, he⟩, hk⟩ := H.born
  have R2 := Scale.two_le_side C.n
  have cert := C.good.cert (o := false) C.legal C.wide_lt (S := side C.n ^ 6) (by positivity) H.since ht ⟨le_rfl, by unfold wide; positivity, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    (Odds.span_whole C.proper C.legal false s).symm hp he hk H.calm i j hij
  have pos : 0 < ((layersS 256 C.ws en.pts).val.2.filter fun K => decide (Attains (C.pts t) 0 (wide C.f) K i j)).length := by
    change _ < 4 * (List.filter (fun K => decide (Attains (C.pts t) 0 (wide C.f) K i j)) _).length at cert
    omega
  obtain ⟨K, hK⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨k1, k2⟩ := List.mem_filter.1 hK
  obtain ⟨q, q1, q2, q3, q4⟩ := of_decide_eq_true k2
  exact ⟨K, k1, q, q1, ⟨q2, q3⟩, q4⟩

/-! ### Prices -/

theorem build_price {u m Q R7 g b k : ℕ} (hu : 3 ≤ u) (hQ : R7 ≤ Q) (h1 : 1 ≤ R7) (hg : g ≤ 45 * u * (m + 1)) (hk : k ≤ u) (hb : b ≤ (10000 * u * (m + R7) + 1) * k + 1) :
    g + b ≤ 11000 * u ^ 2 * (m + Q) := by
  have a1 : u * (m + 1) ≤ u ^ 2 * (m + Q) := Nat.mul_le_mul (Nat.le_self_pow (by norm_num) u) (by omega)
  have a2 : (10000 * u * (m + R7) + 1) * k ≤ (10000 * u * (m + Q) + 1) * u := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1) hk
  have a3 : u ≤ u * (m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  calc g + b ≤ 45 * (u * (m + 1)) + ((10000 * u * (m + Q) + 1) * u + 1) := by
        have : 45 * u * (m + 1) = 45 * (u * (m + 1)) := by ring
        omega
    _ = 45 * (u * (m + 1)) + 10000 * (u ^ 2 * (m + Q)) + u + 1 := by ring
    _ ≤ 11000 * (u ^ 2 * (m + Q)) := by omega
    _ = _ := by ring

theorem edit_price {u T k : ℕ} (hu : 3 ≤ u) (hT : 1 ≤ T) (hk : k ≤ u) : (2670 * u * T + 1) * k + 1 ≤ 11000 * u ^ 2 * T := by
  have a1 : u ≤ u ^ 2 * T := (Nat.le_self_pow (by norm_num) u).trans (Nat.le_mul_of_pos_right _ hT)
  calc _ ≤ (2670 * u * T + 1) * u + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) 1
    _ = 2670 * (u ^ 2 * T) + u + 1 := by ring
    _ ≤ 11000 * (u ^ 2 * T) := by omega
    _ = _ := by ring

theorem query_price {u R3 T k : ℕ} (hu : 3 ≤ u) (hR : R3 + 1 ≤ 2 * T) (hT : 1 ≤ T) (hk : k ≤ u) : (2 * u + 3) * (R3 + 1) * k + 1 ≤ 11000 * u ^ 2 * T := by
  have a1 : 1 ≤ u ^ 2 * T := Nat.mul_pos (by positivity) hT
  calc _ ≤ 3 * u * (2 * T) * u + 1 := Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul (by omega) hR) hk) 1
    _ = 6 * (u ^ 2 * T) + 1 := by ring
    _ ≤ 11000 * (u ^ 2 * T) := by omega
    _ = _ := by ring

theorem highInv.count {x : (highOps E).State} {φ : ℕ} (H : highInv M C s t en x φ) : (layersS 256 C.ws en.pts).val.2.length ≤ M.u C := by
  have sP : Sorted en.pts := H.born.1.view ▸ C.sorted_view ..
  rw [(layersS_spec sP _).2, List.length_map]
  have := (M.room C).2; unfold Tools.u; omega

/-! ### The contract -/

theorem high_build (h : Born C s en) (hk : en.term.kind = .high) (hs : s ≤ C.zs.length) : let r := (highOps E).build C.env en
    highInv M C s s en r.val 0 ∧ r.cost ≤ unit M.highK M.highE C.n * (en.pts.length + side C.n * side C.n ^ 6) := by
  intro r
  have hy := h.span
  have hw : ((C.env.X : ℕ) : ℤ) = wide C.f := by change ((2 * C.f.length : ℕ) : ℤ) = _; unfold wide; push_cast; rfl
  let one := fun ps => Layer.build (E.kit C.env) (E.start C.env) (side C.n) (((side C.n ^ 4) ^ 2 : ℕ) : ℤ) (wide C.f) (2 * C.n) en.term.l en.term.w en.pts ps
  have made : ∀ ps ∈ (layersS 256 C.ws en.pts).val.2, LayerAt M C en.term.l en.term.w s ps (one ps).val ∧ layerPot (M.u C) (side C.n ^ 4) (one ps).val = 0 ∧
      (one ps).cost ≤ 10000 * M.u C * (en.pts.length + side C.n ^ 7) := fun ps hp => by
    have := LayerAt.make (M := M) (layer_marks h hk hp) hy hs
    rwa [← h.view] at this
  have hv : r.val = (⟨wide C.f, 2 * C.n, (layersS 256 C.ws en.pts).val.2.map fun ps => (one ps).val⟩ : High E.ρ E.γ E.ν) := by
    rw [← val_traverseL]; simp only [one, ← hw]; rfl
  have hc : r.cost = (layersS 256 C.ws en.pts).cost + (traverseL one (layersS 256 C.ws en.pts).val.2).cost := by simp only [one, ← hw]; rfl
  have H : highInv M C s s en r.val 0 := by
    rw [hv]
    refine ⟨⟨h, hk⟩, le_rfl, by rw [C.calm_self]; exact Nat.zero_le _, ⟨rfl, rfl⟩, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun ps hp => (made ps hp).1), ?_⟩
    refine (List.sum_eq_zero fun v hv => ?_).symm
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hv
    obtain ⟨ps, hp, rfl⟩ := List.mem_map.1 hL
    exact (made ps hp).2.1
  refine ⟨H, ?_⟩
  have u3 := M.one_le C
  have g := (layersS_cost (B := 256) (N := gridN C.n) (h.size.trans (by unfold gridN; omega)) C.ws)
  have room := M.room C
  change 2 * DynLIS.CubeOuter.lg (gridN C.n) + 3 ≤ M.u C ∧ C.ws.length + 1 ≤ M.u C at room
  have g' : (layersS 256 C.ws en.pts).cost ≤ 45 * M.u C * (en.pts.length + 1) := g.trans (Nat.mul_le_mul_right _ (by
    change 40 * DynLIS.CubeOuter.lg (gridN C.n) + 5 * C.ws.length ≤ _; omega))
  rw [hc, M.high_unit]
  exact build_price u3 (by rw [← pow_succ']) (Nat.one_le_pow _ _ (side_pos _)) g' H.count
    (cost_traverseL_le _ _ _ fun ps hp => (made ps hp).2.2)

theorem between_le (C : Ctx a c) (o : Bool) (s t : ℕ) (u v : Point) : (between C.n C.f C.zs o s t u v).length ≤ t - s := by
  unfold between
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_drop, List.length_take]; omega

theorem high_keep {x : (highOps E).State} {φ : ℕ} (H : highInv M C s t en x φ) (h : t < C.zs.length) (see : ¬ en.term.Sees C.zs[t].head.2) : highInv M C s (t + 1) en x φ where
  born := H.born
  since := H.since.trans (Nat.le_succ t)
  calm := by
    have e : WaveLIS.interior (0, en.term.l) (wide C.f, en.term.w) (headAt C.n C.f false C.zs[t]) = false := by
      simp only [WaveLIS.interior, decide_eq_false_iff_not]
      exact fun q => see ⟨q.2.1, q.2.2.2⟩
    rw [C.calm_succ false H.since h, e]
    exact H.calm
  axes := H.axes
  layers := H.layers.imp fun _ _ q => q.idle h see
  pot := H.pot

theorem high_edit {x : (highOps E).State} {φ : ℕ} (H : highInv M C s t en x φ) (hE : t < s + side C.n ^ 5) (h : t < C.zs.length) (see : en.term.Sees C.zs[t].head.2) :
    let r := (highOps E).edit C.env x C.zs[t].head C.zs[t].fill
    ∃ φ', highInv M C s (t + 1) en r.val φ' ∧ r.cost + φ' ≤ φ + unit M.highK M.highE C.n * side C.n ^ 4 := by
  intro r
  obtain ⟨b1, b2⟩ := layers_push (M := M) H.born.1.span h see H.layers
  have hv : r.val = (⟨High.X x, High.Y x, (traverseL (fun L => Layer.push (E.kit C.env) (side C.n ^ 4) (High.X x) (High.Y x) C.zs[t].head C.zs[t].fill L) (High.layers x)).val⟩ : High E.ρ E.γ E.ν) := by
    rw [← Route.four_eq]; rfl
  have hc : r.cost = (traverseL (fun L => Layer.push (E.kit C.env) (side C.n ^ 4) (High.X x) (High.Y x) C.zs[t].head C.zs[t].fill L) (High.layers x)).cost := by
    rw [← Route.four_eq]; rfl
  rw [H.axes.1, H.axes.2] at hv hc
  refine ⟨_, ⟨H.born, H.since.trans (Nat.le_succ t), ?_, by rw [hv]; exact ⟨rfl, rfl⟩, by rw [hv]; exact b1, rfl⟩, ?_⟩
  · have := between_le C false s (t + 1) (0, en.term.l) (wide C.f, en.term.w)
    have R7 : side C.n ^ 5 ≤ side C.n ^ 6 := Nat.pow_le_pow_right (side_pos _) (by norm_num)
    omega
  · rw [H.pot, hv, hc, M.high_unit]
    have p := edit_price (M.one_le C) (Nat.one_le_pow 4 _ (side_pos C.n)) H.count
    unfold highPot
    exact (b2.trans (by rw [Nat.add_assoc])).trans (Nat.add_le_add_left p _)

theorem high_ask {x : (highOps E).State} {φ : ℕ} (H : highInv M C s t en x φ) (ht : t ≤ C.zs.length) {i j : ℤ} (hij : en.term.Has i j) : let r := (highOps E).ask C.env x i j
    r.val = C.H t i j ∧ r.cost ≤ unit M.highK M.highE C.n * side C.n ^ 4 := by
  intro r
  obtain ⟨R1, R2, R3⟩ := small_R C.n
  have hr : r = Route.askLayers (E.kit C.env) (2 * C.n) i j (High.layers x) 0 := by rw [← H.axes.2]; rfl
  obtain ⟨g1, g2, g3, g4⟩ := askLayers_spec (M := M) hij.1 hij.2.2.2.1 H.layers 0 (Route.strip_nonneg _ _ _ _ _)
  rw [← hr] at g1 g2 g3 g4
  obtain ⟨ps, hp, p, hp', q, e⟩ := H.exact ht hij
  refine ⟨le_antisymm g2 (e ▸ g3 ps hp p hp' q.1 q.2), ?_⟩
  rw [M.high_unit]
  exact g4.trans (query_price (M.one_le C) (by omega) (by omega) H.count)

/-- **The high terms of the outer partition satisfy their contract.** -/
theorem highGood (M : Tools a c E) : TermGood (highOps E) (highInv M) .high M.highK M.highE where
  build _ _ _ hs hb hk := high_build hb hk hs
  keep _ _ _ _ _ _ H _ _ h see := high_keep H h see
  edit _ _ _ _ _ _ H _ hE h see := high_edit H hE h see
  ask _ _ _ _ _ _ H _ ht _ _ hij := high_ask H ht hij

end RangeLIS.BelowHalf.Frame
