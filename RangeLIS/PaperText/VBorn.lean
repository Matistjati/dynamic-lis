import RangeLIS.PaperText.VLegs
import RangeLIS.PaperText.UKit

/-!
# A high rectangle of the outer partition at its birth and in its epoch, with free sizes

`Λ` (`lamV en`) is the length of the span at the birth.
* `Born.big`: `256 H ≤ Λ`.  `Born.width`: a layer has at most `256 m/Λ` pivots.  **`Born.pivots`: so it has at most `n/H = S/R`**, and `rowV_high`: the pivots satisfy the conditions of the routes (`RowV`), with `12R` main pieces.
* `Born.cert`, **`best_pivotV`**: the certificates hold during the epoch (`E ≤ H`), so some pivot offers `T(x,z)`.
* `len_span`: the length of the span stays at most `2Λ`: the length `H` of the selector.
* `min_ask`: with the period `D = ⌈Λ/S⌉`, `min(D,k) ≤ 23 (√(n/S) + 1)`: a query of the selector takes `Õ(√(n/S))` (`eq:pick-time`).
-/

namespace RangeLIS.PaperText.Below.Trade
open Finset RangeLIS.Steps RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf (layersS layersS_spec layer_size layer_rising mem_layer Entry Kind wide strip perNode Cert)
open RangeLIS.BelowHalf.Frame (Ctx)
open RangeLIS.BelowHalf.Odds (gridN)
open DynLIS.CubeOuter (lg)

variable {a c : ℕ} {C : Run a c} {s t : ℕ} {en : Entry} {vs : List Pt}

/-- `Λ`, the length of the span at the birth. -/
def lamV (en : Entry) : ℕ := DynLIS.lis (en.pts.map Prod.snd)

theorem not_leaf_high (hk : en.term.kind = .high) : en.term.kind ≠ .leaf := by rw [hk]; exact Kind.noConfusion

theorem Born.lam (h : Born C s en) : (lamV en : ℤ) = C.H s en.term.l en.term.w := by
  unfold lamV; rw [h.view]; rfl

theorem Born.big (h : Born C s en) (hk : en.term.kind = .high) : 256 * sizeH C.n C.S ≤ lamV en := by
  have := (h.ok.high hk).1
  have e : strip (C.pts s) 0 (wide C.f) en.term.l en.term.w = lamV en := h.lam.symm
  rw [e] at this
  exact_mod_cast this

theorem Born.sortedV (h : Born C s en) : WaveLIS.Sorted en.pts := h.view ▸ C.sorted_view ..

/-- The program computes `Λ` and the layers. -/
theorem Born.layers (h : Born C s en) : (layersS 256 C.ws en.pts).val.1 = lamV en ∧ (layersS 256 C.ws en.pts).val.2 = C.ws.map fun w => RangeLIS.BelowHalf.layer 256 (lamV en) en.pts (1 + w % lamV en) :=
  layersS_spec h.sortedV _

/-- "A layer has `r ≤ 256 m_*/Λ` pivots." -/
theorem Born.width (h : Born C s en) (hv : vs ∈ (layersS 256 C.ws en.pts).val.2) : vs.length * lamV en ≤ 256 * en.pts.length := by
  rw [h.layers.2] at hv
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
  exact layer_size _ _ _ _

/-- "Since `Λ ≥ 256H`, this is at most `n/H`, so `rR ≤ S`" (a section of an earlier version of the text). -/
theorem Born.pivots (h : Born C s en) (hk : en.term.kind = .high) (hv : vs ∈ (layersS 256 C.ws en.pts).val.2) : vs.length * sizeR C.n C.S ≤ C.S := by
  refine C.sized.pivots vs.length en.pts.length ?_ h.size
  have h1 := h.width hv
  have h2 : vs.length * (256 * sizeH C.n C.S) ≤ vs.length * lamV en := Nat.mul_le_mul_left _ (h.big hk)
  have e : vs.length * (256 * sizeH C.n C.S) = 256 * (vs.length * sizeH C.n C.S) := by ring
  omega

theorem Born.pivots' (h : Born C s en) (hk : en.term.kind = .high) (hv : vs ∈ (layersS 256 C.ws en.pts).val.2) : vs.length ≤ C.S :=
  (Nat.le_mul_of_pos_right _ C.sized.R_one).trans (h.pivots hk hv)

theorem levels_grid (n : ℕ) : Nat.size (gridN n + 2) = lg (gridN n) := by
  unfold DynLIS.CubeOuter.lg
  refine le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) _)) (Nat.lt_size.2 (Nat.pow_log_le_self 2 (by omega)))

theorem grid_pow (n : ℕ) : gridN n ≤ 2 ^ lg (gridN n) := by
  have := Nat.lt_size_self (gridN n + 2)
  rw [levels_grid] at this
  omega

/-- The members of a layer: points of the span, with even slots in the grid of the library. -/
theorem Born.pivot (h : Born C s en) (hv : vs ∈ (layersS 256 C.ws en.pts).val.2) {p : Pt} (hp : p ∈ vs) : p ∈ Below.ptsF C.toCtx s ∧ (en.term.l < p.2 ∧ p.2 ≤ en.term.w) ∧ 2 ∣ p.1 := by
  rw [h.layers.2] at hv
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
  have := (mem_layer.1 hp).2.1
  rw [h.ptsF, mem_pl] at this
  obtain ⟨h1, h2⟩ := mem_filter.1 this
  exact ⟨h1, h2, even_pts C.toCtx s h1⟩

/-- **The pivots of each layer satisfy the conditions of the routes**, with `12R` main pieces of `S²` slots. -/
theorem rowV_high (h : Born C s en) (hk : en.term.kind = .high) (hv : vs ∈ (layersS 256 C.ws en.pts).val.2) :
    RowV (lg (gridN C.n)) (12 * sizeR C.n C.S) C.S (gridN C.n) en.term.l en.term.w (xP C.toCtx : ℕ) (vs.map half) := by
  have sp := h.span
  have z := C.sized
  have pv := h.pivots hk hv
  have hX := xP_le C.toCtx
  have R3 : sizeR C.n C.S ≤ sizeR C.n C.S ^ 3 := Nat.le_self_pow (by norm_num) _
  have cube := z.R_cube
  exact {
    scale := S_one C
    size := S_grid C
    width := ⟨by positivity, by have := xP_free C; rw [pow_two] at this; push_cast at this ⊢; linarith, by exact_mod_cast hX⟩
    levels := ⟨by exact_mod_cast hX.trans (grid_pow C.n), le_rfl⟩
    range := ⟨sp.1, sp.2.1, sp.2.2.trans (by unfold gridN; push_cast; omega)⟩
    few := by
      rw [List.length_map]
      exact ⟨by calc vs.length * (12 * sizeR C.n C.S) = 12 * (vs.length * sizeR C.n C.S) := by ring
                  _ ≤ _ := Nat.mul_le_mul_left _ pv, h.pivots' hk hv⟩
    main := by omega
    order := by
      have rise : vs.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2 := by
        have := hv
        rw [h.layers.2] at this
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 this
        exact layer_rising h.sortedV (h.view ▸ C.view_heights ..) _
      rw [List.pairwise_map]
      refine rise.imp_of_mem fun {p q} hp hq k => ?_
      have a1 := (h.pivot hv hp).2.2; have a2 := (h.pivot hv hq).2.2
      exact ⟨by change q.1 / 2 < p.1 / 2; have := k.1; omega, k.2⟩
    slot := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨a1, -, a2⟩ := h.pivot hv hq
      have := (ptsF_inside C.toCtx s q a1).1
      have := half_in a2 this.1 this.2
      omega
    inside := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have := (h.pivot hv hq).2.1
      change en.term.l ≤ q.2 ∧ q.2 ≤ en.term.w; omega }

/-! ### The epoch -/

/-- **The certificate of a high rectangle**, at every date of its epoch: `E ≤ H`. -/
theorem Born.cert (h : Born C s en) (hs : s ≤ t) (hE : t ≤ s + sizeE C.n C.S) (ht : t ≤ C.zs.length) (hk : en.term.kind = .high) :
    Cert (C.pts t) 0 (wide C.f) en.term (layersS 256 C.ws en.pts).val.2 := by
  obtain ⟨p, hp, he⟩ := h
  have w : wide C.f < gridN C.n := by have := C.width; unfold wide gridN; push_cast; omega
  have wh := RangeLIS.BelowHalf.Odds.span_whole C.proper C.legal false s
  have H1 := C.sized.H_pos
  refine C.good.cert (o := false) C.legal w (by positivity) hs ht ⟨le_rfl, by unfold wide; positivity, le_rfl⟩ ⟨le_rfl, le_rfl⟩ wh.symm hp he hk ?_
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_drop, List.length_take]
  have := C.sized.E_le_H
  omega

/-- **The rectangle is good, so some pivot offers `T(x,z)`** (a section of an earlier version of the text, equation (high-query)). -/
theorem best_pivotV (h : Born C s en) (hk : en.term.kind = .high) (hs : s ≤ t) (hE : t ≤ s + sizeE C.n C.S) (ht : t ≤ C.zs.length) {x z : ℤ} (hxz : en.term.Has x z) :
    ∃ vs ∈ (layersS 256 C.ws en.pts).val.2, ∃ p ∈ vs.map half, x ≤ p.2 ∧ p.2 ≤ z ∧ offer (ptsP C.toCtx t) 0 (xP C.toCtx) x z p = tr (ptsP C.toCtx t) 0 (xP C.toCtx) x z := by
  have cert := h.cert hs hE ht hk x z hxz
  have pos : 0 < ((layersS 256 C.ws en.pts).val.2.filter fun M => decide (RangeLIS.BelowHalf.Attains (C.pts t) 0 (wide C.f) M x z)).length := by omega
  obtain ⟨M, hM⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨k1, k2⟩ := List.mem_filter.1 hM
  have k3 := of_decide_eq_true k2
  rw [← ptsF_pl, ← wX_eq] at k3
  obtain ⟨p, hp, q1, q2, e⟩ := (attains_iff (L := M.toFinset) (ptsF_one C.toCtx t).slotInj fun p => List.mem_toFinset.symm).1 k3
  have hp := List.mem_toFinset.1 hp
  refine ⟨M, k1, half p, List.mem_map_of_mem hp, q1, q2, ?_⟩
  rw [trP, ptsF_slid C.toCtx t, wX_two, ← slid_half (h.pivot k1 hp).2.2] at e
  have o := offer_slid (σ := 0) (P := ptsP C.toCtx t) (a := 0) (b := xP C.toCtx) (x := x) (z := z) (.inl rfl) (half p)
  rw [mul_zero] at o
  push_cast at e
  rw [← o]
  exact e

/-- The length of the points of the span is the transfer of the span. -/
theorem len_tr {P : Finset Pt} {X lo hi : ℤ} (hs : ∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ X) : E.len (spanV P lo hi) = tr P 0 X lo hi := by
  have e : spanV P lo hi = btw P (0, lo) (X, hi) := by
    ext c
    rw [mem_btw, spanV, mem_filter]
    refine and_congr_right fun hc => ?_
    have := hs c hc
    exact ⟨fun h => ⟨⟨by change 0 < c.1; omega, h.1⟩, ⟨this.2, h.2⟩⟩, fun h => ⟨h.1.2, h.2.2⟩⟩
  rw [e]
  unfold E.len tr ch len E.IsCh IsCh
  rfl

/-- **The length of the span stays at most `2Λ`** during the epoch. -/
theorem len_span (h : Born C s en) (hk : en.term.kind = .high) (hs : s ≤ t) (hE : t ≤ s + sizeE C.n C.S) (ht : t ≤ C.zs.length) :
    E.len (spanV (ptsP C.toCtx t) en.term.l en.term.w) ≤ 2 * lamV en := by
  rw [len_tr (All.slots_in C.toCtx t)]
  have r := tr_run (evsP C.toCtx s t) (ptsP C.toCtx s) 0 (xP C.toCtx) en.term.l en.term.w
  rw [(sinceP C.toCtx hs ht).1] at r
  have l := h.lam
  rw [scoreP] at l
  have l' : lamV en = tr (ptsP C.toCtx s) 0 (xP C.toCtx) en.term.l en.term.w := by exact_mod_cast l
  have g := evsP_len C.toCtx (s := s) (t := t)
  have := C.sized.E_le_H
  have := h.big hk
  omega

/-! ### The period of the selector -/

/-- The period `d = ⌈Λ/S⌉` (`eq:period`). -/
def perV (S l : ℕ) : ℕ := (l + (S - 1)) / S

theorem perV_spec {S l : ℕ} (hS : 1 ≤ S) (hl : S ≤ l) : 1 ≤ perV S l ∧ l ≤ S * perV S l ∧ S * perV S l ≤ 2 * l := by
  unfold perV
  have a : l + (S - 1) < S * ((l + (S - 1)) / S) + S := by rw [Nat.mul_comm S]; exact Nat.lt_div_mul_add hS
  have b : S * ((l + (S - 1)) / S) ≤ l + (S - 1) := Nat.mul_div_le _ _
  refine ⟨?_, by omega, by omega⟩
  by_contra h
  have : (l + (S - 1)) / S = 0 := Nat.lt_one_iff.1 (not_le.1 h)
  rw [this] at a; omega

/-- **`min(D,k) = O(√(n/S))`**, for `k ≤ 256 m/Λ` pivots and `D ≤ 2Λ/S`. -/
theorem min_ask {S l k m n D : ℕ} (hS : 1 ≤ S) (h1 : S * D ≤ 2 * l) (h2 : k * l ≤ 256 * m) (h3 : m ≤ n) : min D k ≤ 23 * (Nat.sqrt (n / S) + 1) := by
  by_contra h
  have h := not_le.1 h
  set q := Nat.sqrt (n / S) with hq
  have a1 : n / S < (q + 1) * (q + 1) := Nat.lt_succ_sqrt (n / S)
  have a2 : n < S * ((q + 1) * (q + 1)) := by
    have := (Nat.div_lt_iff_lt_mul hS).1 a1
    rwa [Nat.mul_comm] at this
  have b1 : min D k * min D k ≤ D * k := Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
  have b2 : S * (D * k) ≤ 512 * n := by
    calc S * (D * k) = S * D * k := by ring
      _ ≤ 2 * l * k := Nat.mul_le_mul_right _ h1
      _ = 2 * (k * l) := by ring
      _ ≤ 512 * n := by omega
  have b3 : S * (23 * (q + 1) * (23 * (q + 1))) ≤ S * (min D k * min D k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h.le h.le)
  have b4 : S * (min D k * min D k) ≤ S * (D * k) := Nat.mul_le_mul_left _ b1
  have e : S * (23 * (q + 1) * (23 * (q + 1))) = 529 * (S * ((q + 1) * (q + 1))) := by ring
  omega

end RangeLIS.PaperText.Below.Trade
