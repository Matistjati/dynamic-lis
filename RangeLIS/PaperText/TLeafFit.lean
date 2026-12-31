import RangeLIS.PaperText.TLeafRow
import RangeLIS.BelowHalf.PieceAHigh

/-!
# The sampled layers of a high rectangle in a leaf satisfy the hypotheses of `lem:pick`

* `span_pts`, `span_box`: the points of a span at any date, for the selector: in the rectangle, one for each slot and height, length at most `h`.
* `span_len_le`: the length of a span is the number `Λ` that `layersS` returns.  `len_turn`: an event changes it by at most one ("its length stays at most `Λ+E`", here with `S` events since the build in place of `E`).
* **`rows_fit`**: a layer that is not empty is an antichain in the slab, by increasing heights ("The list is an antichain because ranks increase strictly along any birth chain."; `lem:pick`: "listed in increasing height"), it has `r` pivots with `r Λ ≤ 256 m`, and the scale of the legs fits.
* `period_spec`: `D = ⌈Λ/S⌉`; `reach_small`: `min (D, r)² S ≤ 800 m` ("since `Dk≤512m/S`"; the constant is 800 here, for every number of bins up to 400).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf
open WaveLIS (Point Sorted score)
open RangeLIS.BelowHalf.Piece (Spot Setup Seat Turns band_out mem_layers leg_fits rim_of strip_span)
open RangeLIS.PaperText.E (OnePer Anti ch len len_mono len_insert)

variable {q : Spot} {Z Z' Z₀ : List Point} {t : BelowHalf.Term} {z : Point} {up : Bool} {e : Entry}

/-! ### The points of a span -/

theorem span_pts (h : q.Holds Z) (l w : ℤ) : SpanPts (band Z l w) := ⟨sorted_band h.sorted l w, h.heights.sublist (List.filter_sublist.map _)⟩

theorem span_box (h : q.Holds Z) {D H : ℕ} (hl : len (band Z t.l t.w).toFinset ≤ H) : PickPts (boxQ q t D) q.x₀ q.x₁ H (band Z t.l t.w).toFinset where
  rect c hc := by
    have m := mem_band.1 (List.mem_toFinset.1 hc)
    exact ⟨(h.inside c m.1).1, m.2⟩
  one := (span_pts h _ _).one
  len := hl

/-- The length of the span at the build is at most `Λ`. -/
theorem span_len_le (h : q.Holds Z₀) (hp : e.pts = band Z₀ e.term.l e.term.w) : len e.pts.toFinset ≤ DynLIS.lis (e.pts.map Prod.snd) := by
  have s := strip_span h hp
  have sp : SpanPts e.pts := by rw [hp]; exact span_pts h _ _
  have c : ch e.pts.toFinset (q.x₀, e.term.l) (q.x₁, e.term.w) = len e.pts.toFinset := by
    unfold ch
    rw [Finset.filter_true_of_mem fun c hc => ?_]
    rw [List.mem_toFinset, hp] at hc
    have m := mem_band.1 hc
    have i := (h.inside c m.1).1
    exact ⟨⟨i.1, m.2.1⟩, i.2, m.2.2⟩
  rw [← c]
  have b : strip Z₀ q.x₀ q.x₁ e.term.l e.term.w = (ch e.pts.toFinset (q.x₀, e.term.l) (q.x₁, e.term.w) : ℤ) := by
    rw [← sp.score, hp]; exact (Piece.score_band le_rfl le_rfl).symm
  rw [b] at s
  exact (by exact_mod_cast s : _ = _).le

/-- An event changes the length by at most one. -/
theorem len_turn (h : Turns up z Z Z') (hZ : Sorted Z) (hZ' : Sorted Z') (l w : ℤ) : len (band Z' l w).toFinset ≤ len (band Z l w).toFinset + 1 := by
  cases up with
  | true =>
    obtain ⟨-, rfl⟩ := h
    refine le_trans (len_mono fun c hc => ?_) (len_insert _ z)
    rw [band_out hZ', Finset.mem_insert, List.mem_toFinset, (E.sorted_nodup (sorted_band hZ' l w)).mem_erase_iff]
    by_cases b : c = z
    · exact Or.inl b
    · exact Or.inr ⟨b, List.mem_toFinset.1 hc⟩
  | false =>
    obtain ⟨-, rfl⟩ := h
    refine (len_mono fun c hc => ?_).trans (Nat.le_succ _)
    rw [band_out hZ, List.mem_toFinset] at hc
    exact List.mem_toFinset.2 (List.mem_of_mem_erase hc)

/-! ### The period -/

theorem period_spec {L S : ℕ} (hS : 1 ≤ S) (hL : 1 ≤ L) : 1 ≤ periodQ L S ∧ L ≤ periodQ L S * S ∧ periodQ L S * S ≤ L + S := by
  have a : periodQ L S * S ≤ L + (S - 1) := Nat.div_mul_le_self _ _
  have b := Nat.lt_div_mul_add (a := L + (S - 1)) hS
  change L + (S - 1) < periodQ L S * S + S at b
  have c : L ≤ periodQ L S * S := by omega
  refine ⟨?_, c, by omega⟩
  by_contra h
  have : periodQ L S = 0 := by omega
  rw [this] at c; omega

/-- `min(D,k)² ≤ Dk`, times `S`. -/
theorem reach_small {B D L S m r : ℕ} (hB : B ≤ 400) (h1 : D * S ≤ L + S) (h2 : S ≤ L) (h3 : r * L ≤ B * m) : min D r ^ 2 * S ≤ 800 * m := by
  calc min D r ^ 2 * S ≤ D * r * S := Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _))
    _ = r * (D * S) := by ring
    _ ≤ r * (2 * L) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (r * L) := by ring
    _ ≤ 2 * (B * m) := Nat.mul_le_mul_left _ h3
    _ ≤ 2 * (400 * m) := by gcongr
    _ = _ := by ring

/-! ### The layers -/

/-- The layers with a pivot. -/
def fullLayers (Ps : List (List Point)) : List (List Point) := Ps.filter fun M => !M.isEmpty

theorem mem_full {Ps : List (List Point)} {M : List Point} : M ∈ fullLayers Ps ↔ M ∈ Ps ∧ M ≠ [] := by
  unfold fullLayers
  rw [List.mem_filter]
  cases M <;> simp

variable {A : Setup}

/-- The length `Λ` of the span at the build. -/
def lenQ (e : Entry) : ℕ := DynLIS.lis (e.pts.map Prod.snd)

/-- **Every sampled layer with a pivot satisfies what the legs and the selector ask for.** -/
theorem rows_fit (hA : A.Good) (hs : Seat A.q A.Z₀ e) (hx : e.term.h < e.term.v) (hk : e.term.kind = .high) {k : ℕ}
    (hk' : k = 0 ∨ 800 * A.q.T * 2 ^ (k - 1) < lenQ e) : ∀ M ∈ fullLayers (A.layers e),
      RowFit A.q e.term k (periodQ (lenQ e) A.q.T) e.pts.length M ∧ M.length * lenQ e ≤ A.q.B * e.pts.length ∧ M.length ≤ e.pts.length := fun M hM => by
  obtain ⟨hM, -⟩ := mem_full.1 hM
  have hq := hA.spot
  have hT := hq.scale.1
  have ht := hs.takes
  have sp : SpanPts e.pts := by rw [hs.pts]; exact span_pts hA.holds _ _
  have big := hs.high hk
  have rim := rim_of hA.holds hs (ps := M.toArray) (by rw [List.toList_toArray]; exact hM)
  obtain ⟨r, hr⟩ := mem_layers sp.sorted hM
  change A.q.B * A.q.T ≤ lenQ e at big
  change M = layer A.q.B (lenQ e) e.pts r at hr
  set L := lenQ e with hL
  have wid : M.length * L ≤ A.q.B * e.pts.length := by rw [hr]; exact layer_size _ _ _ _
  have L2 : 2 * A.q.T ≤ L := (Nat.mul_le_mul_right _ hq.bins.1).trans big
  have Lm : L ≤ e.pts.length := (DynLIS.lis_le_length _).trans (by rw [List.length_map])
  have few : M.length ≤ e.pts.length := (Nat.le_mul_of_pos_right _ hT).trans (Piece.rim_width hq hA.holds hs hk hM)
  have ins : ∀ p ∈ M, (A.q.x₀ < p.1 ∧ p.1 ≤ A.q.x₁) ∧ e.term.l < p.2 ∧ p.2 ≤ e.term.w := fun p hp => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
    obtain ⟨p1, p2⟩ := Piece.mark_of (ps := M.toArray) (by simpa using hi)
    have := rim.inside i (Int.natCast_nonneg _) (by omega)
    rwa [p2] at this
  have rise : M.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2 := by rw [hr]; exact layer_rising sp.sorted sp.heights r
  have hh := hq.heights
  have hin := hs.inside
  refine ⟨⟨⟨hq.cols.1, ⟨ht.site, hx, ht.mark⟩, ⟨?_, ?_⟩, (period_spec hT (by omega)).1, ⟨fun i j h1 h2 h3 => ?_, fun i j h1 h2 h3 h4 h => ?_⟩, fun i h1 h2 => ?_⟩, fun p hp => (ins p hp).2,
    leg_fits hq.bins big Lm wid hk'⟩, wid, few⟩
  · change -(A.q.n : ℤ) ≤ e.term.l; omega
  · change e.term.w ≤ (A.q.n : ℤ); omega
  · have a : (i - 1).toNat < M.length := by omega
    have b : (j - 1).toNat < M.length := by omega
    have := List.pairwise_iff_getElem.1 rise _ _ a b (by omega)
    unfold ptAt
    rw [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b]
    exact this.2
  · exact rim.apart _ (by simpa using ptAt_mem h1 h2) _ (by simpa using ptAt_mem h3 h4) h.1 h.2
  · have m := ins _ (ptAt_mem (ps := M) h1 h2)
    exact ⟨⟨m.1.1.le, m.1.2⟩, m.2.1.le, m.2.2⟩

/-- The number of layers with a pivot. -/
theorem full_few (hA : A.Good) (hs : Seat A.q A.Z₀ e) : (A.layers e).length = A.q.ws.length ∧ (fullLayers (A.layers e)).length ≤ A.q.ws.length := by
  have so : Sorted e.pts := by rw [hs.pts]; exact sorted_band hA.holds.sorted _ _
  have : (A.layers e).length = A.q.ws.length := by rw [Setup.layers, (layersS_spec so _).2, List.length_map]
  exact ⟨this, (List.length_filter_le _ _).trans this.le⟩

end RangeLIS.PaperText.Below.Trade
