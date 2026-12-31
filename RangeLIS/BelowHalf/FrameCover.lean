module

public import RangeLIS.BelowHalf.FrameSpec
public import RangeLIS.BelowHalf.PartBuild
public import RangeLIS.BelowHalf.PieceSpec

/-!
# Range LIS with both operations below `√n`: the certificates of small pieces, from the good event of the run

**`Ctx.covered`**: the hypothesis `Piece.Covered` of all answers of a small piece holds for every strip of the grid, as it is (`o = false`) or after half a turn (`o = true`), whenever the
piece was installed at the date `s`, the present date is `t`, and at most `T` phases since had their point in the piece. The words of the piece are those of the run and it has 256 bins.
`Ctx.calm_self`, `Ctx.calm_succ` count these phases, one by one.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open Steps WaveLIS
open Piece (Spot Covered)
open Odds (gridAt gridN between)

variable {a c : ℕ}

theorem Ctx.wide_lt (C : Ctx a c) : wide C.f < gridN C.n := by have := C.width; unfold wide gridN; push_cast; omega

/-- **Small pieces are covered.** -/
theorem Ctx.covered (C : Ctx a c) (o : Bool) {s t : ℕ} (hs : s ≤ t) (ht : t ≤ C.zs.length) {q : Spot} (hB : q.B = 256) (hT : 0 < q.T) (hw : q.ws = C.ws)
    (hx : 0 ≤ q.x₀ ∧ q.x₀ ≤ q.x₁ ∧ q.x₁ ≤ wide C.f) (hy : 0 ≤ q.a ∧ q.a ≤ q.b ∧ q.b ≤ 2 * C.n)
    (calm : (between C.n C.f C.zs o s t (q.x₀, q.a) (q.x₁, q.b)).length ≤ q.T) :
    Covered q (Odds.span (gridAt C.n C.f C.zs o s) q.x₀ q.x₁ q.a q.b) (Odds.span (gridAt C.n C.f C.zs o t) q.x₀ q.x₁ q.a q.b) := by
  set Z₀ := Odds.span (gridAt C.n C.f C.zs o s) q.x₀ q.x₁ q.a q.b with hZ
  have sZ : Sorted Z₀ := sorted_box _ _ (Odds.sorted_gridAt ..)
  have ins : ∀ z ∈ Z₀, (q.x₀ < z.1 ∧ z.1 ≤ q.x₁) ∧ q.a < z.2 ∧ z.2 ≤ q.b := fun z hz => by
    have := of_decide_eq_true (List.mem_filter.1 hz).2
    exact ⟨⟨this.1, this.2.2.1⟩, this.2.1, this.2.2.2⟩
  have len : Z₀.length ≤ C.n := (List.length_filter_le _ _).trans (Odds.length_gridAt C.proper C.legal o s)
  have full : band Z₀ q.a q.b = Z₀ := List.filter_eq_self.2 fun z hz => decide_eq_true (ins z hz).2
  have sp := partS_spec (B := 256) (S := q.T) (P := q.T) (by norm_num) hT sZ hx.2.1 (fun z hz => (ins z hz).1) len ((q.b - q.a).toNat + 1) q.a q.b 0 hy.2.1 (by omega)
  rw [full] at sp
  intro e he hk
  unfold Spot.part at he
  rw [hB] at he ⊢
  rw [hw]
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := (sp.entry e he).bounds
  have cert := C.good.cert (o := o) C.legal C.wide_lt (Nat.mul_pos (by norm_num) hT) hs ht hx ⟨hy.1, hy.2.2⟩ hZ sp he hk ?_
  · refine (Odds.cert_span (fun M hM p hp => ?_) (by omega) (by omega)).2 cert
    have sP : Sorted e.pts := (sp.entry e he).pts ▸ sorted_band sZ _ _
    rw [(layersS_spec sP _).2] at hM
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hM
    have h1 : p ∈ e.pts := (mem_layer.1 hp).2.1
    rw [(sp.entry e he).pts] at h1
    have := (ins p (List.mem_of_mem_filter h1)).1
    omega
  · refine (List.Sublist.length_le ?_).trans calm
    refine List.monotone_filter_right _ fun z hz => ?_
    unfold WaveLIS.interior at hz ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz ⊢
    omega

/-! ### Counting the own phases of a piece -/

/-- Nothing has happened yet. -/
theorem Ctx.calm_self (C : Ctx a c) (o : Bool) (s : ℕ) (u v : Point) : (between C.n C.f C.zs o s s u v).length = 0 := by
  unfold between
  rw [List.drop_eq_nil_of_le (List.length_take_le _ _)]
  rfl

/-- **One more phase**: the age of a piece grows exactly when the point is in its box. -/
theorem Ctx.calm_succ (C : Ctx a c) (o : Bool) {s t : ℕ} (hs : s ≤ t) (ht : t < C.zs.length) (u v : Point) :
    (between C.n C.f C.zs o s (t + 1) u v).length =
      (between C.n C.f C.zs o s t u v).length + if WaveLIS.interior u v (Odds.headAt C.n C.f o C.zs[t]) then 1 else 0 := by
  unfold between
  rw [List.take_succ_eq_append_getElem ht, List.drop_append_of_le_length (by rw [List.length_take]; omega), List.filter_append, List.length_append]
  congr 1
  split_ifs with h <;> simp [h]

end RangeLIS.BelowHalf.Frame
