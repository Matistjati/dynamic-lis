import RangeLIS.Curve.KPickRow
import RangeLIS.Curve.BHighStand
import RangeLIS.Curve.DAll
import RangeLIS.PaperText.FLibGrid

/-!
# D4, one high cell: the layers of B3 at the birth (`PicksOk`)

**Paper:** `lem:high-step`, `lem:dense`.

* `layer_drawn`: the layers of the program are those of the sample (`Sample.drawn`), for any number of bins.
* `site_dense`: B3 for the cell at every date of its life: the hypothesis `Truth.Ok.dense` with (22) and the quota of the cell.
* **`picksOk : PicksOk B`**.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Tall

open Finset
open WaveLIS (Point Sorted score)
open RangeLIS.PaperText.Below
open RangeLIS.BelowHalf (layersS layersS_spec)
open RangeLIS.Curve.Sample (missing drawn bins)
open Comp

variable {B : ℕ} {W : Truth} {I : Place} {N : Num} {q : Plot} {t v : ℕ}

/-- **The layers of the program are those of the sample**, for any number `M` of bins. -/
theorem layer_drawn {P₀ : Finset PaperText.Below.Pt} {a b x₁ z₂ : ℤ} {p : PaperText.Below.Pt} (hP : SlotInj P₀) (M ρ : ℕ) :
    p ∈ BelowHalf.layer M (tr P₀ a b x₁ z₂) (pl (span P₀ a b x₁ z₂)) ρ ↔ p ∈ Sample.layerAt M P₀ a b x₁ z₂ ρ := by
  have hm : ∀ q, q ∈ pl (span P₀ a b x₁ z₂) ∧ DynLIS.CubeBlock.rank (pl (span P₀ a b x₁ z₂)) q = ρ ↔
      q ∈ (span P₀ a b x₁ z₂).filter fun q => rank P₀ a b x₁ z₂ q = ρ := fun q => by
    rw [mem_pl, mem_filter]
    exact and_congr_right fun h => by rw [rank_eq hP h]
  have hc : (BelowHalf.level (pl (span P₀ a b x₁ z₂)) ρ).length = ((span P₀ a b x₁ z₂).filter fun q => rank P₀ a b x₁ z₂ q = ρ).card := by
    unfold BelowHalf.level
    rw [← List.toFinset_card_of_nodup ((pl_nodup _).filter _)]
    congr 1
    ext q
    rw [List.mem_toFinset, ← hm]
    exact BelowHalf.mem_level
  rw [BelowHalf.mem_layer, hm, hc, pl_length]
  unfold Sample.layerAt
  simp only
  split_ifs with h
  · exact ⟨fun k => k.2, fun k => ⟨h, k⟩⟩
  · exact ⟨fun k => absurd k.1 h, fun k => absurd k (notMem_empty _)⟩

/-- The points at the birth are the span of the sample. -/
theorem pts_span (hW : W.Ok B) (hs : Site W I N q v) : q.pts = pl (span (I.file W q.D) I.a I.b q.dom.r₁ q.dom.c₂) := by
  have inj := (Logs.file_one (I := I) hW q.D).slotInj
  refine Logs.sorted_ext hs.list.2.1 (span_sorted inj) fun c => ?_
  rw [hs.list.1, mem_pl, Logs.mem_pop, span, mem_btw]
  show c ∈ I.file W q.D ∧ (I.a < c.1 ∧ c.1 ≤ I.b) ∧ q.dom.r₁ < c.2 ∧ c.2 ≤ q.dom.c₂ ↔ c ∈ I.file W q.D ∧ (I.a < c.1 ∧ q.dom.r₁ < c.2) ∧ (c.1 ≤ I.b ∧ c.2 ≤ q.dom.c₂)
  tauto

/-- `Λ`: the longest chain of the span at the birth. -/
def top (W : Truth) (I : Place) (q : Plot) : ℕ := tr (I.file W q.D) I.a I.b q.dom.r₁ q.dom.c₂

/-- The quota of D2, `⌊p / S⌋` events. -/
theorem site_quota (hs : Site W I N q v) : (home I q).loc W v * N.S ≤ q.p := by
  have M1 : 1 ≤ bins W.n := Nat.mul_pos (by norm_num) (Nat.pow_pos (by have := Logs.seven_le_bits W.n; omega))
  first
    | exact hs.quota
    | exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ M1)).trans hs.quota

/-- `Λ S ≥ V p`, and "`S y` events are at most `δ V`": `M c ≤ Λ` for the `c` events of the life, from `M ≤ V`. -/
theorem top_facts (hs : Site W I N q v) (hV : bins W.n ≤ N.V) : N.V * q.p ≤ N.S * top W I q ∧ 1 ≤ top W I q ∧ bins W.n * (home I q).loc W v ≤ top W I q := by
  have h1 : N.V * q.p ≤ N.S * top W I q := hs.tall.1
  have p0 : 1 ≤ q.p := (Nat.zero_le _).trans_lt hs.large.1
  have M1 : 1 ≤ bins W.n := Nat.mul_pos (by norm_num) (Nat.pow_pos (by have := Logs.seven_le_bits W.n; omega))
  have h2 : q.p ≤ N.S * top W I q := (Nat.le_mul_of_pos_left _ (M1.trans hV)).trans h1
  have S0 : 0 < N.S := by rcases Nat.eq_zero_or_pos N.S with h | h; · rw [h, Nat.zero_mul] at h2; omega
                          · exact h
  refine ⟨h1, ?_, Nat.le_of_mul_le_mul_left ?_ S0⟩
  · rcases Nat.eq_zero_or_pos (top W I q) with h | h
    · rw [h, Nat.mul_zero] at h2; omega
    · exact h
  · calc N.S * (bins W.n * (home I q).loc W v) = bins W.n * ((home I q).loc W v * N.S) := by ring
      _ ≤ bins W.n * q.p := Nat.mul_le_mul_left _ (site_quota hs)
      _ ≤ N.V * q.p := Nat.mul_le_mul_right _ hV
      _ ≤ _ := h1

/-- **B3 for the cell**: at every date of its life each pair has a contact in all but the part `L⁻³` of the draws. -/
theorem site_dense (hW : W.Ok B) (hs : Site W I N q v) (hV : bins W.n ≤ N.V) (h1 : q.D ≤ t) (h2 : t ≤ v) {x j : ℤ} (hx : q.dom.Has x j) :
    bits W.n ^ 3 * missing (bins W.n) W.χ (I.file W q.D) (I.file W t) I.a I.b q.dom.r₁ q.dom.c₂ x j < W.Q := by
  obtain ⟨-, t1, t2⟩ := top_facts hs hV
  obtain ⟨⟨b1, b2, b3⟩, b4, b5⟩ := hs.box
  obtain ⟨⟨x1, x2⟩, j1, j2⟩ := hx
  have lab := hs.place.labels
  refine hW.dense ⟨I.g, q.D, t, I.a, I.b, q.dom.r₁, q.dom.c₂⟩ ⟨⟨h1, h2.trans hs.dates.2.2⟩, hs.place.slab, ⟨lab.1.trans b4, b5.trans lab.2.2⟩, t1, ?_⟩ x j x1 (by omega) j2 ?_
  · refine (Nat.mul_le_mul_left _ ?_).trans t2
    exact Place.loc_mono (I := home I q) h1 h2
  · have e : (I.score W q.D q.dom.r₂ q.dom.c₁).toNat ≤ tr (I.file W q.D) I.a I.b x j := by
      change ((tr (I.file W q.D) I.a I.b q.dom.r₂ q.dom.c₁ : ℕ) : ℤ).toNat ≤ _
      rw [Int.toNat_natCast]
      exact ch_mono_box ⟨le_rfl, x2⟩ ⟨le_rfl, j1⟩
    exact hs.tall.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ e) _)

/-- The layers before the empty ones are replaced: one for each draw. -/
theorem draws_spec (hW : W.Ok B) (hs : Site W I N q v) : (layersS (256 * q.fx.b ^ 6) q.fx.sd.χ.toList q.pts).val.2 = (List.ofFn W.χ).map fun w => BelowHalf.layer (bins W.n) (top W I q) q.pts (1 + w % top W I q) := by
  have hZ : Sorted q.pts := hs.list.2.1
  have hl : DynLIS.lis (q.pts.map Prod.snd) = top W I q := by rw [pts_span hW hs]; exact lis_span (Logs.file_one (I := I) hW q.D).slotInj
  rw [(layersS_spec hZ _).2, hl, hs.fix]
  simp only [Truth.seed, Array.toList_ofFn]
  rfl

/-- A pivot of the draw `w` in the words of the sample. -/
theorem mem_draw (hW : W.Ok B) (hs : Site W I N q v) (w : ℕ) (p : Point) : p ∈ BelowHalf.layer (bins W.n) (top W I q) q.pts (1 + w % top W I q) ↔ p ∈ drawn (bins W.n) (I.file W q.D) I.a I.b q.dom.r₁ q.dom.c₂ w := by
  have := layer_drawn (p := p) (a := I.a) (b := I.b) (x₁ := q.dom.r₁) (z₂ := q.dom.c₂) (Logs.file_one (I := I) hW q.D).slotInj (bins W.n) (1 + w % top W I q)
  rw [← pts_span hW hs] at this
  exact this

/-- "All draws of a cell are empty" cannot happen. -/
theorem some_draw (hW : W.Ok B) (hs : Site W I N q v) (hV : bins W.n ≤ N.V) : ∃ P ∈ (layersS (256 * q.fx.b ^ 6) q.fx.sd.χ.toList q.pts).val.2, P ≠ [] := by
  classical
  obtain ⟨⟨b1, b2, b3⟩, -⟩ := hs.box
  have d := site_dense hW hs hV le_rfl hs.dates.2.1 (x := q.dom.r₁) (j := q.dom.c₂) ⟨⟨le_rfl, b1⟩, b3, le_rfl⟩
  by_contra hn
  push_neg at hn
  rw [draws_spec hW hs] at hn
  have all : missing (bins W.n) W.χ (I.file W q.D) (I.file W q.D) I.a I.b q.dom.r₁ q.dom.c₂ q.dom.r₁ q.dom.c₂ = W.Q := by
    unfold missing
    rw [filter_true_of_mem fun γ _ => ?_, card_univ, Fintype.card_fin]
    rintro ⟨p, hp, -⟩
    rw [← mem_draw hW hs, hn _ (List.mem_map_of_mem ((List.mem_ofFn' _ _).2 ⟨γ, rfl⟩))] at hp
    exact absurd hp List.not_mem_nil
  rw [all] at d
  have := Nat.le_mul_of_pos_left W.Q (Nat.pow_pos (n := 3) (show 0 < bits W.n by have := Logs.seven_le_bits W.n; omega))
  omega

/-- **The layers of a cell**: each is a drawn one that is not empty. -/
theorem picks_spec (hW : W.Ok B) (hs : Site W I N q v) (hV : bins W.n ≤ N.V) : (picks q).length = W.Q ∧ ∀ P ∈ picks q, P ≠ [] ∧ ∃ w, P = BelowHalf.layer (bins W.n) (top W I q) q.pts (1 + w % top W I q) := by
  obtain ⟨f1, f2, -⟩ := Little.full_spec (some_draw hW hs hV)
  refine ⟨by show (Little.fullT _).val.length = _; rw [f1, draws_spec hW hs, List.length_map, List.length_ofFn], fun P hP => ?_⟩
  obtain ⟨m, ne⟩ := f2 P hP
  rw [draws_spec hW hs] at m
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 m
  exact ⟨ne, w, rfl⟩

/-- `M ≤ V`. -/
theorem env_bins {A : Maker} {Z : Spec A} {b : ℕ} {p : Par} {st : Stage} {k : ℕ × ℕ} {κ₀ K K₁ K' : ℕ} (h : Env B b p st k κ₀ K K₁ K' A Z W I q v) (hb : 7 ≤ b) : bins W.n ≤ st.N.V := by
  have c : (2 * bits p.n) ^ b ≤ st.N.V := h.big.place.num.bins
  rw [← h.truth.2] at c
  exact (Logs.bins_le W.n).trans ((Nat.pow_le_pow_right (by have := Logs.seven_le_bits W.n; unfold Logs.Lg; omega) hb).trans c)

/-- **B3 at the birth, (23).** -/
theorem picksOk (B : ℕ) : PicksOk B := by
  refine ⟨0, fun e _ => ⟨7, fun p st k κ₀ K K₁ K' A Z W I q v E => ?_⟩⟩
  have hW := E.truth.1
  have hs := E.site
  have hB : bins W.n ≤ st.N.V := env_bins E le_rfl
  have hV : 1 ≤ st.N.V := E.big.place.num.one.1
  have hM : bins W.n ≤ K' := by
    have := (Logs.Big.fit E.big).1
    rw [← E.truth.2] at this
    exact (Logs.bins_le W.n).trans this
  obtain ⟨l1, l2⟩ := picks_spec hW hs hB
  obtain ⟨t1, t2, -⟩ := top_facts hs hB
  refine ⟨l1, fun P hP => ?_⟩
  obtain ⟨ne, w, rfl⟩ := l2 P hP
  have hZ : Sorted q.pts := hs.list.2.1
  have nd : (q.pts.map Prod.snd).Nodup := by rw [row_birth hW hs]; exact (row_spec hW I q q.D).2.1
  have sub : ∀ c ∈ BelowHalf.layer (bins W.n) (top W I q) q.pts (1 + w % top W I q), c ∈ q.pts := fun c hc => (BelowHalf.mem_layer.1 hc).2.1
  have rise := BelowHalf.layer_rising (B := bins W.n) (H := top W I q) hZ nd (1 + w % top W I q)
  have size := BelowHalf.layer_size (bins W.n) (top W I q) q.pts (1 + w % top W I q)
  set P := BelowHalf.layer (bins W.n) (top W I q) q.pts (1 + w % top W I q)
  have few : P.length ≤ q.pts.length := (List.Nodup.subperm (rise.imp fun h e => by rw [e] at h; exact absurd h.1 (lt_irrefl _)) sub).length_le
  have len := row_length hW hs q.D
  rw [← row_birth hW hs] at len
  have m := hs.list.2.2
  have p0 : 0 < q.p := (Nat.zero_le _).trans_lt hs.large.1
  have size' : P.length * top W I q ≤ bins W.n * q.p := size.trans (Nat.mul_le_mul_left _ m)
  -- `r V ≤ M S`
  have thin : P.length * st.N.V ≤ bins W.n * st.N.S := by
    refine Nat.le_of_mul_le_mul_right ?_ p0
    calc P.length * st.N.V * q.p = P.length * (st.N.V * q.p) := by ring
      _ ≤ P.length * (st.N.S * top W I q) := Nat.mul_le_mul_left _ t1
      _ = st.N.S * (P.length * top W I q) := by ring
      _ ≤ st.N.S * (bins W.n * q.p) := Nat.mul_le_mul_left _ size'
      _ = _ := by ring
  refine ⟨⟨ne, by omega, rise⟩, fun c hc => (hs.list.1 c).1 (sub c hc), thin.trans (Nat.mul_le_mul_right _ hM), ?_⟩
  calc P.length * st.N.S ≤ P.length * st.N.V * st.N.S := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hV)
    _ ≤ bins W.n * st.N.S * st.N.S := Nat.mul_le_mul_right _ thin
    _ = bins W.n * st.N.S ^ 2 := by ring
    _ ≤ K' * (st.N.S + q.p) := Nat.mul_le_mul hM (hs.large.1.le.trans (Nat.le_add_left _ _))

/-- **A walk over the layers is paid by `K'`**, with one read of a stored solver. -/
theorem walk_paid (B e : ℕ) : ∃ b, ∀ (p : Par) (st : Stage) (k : ℕ × ℕ) (κ₀ K K₁ K' : ℕ) (A : Maker) (Z : Spec A) (W : Truth) (I : Place) (q : Plot) (v : ℕ), Env B b p st k κ₀ K K₁ K' A Z W I q v →
    ∀ (c : Cell A) (κ u : ℕ), c.Good Z W p k κ₀ B κ I q u → c.lays.length + 2 + small W e ≤ K' := by
  have m : Mild fun n _ => Sample.draws B n + 2 + (2 * bits n) ^ e := by
    unfold Sample.draws
    exact (((Mild.const _).mul (Mild.pow ⟨1, fun n K hK => by rw [pow_one, pow_one]; nlinarith [Nat.zero_le (bits n), Nat.mul_le_mul_left (bits n) hK]⟩ 5)).add (Mild.const 2)).add
      ⟨e, fun n K hK => Nat.le_mul_of_pos_right _ (Nat.pow_pos hK)⟩
  obtain ⟨b, m⟩ := m
  refine ⟨max b 7, fun p st k κ₀ K K₁ K' A Z W I q v E c κ u G => ?_⟩
  have len : c.lays.length = W.Q := by rw [← (picks_spec E.truth.1 E.site (env_bins E (le_max_right _ _))).1, ← G.lays, List.length_map]
  have a := m W.n 1 le_rfl
  have up := (Logs.Big.fit E.big).1
  rw [← E.truth.2] at up
  rw [one_pow, mul_one] at a
  rw [len, E.truth.1.layers]
  exact (a.trans (Nat.pow_le_pow_right (by have := Logs.seven_le_bits W.n; omega) (le_max_left _ _))).trans up

end RangeLIS.Curve.Ind.Tall
