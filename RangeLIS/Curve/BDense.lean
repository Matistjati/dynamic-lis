import RangeLIS.Curve.BWorld
import RangeLIS.Curve.BStory
import RangeLIS.Curve.DRanks

/-!
# B4, the bridge to B3: `Dense` for a small generation

**Paper:** `lem:small`, `lem:small-lists`, `lem:dense`.

`Truth.Ok.dense` (B3: `Sample.AllDense`) speaks of finite sets, `Dense` of the lists of the program.
**`layer_same`**: the layer that `layersS` finds for the word `w` has the points of `drawn` for `χ = w` (paper 2 has this for 256 bins).  **`contact_iff`**: `Contact` is `Hits`.
**`dense_of`**: `Dense` for the story of a small generation: its high terms have `Λ ≥ M Q_s`, and it has at most `Q_s` events, so "no cell lasts longer than `δΛ` physical events on its span".
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Finset
open RangeLIS.BelowHalf (strip band IsPart layersS mem_band sorted_band)
open RangeLIS.BelowHalf.Piece (band_self)
open RangeLIS.PaperText.Below (Ev OneEach SlotInj ptsAt evsAt pl mem_pl pl_sorted pl_length pl_nodup strip_tr tr ch Hits offer span rank bits)
open Ind (Truth)

variable {W : Truth} {J : Ind.Place} {B : ℕ} {q : Site} {s₀ now : ℕ}

/-- **The same layer.** -/
theorem layer_same {P₀ : Finset PaperText.Below.Pt} {a b x₁ z₂ : ℤ} (hP : SlotInj P₀) (M ρ : ℕ) (p : PaperText.Below.Pt) :
    p ∈ BelowHalf.layer M (tr P₀ a b x₁ z₂) (pl (span P₀ a b x₁ z₂)) ρ ↔ p ∈ Sample.layerAt M P₀ a b x₁ z₂ ρ := by
  have hs : WaveLIS.Sorted (pl (span P₀ a b x₁ z₂)) := PaperText.Below.span_sorted hP
  have hm : ∀ r, r ∈ pl (span P₀ a b x₁ z₂) ∧ DynLIS.CubeBlock.rank (pl (span P₀ a b x₁ z₂)) r = ρ ↔ r ∈ (span P₀ a b x₁ z₂).filter fun r => rank P₀ a b x₁ z₂ r = ρ := fun r => by
    rw [mem_pl, mem_filter]
    exact and_congr_right fun h => by rw [PaperText.Below.rank_eq hP h]
  have hc : (BelowHalf.level (pl (span P₀ a b x₁ z₂)) ρ).length = ((span P₀ a b x₁ z₂).filter fun r => rank P₀ a b x₁ z₂ r = ρ).card := by
    unfold BelowHalf.level
    rw [← List.toFinset_card_of_nodup ((pl_nodup _).filter _)]
    congr 1
    ext r
    rw [List.mem_toFinset, ← hm]
    exact BelowHalf.mem_level
  rw [BelowHalf.mem_layer, hm, hc, pl_length]
  unfold Sample.layerAt
  simp only
  split_ifs with h
  · exact ⟨fun k => k.2, fun k => ⟨h, k⟩⟩
  · exact ⟨fun k => absurd k.1 h, fun k => absurd k (notMem_empty _)⟩

/-- The points of a span at the birth. -/
theorem band_span (hW : W.Ok B) (s : ℕ) {l w : ℤ} (h1 : J.d ≤ l) (h2 : w ≤ J.e) : band (listOf W J s) l w = pl (span (J.file W s) J.a J.b l w) := by
  refine PaperText.Below.sorted_ext (sorted_band (listOf_sorted hW J s) _ _) (PaperText.Below.span_sorted (file_each hW J s).slotInj) fun c => ?_
  rw [mem_band, mem_listOf, mem_pl]
  unfold span
  rw [PaperText.Below.mem_btw]
  constructor
  · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, ⟨b.1, d.1⟩, b.2, d.2⟩
  · rintro ⟨a, b, c⟩
    have b1 : J.a < _ := b.1
    have b2 : l < _ := b.2
    have c1 : _ ≤ J.b := c.1
    have c2 : _ ≤ w := c.2
    exact ⟨⟨a, ⟨b1, c1⟩, h1.trans_lt b2, c2.trans h2⟩, b2, c2⟩

/-- **A contact is a hit.** -/
theorem contact_iff (hW : W.Ok B) (hq : SiteOf q W J) {L : List WaveLIS.Point} {A : Finset PaperText.Below.Pt} (hA : ∀ p, p ∈ L ↔ p ∈ A) (inside : ∀ p ∈ A, (J.a ≤ p.1 ∧ p.1 ≤ J.b) ∧ J.d ≤ p.2 ∧ p.2 ≤ J.e) (s : ℕ) {x j : ℤ}
    (h1 : J.d ≤ x) (h2 : x ≤ j) (h3 : j ≤ J.e) : Contact q (listOf W J s) L x j ↔ Hits (J.file W s) J.a J.b A x j := by
  have T := story_score hW hq s h1 h2 h3
  unfold Story.T at T
  unfold Contact Hits offer
  refine exists_congr fun p => ?_
  rw [hA, T]
  refine and_congr_right fun hp => ?_
  rw [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  obtain ⟨⟨i1, i2⟩, i3, i4⟩ := inside p hp
  have inj := (pop_each hW J s).slotInj
  have e1 : WaveLIS.score (listOf W J s) (q.a, x) p = (ch (J.file W s) (J.a, x) p : ℤ) := by
    unfold listOf
    rw [← PaperText.Below.ch_eq_score inj, pop_btw, hq.slab.1, ch_box (u := (J.a, J.d)) (v := (J.b, J.e)) (u' := (J.a, x)) (v' := p) ⟨le_rfl, h1⟩ ⟨i2, i4⟩]
  have e2 : WaveLIS.score (listOf W J s) p (q.b, j) = (ch (J.file W s) p (J.b, j) : ℤ) := by
    unfold listOf
    rw [← PaperText.Below.ch_eq_score inj, pop_btw, hq.slab.2, ch_box (u := (J.a, J.d)) (v := (J.b, J.e)) (u' := p) (v' := (J.b, j)) ⟨i1, i3⟩ ⟨le_rfl, h3⟩]
  rw [e1, e2]
  unfold Ind.Place.score
  exact_mod_cast Iff.rfl

/-- The numbers of a list instead of its places. -/
theorem miss_card {n : ℕ} {Ls : List (List WaveLIS.Point)} {f : Fin n → List WaveLIS.Point} (h : Ls = List.ofFn f) (P : List WaveLIS.Point → Prop) :
    Nat.card {γ : Fin Ls.length // ¬ P (Ls.get γ)} = Nat.card {γ : Fin n // ¬ P (f γ)} := by
  subst h
  exact Nat.card_congr (Equiv.subtypeEquiv (finCongr List.length_ofFn) fun γ => by
    simp only [List.get_eq_getElem, List.getElem_ofFn, finCongr_apply]; exact Iff.rfl)

/-- **B3 for a small generation.** -/
theorem dense_of (hW : W.Ok B) (hq : SiteOf q W J) (hJ : J.Ok W) (good : q.Good) (hM : q.M = Sample.bins W.n) (hη : q.η = bits W.n ^ 3) (hws : q.ws = List.ofFn W.χ) (h : s₀ ≤ now) (hn : now ≤ W.es.length)
    (life : evs (evAll (actOn W J)) s₀ now ≤ q.quota) : Dense q (listOf W J) s₀ now := by
  intro e he hk s h1 h2 x j hx
  have S := story_of (s₀ := s₀) (now := now) hW hJ hq h
  have hh := S.holds le_rfl h
  have qp := good.quota_pos
  have part : IsPart (listOf W J s₀) q.a q.b q.M q.quota q.S q.many q.d q.e (partOf q (listOf W J s₀)) := by
    have := BelowHalf.partS_spec (P := q.S) (N := q.n) good.bins.1 (show 0 < q.quota by omega) hh.sorted good.slab.1 (fun z hz => (hh.inside z hz).1) hh.size ((q.e - q.d).toNat + 1) q.d q.e 0
      good.labels.2.1 (Nat.lt_succ_self _)
    rwa [show band (listOf W J s₀) q.d q.e = listOf W J s₀ from band_self hh] at this
  have en := part.entry e he
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := en.bounds
  obtain ⟨g1, g2⟩ := en.high hk
  have cr := en.cross (by rw [hk]; decide)
  rw [hq.labels.1] at b1
  rw [hq.labels.2] at b4
  obtain ⟨⟨x1, x2⟩, x3, x4⟩ : (e.term.l ≤ x ∧ x ≤ e.term.h) ∧ e.term.v ≤ j ∧ j ≤ e.term.w := ⟨⟨hx.1, hx.2.1⟩, hx.2.2.1, hx.2.2.2.1⟩
  have inj := (file_each hW J s₀).slotInj
  have S1 : ∀ x' j', J.d ≤ x' → j' ≤ J.e → strip (listOf W J s₀) q.a q.b x' j' = (tr (J.file W s₀) J.a J.b x' j' : ℤ) := fun x' j' a b => by rw [hq.slab.1, hq.slab.2]; exact strip_list hW s₀ a b
  rw [S1 _ _ b1 b4] at g1 g2
  rw [S1 _ _ (b1.trans (x1.trans x2)) ((x3.trans x4).trans b4)] at g2
  have hl := hJ.labels
  -- the cell in use
  have ok : Sample.Use.Ok (Sample.bins W.n) W.X W.n W.P W.es ⟨J.g, s₀, s, J.a, J.b, e.term.l, e.term.w⟩ := by
    have pos : q.M * q.quota ≤ tr (J.file W s₀) J.a J.b e.term.l e.term.w := by exact_mod_cast g1
    refine ⟨⟨h1, h2.trans hn⟩, hJ.slab, ⟨hl.1.trans b1, b4.trans hl.2.2⟩, ?_, ?_⟩
    · have : 0 < q.M * q.quota := Nat.mul_pos (by have := good.bins.1; omega) (by omega)
      exact this.trans_le pos
    · rw [← hM]
      refine le_trans (Nat.mul_le_mul_left _ ?_) pos
      refine le_trans ?_ life
      refine le_trans ?_ (evs_mono _ h1 h2)
      rw [evs_own hW h1]
      unfold Ind.Place.own
      refine List.Sublist.length_le (List.monotone_filter_right _ fun v hv => ?_)
      rw [decide_eq_true_eq] at hv ⊢
      have hv' : J.a < v.c.1 ∧ v.c.1 ≤ J.b ∧ e.term.l < v.c.2 ∧ v.c.2 ≤ e.term.w := hv
      exact ⟨hv'.1, hv'.2.1, b1.trans_lt hv'.2.2.1, hv'.2.2.2.trans b4⟩
  have key := hW.dense _ ok x j x1 (by omega) x4 (by
    change Sample.bins W.n * tr (J.file W s₀) J.a J.b e.term.l e.term.w ≤ Sample.bins W.n * tr (J.file W s₀) J.a J.b x j + 2 * tr (J.file W s₀) J.a J.b e.term.l e.term.w
    rw [← hM]
    have m1 := PaperText.Below.tr_mono_start (P := J.file W s₀) (a := J.a) (b := J.b) (z := e.term.v) x2
    have m2 := PaperText.Below.tr_mono_end (P := J.file W s₀) (a := J.a) (b := J.b) (x := x) x3
    have m3 := Nat.mul_le_mul_left q.M (m1.trans m2)
    have g2' : (q.M * tr (J.file W s₀) J.a J.b e.term.l e.term.w : ℤ) ≤ q.M * tr (J.file W s₀) J.a J.b e.term.h e.term.v + 2 * tr (J.file W s₀) J.a J.b e.term.l e.term.w := by
      have := g2; rw [mul_sub] at this; linarith
    have g3 : q.M * tr (J.file W s₀) J.a J.b e.term.l e.term.w ≤ q.M * tr (J.file W s₀) J.a J.b e.term.h e.term.v + 2 * tr (J.file W s₀) J.a J.b e.term.l e.term.w := by exact_mod_cast g2'
    exact g3.trans (Nat.add_le_add_right m3 _))
  change bits W.n ^ 3 * Sample.missing (Sample.bins W.n) W.χ (J.file W s₀) (J.file W s) J.a J.b e.term.l e.term.w x j < W.Q at key
  -- the layers of the program
  have pts : e.pts = pl (span (J.file W s₀) J.a J.b e.term.l e.term.w) := en.pts.trans (band_span hW s₀ b1 b4)
  have Lam := PaperText.Below.lis_span (a := J.a) (b := J.b) (x₁ := e.term.l) (z₂ := e.term.w) inj
  have ls : (layersS q.M q.ws e.pts).val.2 = List.ofFn fun i => BelowHalf.layer (Sample.bins W.n) (tr (J.file W s₀) J.a J.b e.term.l e.term.w) (pl (span (J.file W s₀) J.a J.b e.term.l e.term.w)) (1 + W.χ i % tr (J.file W s₀) J.a J.b e.term.l e.term.w) := by
    rw [pts, (BelowHalf.layersS_spec (PaperText.Below.span_sorted inj) q.ws).2, Lam, hws, hM, List.map_ofFn]
    rfl
  intro Ls
  have len : Ls.length = W.Q := by change (layersS q.M q.ws e.pts).val.2.length = _; rw [ls, List.length_ofFn]
  have card : Nat.card {γ : Fin Ls.length // ¬ Contact q (listOf W J s) (Ls.get γ) x j} = Sample.missing (Sample.bins W.n) W.χ (J.file W s₀) (J.file W s) J.a J.b e.term.l e.term.w x j := by
    refine (miss_card ls fun L => Contact q (listOf W J s) L x j).trans (Nat.subtype_card _ fun i => ?_)
    rw [mem_filter, and_iff_right (mem_univ _)]
    refine not_congr (contact_iff hW hq (layer_same inj _ _) (fun p hp => ?_) s (b1.trans x1) (by omega) (x4.trans b4)).symm
    obtain ⟨-, u1, u2⟩ := PaperText.Below.mem_btw.1 (Sample.mem_layer hp).1
    have u1' : J.a < p.1 := u1.1
    have u1'' : e.term.l < p.2 := u1.2
    have u2' : p.1 ≤ J.b := u2.1
    have u2'' : p.2 ≤ e.term.w := u2.2
    exact ⟨⟨u1'.le, u2'⟩, b1.trans u1''.le, u2''.trans b4⟩
  rw [card, hη, len]
  exact key.le

end RangeLIS.Curve.Little
