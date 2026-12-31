import RangeLIS.Curve.BLogSpec
import RangeLIS.BelowHalf.PieceAMask
import RangeLIS.BelowHalf.PieceCEdit

/-!
# B4: the geometry of a triangle through its life

**Paper:** `lem:small`, `lem:small-lists`.

* `Site.Good.spot`, `Story.holds`: the numbers and the points as the library of paper 2 wants them.
* **`Story.quiet`**: without an event on the span of a term its points stay, and so do its scores (`trans_quiet`).
* `Story.at_`: an event of the triangle in the words of the library.
* `partOf_spec`: the terms are a partition (`IsPart`), with the number of terms of a crossing.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open WaveLIS
open RangeLIS.BelowHalf (Term Part band IsPart perNode partS sorted_band mem_band strip)
open RangeLIS.BelowHalf.Piece (Spot Turns band_same_off score_band band_self)
open RangeLIS.BelowHalf.Meet (Mat)

variable {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now : ℕ} {t : Term}

theorem Site.Good.quota_pos (h : q.Good) : 2 ≤ q.quota := (Nat.le_div_iff_mul_le (by have := h.bins.1; omega)).2 h.bins.2.1

/-- The life is at most half of the scale. -/
theorem Site.Good.quota_le (h : q.Good) : 2 * q.quota ≤ q.S ∧ q.M * q.quota ≤ q.S := by
  have h1 : q.M * q.quota ≤ q.S := Nat.mul_div_le _ _
  exact ⟨(Nat.mul_le_mul_right _ h.bins.1).trans h1, h1⟩

/-- `S ≤ 2 M ⌊S/M⌋`: the threshold is at least half of `S`. -/
theorem Site.Good.scale_le (h : q.Good) : q.S ≤ 2 * (q.M * q.quota) := by
  have h1 := Nat.div_add_mod q.S q.M
  have h2 := Nat.mod_lt q.S (show 0 < q.M by have := h.bins.1; omega)
  have h3 : q.M * 2 ≤ q.M * q.quota := Nat.mul_le_mul_left _ h.quota_pos
  unfold Site.quota at *
  omega

theorem Site.Good.spot (h : q.Good) : q.spot.Good where
  scale := ⟨by have := h.bins; change 1 ≤ q.S; omega, h.bins.2.2⟩
  bins := by change 2 ≤ 2 ∧ 2 ≤ 400; decide
  cols := h.slab
  heights := h.labels
  names := by change (0 : ℤ) - 0 ≤ (q.n : ℤ); omega

namespace Story

theorem holds (h : Story q Z act s₀ now) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ now) : q.spot.Holds (Z s) :=
  let ⟨a, b⟩ := h.pts s h1 h2
  ⟨a.sorted, a.keys, a.inside, b⟩

theorem mono (h : Story q Z act s₀ now) {now' : ℕ} (h1 : s₀ ≤ now') (h2 : now' ≤ now) : Story q Z act s₀ now' :=
  ⟨h1, fun s a b => h.pts s a (b.trans h2), fun s a b => h.turn s a (b.trans_le h2)⟩

theorem at_ (h : Story q Z act s₀ now) {s : ℕ} {a : Bool × Point} (h1 : s₀ ≤ s) (h2 : s < now) (ha : act s = some a) : Turns a.1 a.2 (Z s) (Z (s + 1)) := by
  have := h.turn s h1 h2; rw [ha] at this; exact this

/-- **Without an event on the span its points stay.** -/
theorem quiet (h : Story q Z act s₀ now) {u : ℕ} (hu : s₀ ≤ u) : ∀ {v : ℕ}, u ≤ v → v ≤ now → evs (evT t act) u v = 0 → band (Z v) t.l t.w = band (Z u) t.l t.w := by
  intro v huv
  induction v, huv using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ v huv ih =>
    intro hv h0
    rw [evs_succ _ huv] at h0
    rw [← ih (by omega) (by omega)]
    have tr := h.turn v (hu.trans huv) hv
    have e : evT t act v = 0 := by omega
    unfold evT at e
    cases ha : act v with
    | none => rw [ha] at tr; exact congrArg (fun Y => band Y t.l t.w) tr
    | some a =>
      rw [ha] at tr e
      by_cases hs : t.Sees a.2.2
      · simp [hs] at e
      · exact band_same_off tr (h.holds (hu.trans huv) (by omega)).sorted (h.holds (by omega) hv).sorted hs

end Story

/-- The scores of a term depend on the points of its span only. -/
theorem trans_band {Y Y' : List Point} (h : band Y t.l t.w = band Y' t.l t.w) {x j : ℤ} (h1 : t.l ≤ x) (h2 : j ≤ t.w) : trans Y q.a q.b x j = trans Y' q.a q.b x j := by
  unfold trans
  rw [← score_band (l := t.l) (w := t.w) (Z := Y) (p := (q.a, x)) (r := (q.b, j)) h1 h2, h, score_band (p := (q.a, x)) (r := (q.b, j)) h1 h2]

theorem Story.trans_quiet (h : Story q Z act s₀ now) {u v : ℕ} (hu : s₀ ≤ u) (huv : u ≤ v) (hv : v ≤ now) (h0 : evs (evT t act) u v = 0) {x j : ℤ} (h1 : t.l ≤ x) (h2 : j ≤ t.w) :
    Story.T q Z v x j = Story.T q Z u x j := trans_band (h.quiet hu huv hv h0) h1 h2

/-! ### Events on the span -/

theorem evT_eq_one {s : ℕ} : evT t act s = 1 ↔ ∃ a, act s = some a ∧ t.Sees a.2.2 := by
  unfold evT
  cases act s with
  | none => simp
  | some a => simp only [Option.some.injEq, exists_eq_left']; split_ifs with h <;> simp [h]

theorem evT_eq_zero {s : ℕ} : evT t act s = 0 ↔ ∀ a, act s = some a → ¬ t.Sees a.2.2 := by
  unfold evT
  cases act s with
  | none => simp
  | some a => simp only [Option.some.injEq, forall_eq']; split_ifs with h <;> simp [h]

/-- The events of a life are at most the quota. -/
theorem Given.life (h : Given q Z act s₀ now) (t : Term) {u v : ℕ} (hu : s₀ ≤ u) (huv : u ≤ v) (hv : v ≤ now) : evs (evT t act) u v ≤ q.quota := by
  have a := evs_le (evT_le t act) u v
  have b := evs_mono (evAll act) (hu.trans huv) hv
  have c := evs_add (evAll act) hu huv
  have d := h.lasts.few
  omega

/-! ### The terms -/

/-- The most terms of one crossing. -/
def Site.many (q : Site) : ℕ := perNode q.M q.n

theorem partOf_spec (h : Given q Z act s₀ now) : IsPart (Z s₀) q.a q.b q.M q.quota q.S q.many q.d q.e (partOf q (Z s₀)) := by
  have hh := h.story.holds le_rfl h.story.span
  have hq := h.site.quota_pos
  have := BelowHalf.partS_spec (P := q.S) (N := q.n) h.site.bins.1 (show 0 < q.quota by omega) hh.sorted h.site.slab.1 (fun z hz => (hh.inside z hz).1) hh.size ((q.e - q.d).toNat + 1) q.d q.e 0
    h.site.labels.2.1 (Nat.lt_succ_self _)
  rwa [show band (Z s₀) q.d q.e = Z s₀ from band_self hh] at this

/-- What is known of a term. -/
structure TermIn (q : Site) (Z₀ : List Point) (e : Item) : Prop where
  site : e.term.l ≤ e.term.h ∧ e.term.v ≤ e.term.w ∧ e.term.l ≤ e.term.v ∧ e.term.h ≤ e.term.w
  labels : q.d ≤ e.term.l ∧ e.term.w ≤ q.e
  pts : e.pts = band Z₀ e.term.l e.term.w
  leaf : e.term.kind = .leaf → e.pts.length ≤ q.S ∧ e.term.v = e.term.l ∧ e.term.h = e.term.w
  cross : e.term.kind ≠ .leaf → e.term.h < e.term.v
  low : e.term.kind = .low → strip Z₀ q.a q.b e.term.l e.term.w < 2 * (q.M * q.quota : ℕ)
  high : e.term.kind = .high → (q.M * q.quota : ℕ) ≤ strip Z₀ q.a q.b e.term.l e.term.w ∧ q.M * (strip Z₀ q.a q.b e.term.l e.term.w - strip Z₀ q.a q.b e.term.h e.term.v) ≤ 2 * strip Z₀ q.a q.b e.term.l e.term.w

theorem term_in (h : Given q Z act s₀ now) {e : Item} (he : e ∈ (partOf q (Z s₀)).entries) : TermIn q (Z s₀) e := by
  have := (partOf_spec h).entry e he
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := this.bounds
  exact ⟨⟨b2, b3, b5, b6⟩, ⟨b1, b4⟩, this.pts, this.leaf, this.cross, fun k => by push_cast; exact this.low k, fun k => ⟨by push_cast; exact (this.high k).1, (this.high k).2⟩⟩

theorem TermIn.takes {Z₀ : List Point} {e : Item} (h : TermIn q Z₀ e) (hq : q.Good) : q.spot.Takes e.term :=
  ⟨hq.labels.1.trans h.labels.1, h.site.1, h.site.2.2.1, h.site.2.1, h.site.2.2.2, h.labels.2.trans hq.labels.2.2⟩

end RangeLIS.Curve.Little
