import RangeLIS.Curve.TEndPrice

/-!
# T3: the bisection of the list of pairs

**Paper:** `lem:endpoints`.

"The first maximizing pivot **of the layer** is monotone on the rest by H1, even if the layer misses the true value.  Bisect this sublist by index and constrain the eligible pivots of each midpoint between solved neighbors.  At a depth these intervals are ordered."
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (Price lg)

variable {L : Fixed} {ht : ℤ → ℤ} {x₀ x₁ z₀ z₁ : ℤ} {A C A' C' : Mat} {κ n : ℕ}

/-- The pair with all its eligible pivots, at least one. -/
structure Bid.Full (L : Fixed) (x₀ x₁ z₀ z₁ : ℤ) (q : Bid) : Prop where
  el : q.In L x₀ x₁ z₀ z₁
  l : q.l = (L.lo q.x).val
  r : q.r = (L.hi q.j).val

/-- Ordered in both coordinates. -/
def Bid.Le (a b : Bid) : Prop := a.x ≤ b.x ∧ a.j ≤ b.j

/-- The first winner of the pair, at the date `s`. -/
def Bid.Won (A' C' : Mat) (q : Bid) (a : ℤ × ℤ) : Prop := Peak (q.val A' C') q.l q.r a

theorem Fixed.Good.lo_mono (hL : L.Good ht x₀ x₁ z₀ z₁ A C κ n) {x x' : ℤ} (h0 : x₀ ≤ x) (h : x ≤ x') (h1 : x' ≤ x₁) : (L.lo x).val ≤ (L.lo x').val := by
  obtain ⟨a1, a2, _⟩ := hL.lo x h0 (h.trans h1)
  obtain ⟨b1, b2, _⟩ := hL.lo x' (h0.trans h) h1
  by_contra hc
  have := (b2 (L.lo x').val b1.1 (by omega)).2 le_rfl
  have := (a2 (L.lo x').val b1.1 (by omega)).1 (h.trans this)
  omega

theorem Fixed.Good.hi_mono (hL : L.Good ht x₀ x₁ z₀ z₁ A C κ n) {j j' : ℤ} (h0 : z₀ ≤ j) (h : j ≤ j') (h1 : j' ≤ z₁) : (L.hi j).val ≤ (L.hi j').val := by
  obtain ⟨a1, a2, _⟩ := hL.hi j h0 (h.trans h1)
  obtain ⟨b1, b2, _⟩ := hL.hi j' (h0.trans h) h1
  by_contra hc
  have := (a2 (L.hi j).val (by omega) a1.2).2 le_rfl
  have := (b2 (L.hi j).val (by omega) a1.2).1 (this.trans h)
  omega

/-- **"The first maximizing pivot of the layer is monotone"**: the exchange of two winners, all four pairs with a pivot being eligible. -/
theorem won_mono (hL : L.Good ht x₀ x₁ z₀ z₁ A C κ n) (rA : Rising (L.shapeA x₀ x₁) A') (rC : Rising (L.shapeC ht z₀ z₁) C') {q q' : Bid} (hq : q.Full L x₀ x₁ z₀ z₁) (hq' : q'.Full L x₀ x₁ z₀ z₁)
    (h : q.Le q') {a a' : ℤ × ℤ} (ha : q.Won A' C' a) (ha' : q'.Won A' C' a') : a.2 ≤ a'.2 := by
  by_contra hc
  rw [not_le] at hc
  have l1 := hL.lo_mono hq.el.x.1 h.1 hq'.el.x.2
  have r1 := hL.hi_mono hq.el.j.1 h.2 hq'.el.j.2
  have e1 := hq.l; have e2 := hq.r; have e3 := hq'.l; have e4 := hq'.r
  have b1 := ha.1; have b2 := ha'.1
  have f1 := hq.el.feasA hL (p := a'.2) (by omega) (by omega)
  have f2 := hq'.el.feasA hL (p := a'.2) b2.1 b2.2
  have f3 := hq'.el.feasA hL (p := a.2) (by omega) (by omega)
  have f4 := hq.el.feasC hL (p := a'.2) (by omega) (by omega)
  have f5 := hq.el.feasC hL (p := a.2) b1.1 b1.2
  have f6 := hq'.el.feasC hL (p := a.2) (by omega) (by omega)
  have m1 := rA q.x q'.x a'.2 a.2 f1.1 h.1 f2 hc.le f3.2.2
  have m2 := rC a'.2 a.2 q.j q'.j f4.1 hc.le f5 h.2 f6.2.2
  have w1 := ha.2.2.2 a'.2 (by omega) hc
  have w2 := ha'.2.2.1 a.2 (by omega) (by omega)
  rw [ha.2.1] at w1
  rw [ha'.2.1] at w2
  unfold Bid.val at w1 w2
  omega

/-- A sublist whose first winners are all in its bracket. -/
structure Batch.Good (L : Fixed) (x₀ x₁ z₀ z₁ : ℤ) (A' C' : Mat) (b : Batch) : Prop where
  full : ∀ q ∈ b.qs, q.Full L x₀ x₁ z₀ z₁
  won : ∀ q ∈ b.qs, ∀ a, q.Won A' C' a → b.l ≤ a.2 ∧ a.2 ≤ b.r
  sorted : b.qs.Pairwise Bid.Le

/-- In order. -/
def Batch.Before (b b' : Batch) : Prop := b.r ≤ b'.l ∧ ∀ q ∈ b.qs, ∀ q' ∈ b'.qs, q.Le q'

/-- The answers of a sublist. -/
def Batch.Ans (A' C' : Mat) (b : Batch) (r : List (ℤ × ℤ)) : Prop := List.Forall₂ (Bid.Won A' C') b.qs r

/-- The middle pair on the bracket. -/
def Batch.mid (b : Batch) : Option Bid := ((b.qs.drop (b.qs.length / 2)).head?).map fun q => ⟨q.x, q.j, max b.l q.l, min b.r q.r⟩

theorem midsT_spec : ∀ B : List Batch, (midsT B).val = B.filterMap Batch.mid ∧ (midsT B).cost ≤ 3 * B.length + 2 * (B.map fun b => b.qs.length).sum + 1
  | [] => by simp [midsT]
  | b :: B => by
    obtain ⟨h1, h2⟩ := midsT_spec B
    unfold midsT
    simp only [val_bind, cost_bind, cost_tick, val_lenL, cost_lenL, val_dropL, cost_dropL, List.map_cons, List.sum_cons, List.length_cons]
    cases hD : b.qs.drop (b.qs.length / 2) with
    | nil =>
      refine ⟨?_, ?_⟩
      · rw [List.filterMap_cons_none (by rw [Batch.mid, hD]; rfl)]; exact h1
      · simp only [cost_pure]; omega
    | cons q D =>
      refine ⟨?_, ?_⟩
      · rw [List.filterMap_cons_some (b := ⟨q.x, q.j, max b.l q.l, min b.r q.r⟩) (by rw [Batch.mid, hD]; rfl)]; simp [h1]
      · simp only [cost_pure]; omega

theorem mids_length : ∀ B : List Batch, (B.filterMap Batch.mid).length ≤ (B.map fun b => b.qs.length).sum
  | [] => by simp
  | b :: B => by
    have := mids_length B
    simp only [List.map_cons, List.sum_cons]
    cases h : b.mid with
    | none => rw [List.filterMap_cons_none h]; omega
    | some q =>
      rw [List.filterMap_cons_some h, List.length_cons]
      have : b.qs ≠ [] := by rintro e; simp [Batch.mid, e] at h
      have := List.length_pos_of_ne_nil this
      omega

/-- What the middle pair is. -/
theorem Batch.mid_some {b : Batch} {a : Bid} (h : b.mid = some a) : ∃ q D, b.qs = b.qs.take (b.qs.length / 2) ++ q :: D ∧ b.qs.drop (b.qs.length / 2) = q :: D ∧ a = ⟨q.x, q.j, max b.l q.l, min b.r q.r⟩ := by
  unfold Batch.mid at h
  cases hD : b.qs.drop (b.qs.length / 2) with
  | nil => rw [hD] at h; simp at h
  | cons q D =>
    rw [hD] at h
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h
    exact ⟨q, D, by rw [← hD, List.take_append_drop], rfl, h.symm⟩

/-- The middle pair is a task of `bidsT`, and its answer is the first winner of the pair. -/
theorem Batch.Good.mid {b : Batch} (hb : b.Good L x₀ x₁ z₀ z₁ A' C') {q : Bid} (hq : q ∈ b.qs) :
    (⟨q.x, q.j, max b.l q.l, min b.r q.r⟩ : Bid).In L x₀ x₁ z₀ z₁ ∧ ∀ a, Peak (q.val A' C') (max b.l q.l) (min b.r q.r) a → q.Won A' C' a := by
  have hf := hb.full q hq
  obtain ⟨w, hw⟩ := Peak.exists (q.val A' C') hf.el.le
  have h1 := hb.won q hq w hw
  have h2 := hw.1
  refine ⟨⟨hf.el.x, hf.el.j, hf.el.l.trans (le_max_right _ _), (min_le_right _ _).trans hf.el.r, by dsimp only; omega⟩, fun a ha => ?_⟩
  have := hw.shrink (l' := max b.l q.l) (r' := min b.r q.r) (le_max_right _ _) (min_le_right _ _) (by omega) (by omega)
  rw [ha.unique this]; exact hw

/-- The middle pairs of one depth form an ordered list of tasks. -/
theorem mids_ok {B : List Batch} (h1 : ∀ b ∈ B, b.Good L x₀ x₁ z₀ z₁ A' C') (h2 : B.Pairwise Batch.Before) :
    (∀ a ∈ B.filterMap Batch.mid, a.In L x₀ x₁ z₀ z₁) ∧ (B.filterMap Batch.mid).Pairwise Bid.Before := by
  constructor
  · intro a ha
    obtain ⟨b, hb, h⟩ := List.mem_filterMap.1 ha
    obtain ⟨q, D, e, _, rfl⟩ := Batch.mid_some h
    exact ((h1 b hb).mid (q := q) (by rw [e]; simp)).1
  · refine List.pairwise_filterMap.2 (h2.imp fun {b b'} h a ha a' ha' => ?_)
    obtain ⟨q, D, e, _, rfl⟩ := Batch.mid_some ha
    obtain ⟨q', D', e', _, rfl⟩ := Batch.mid_some ha'
    have := h.2 q (by rw [e]; simp) q' (by rw [e']; simp)
    exact ⟨this, by have := h.1; dsimp only; omega⟩

end RangeLIS.Curve
