import RangeLIS.PaperText.FRead

/-!
# Reading a small piece (a section of an earlier version of the text, "Reading"): the least and the greatest best row

"A layer that attains it only offers best rows.  Among them the least one belongs to the least best pivot of the
second maximum and its least best row in the first, because by Lemma "Winners" the least best row does not decrease
with the pivot.  So the least best row of the term is the least one over the layers that attain the value, and in the
same way we get the greatest one."
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {R : Finset ℤ} {w : ℤ → ℤ} {t s : ℤ}

theorem leastRow_le (hs : s ∈ R) (h : (w s : WithBot ℤ) = maxW R w) : leastRow R w ≤ s :=
  Finset.inf_le (f := fun s : ℤ => (s : WithTop ℤ)) (mem_filter.2 ⟨hs, h⟩)

theorem le_leastRow (h : ∀ s ∈ R, (w s : WithBot ℤ) = maxW R w → t ≤ s) : (t : WithTop ℤ) ≤ leastRow R w :=
  Finset.le_inf fun s hs => WithTop.coe_le_coe.2 (h s (mem_filter.1 hs).1 (mem_filter.1 hs).2)

theorem le_greatestRow (hs : s ∈ R) (h : (w s : WithBot ℤ) = maxW R w) : (s : WithBot ℤ) ≤ greatestRow R w :=
  Finset.le_sup (f := fun s : ℤ => (s : WithBot ℤ)) (mem_filter.2 ⟨hs, h⟩)

theorem greatestRow_le (h : ∀ s ∈ R, (w s : WithBot ℤ) = maxW R w → s ≤ t) : greatestRow R w ≤ (t : WithBot ℤ) :=
  Finset.sup_le fun s hs => WithBot.coe_le_coe.2 (h s (mem_filter.1 hs).1 (mem_filter.1 hs).2)

namespace Piece
variable {Q : ℕ} {χ : Fin Q → ℕ} {pc : Piece} {P : Finset Pt} {η : Term} {l z s : ℤ} {ω : ℤ → ℤ}

theorem coe_le_out {m : ℤ} : (m : WithBot ℤ) ≤ out P pc.a pc.b l ω z ↔
    ∃ s, l ≤ s ∧ s ≤ z ∧ m ≤ ω s + tr P pc.a pc.b s z := by
  rw [out, coe_le_maxW]; simp only [mem_Icc, and_assoc]

/-- A row with a pivot that together give the value of `g` is a best row. -/
theorem best_of_offer (hP : OneEach P) {q : Fin Q} {p : Pt} (hp : p ∈ pc.lay χ η q) (h1 : p.2 ≤ z)
    (hs : s ∈ pc.used η l p.2)
    (h : out P pc.a pc.b l ω z = ((ω s + ch P (pc.a, s) p + ch P p (pc.b, z) : ℤ) : WithBot ℤ)) :
    Best P pc.a pc.b l ω z s := by
  rw [mem_used] at hs
  have h2 := offer_le hP.slotInj (lay_mem hp).1 (lay_mem hp).2 hs.2.2 h1
  unfold offer at h2
  have h3 : l ≤ s ∧ s ≤ z := ⟨hs.2.1, hs.2.2.trans h1⟩
  refine ⟨mem_Icc.2 h3, le_antisymm (by rw [h, WithBot.coe_le_coe]; omega) (coe_le_out.2 ⟨s, h3.1, h3.2, le_rfl⟩)⟩

/-- The value of the first maximum at a best pivot of a layer that attains the value of `g`. -/
theorem first_of_best {L : Finset Pt} {p : Pt} (hp : p ∈ pc.bestPiv P η L l ω z)
    (hv : pc.second P η L l ω z = out P pc.a pc.b l ω z) (hs : s ∈ pc.used η l p.2)
    (hb : ((ω s + ch P (pc.a, s) p : ℤ) : WithBot ℤ) = maxW (pc.used η l p.2) fun s => ω s + ch P (pc.a, s) p) :
    out P pc.a pc.b l ω z = ((ω s + ch P (pc.a, s) p + ch P p (pc.b, z) : ℤ) : WithBot ℤ) := by
  have h1 := (mem_filter.1 hp).2
  rw [← hv, ← h1, first, ← hb, ← WithBot.coe_add]

/-- A pivot through which the pair of a best row is hit is a best pivot, and the row is best for it. -/
theorem piv_of_hit (hP : OneEach P) {q : Fin Q} (hv : pc.second P η (pc.lay χ η q) l ω z = out P pc.a pc.b l ω z)
    (hb : Best P pc.a pc.b l ω z s) (hs : s ∈ η.rows pc.P₀ pc.a pc.b pc.S)
    {p : Pt} (hp : p ∈ pc.lay χ η q) (h1 : s ≤ p.2) (h2 : p.2 ≤ z)
    (h3 : offer P pc.a pc.b s z p = tr P pc.a pc.b s z) :
    p ∈ pc.bestPiv P η (pc.lay χ η q) l ω z ∧ s ∈ pc.used η l p.2 ∧
      ((ω s + ch P (pc.a, s) p : ℤ) : WithBot ℤ) = maxW (pc.used η l p.2) fun s => ω s + ch P (pc.a, s) p := by
  have hu : s ∈ pc.used η l p.2 := mem_used.2 ⟨hs, (mem_Icc.1 hb.1).1, h1⟩
  unfold offer at h3
  have mx : ∀ t ∈ pc.used η l p.2, ω t + ch P (pc.a, t) p ≤ ω s + ch P (pc.a, s) p := by
    intro t ht
    have k1 := offer_le hP.slotInj (lay_mem hp).1 (lay_mem hp).2 (mem_used.1 ht).2.2 h2
    unfold offer at k1
    have k2 : ((ω t + tr P pc.a pc.b t z : ℤ) : WithBot ℤ) ≤ out P pc.a pc.b l ω z :=
      coe_le_out.2 ⟨t, (mem_used.1 ht).2.1, (mem_used.1 ht).2.2.trans h2, le_rfl⟩
    rw [hb.2, WithBot.coe_le_coe] at k2
    omega
  have e := (best_iff (w := fun s => ω s + ch P (pc.a, s) p) hu).2 mx
  refine ⟨mem_filter.2 ⟨mem_filter.2 ⟨hp, h2⟩, ?_⟩, hu, e.symm⟩
  rw [first, e, hv, hb.2, ← WithBot.coe_add, WithBot.coe_inj]
  omega

/-- Two pivots of a layer, the first one not higher: then it is not further west. -/
theorem lay_order (h : pc.Valid) {q : Fin Q} {p p' : Pt} (hp : p ∈ pc.lay χ η q) (hp' : p' ∈ pc.lay χ η q)
    (hle : p.2 ≤ p'.2) : p'.1 ≤ p.1 := by
  rcases hle.eq_or_lt with e | hlt
  · have h1 := (mem_btw.1 (mem_layerAt hp).1).1
    have h2 := (mem_btw.1 (mem_layerAt hp').1).1
    rw [h.one p h1 p' h2 (.inr e)]
  · by_contra hn
    exact layer_anti hp hp' ⟨not_le.1 hn, hlt⟩

/-- The value of the first maximum at a best pivot is attained. -/
theorem exists_first {L : Finset Pt} {p : Pt} (hp : p ∈ pc.bestPiv P η L l ω z)
    (hv : pc.second P η L l ω z = out P pc.a pc.b l ω z) (hne : out P pc.a pc.b l ω z ≠ ⊥) :
    ∃ s ∈ pc.used η l p.2, ((ω s + ch P (pc.a, s) p : ℤ) : WithBot ℤ) =
      maxW (pc.used η l p.2) fun s => ω s + ch P (pc.a, s) p := by
  have h1 := (mem_filter.1 hp).2
  have : (pc.used η l p.2).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro e
    rw [first, e] at h1
    apply hne
    rw [← hv, ← h1]; simp [maxW]
  obtain ⟨s, hs, e, -⟩ := exists_maxW (w := fun s => ω s + ch P (pc.a, s) p) this
  exact ⟨s, hs, e.symm⟩

/-- The layer finds its least best row, and no smaller one: the least best row of `g`, if the layer hits its pair. -/
theorem layLeast_spec (h : pc.Valid) (hP : OneEach P) {q : Fin Q}
    (hv : pc.second P η (pc.lay χ η q) l ω z = out P pc.a pc.b l ω z)
    (hs : IsLeast {s | Best P pc.a pc.b l ω z s} s) :
    (s : WithTop ℤ) ≤ pc.layLeast P η (pc.lay χ η q) l ω z ∧
    (s ∈ η.rows pc.P₀ pc.a pc.b pc.S → Hits P pc.a pc.b (pc.lay χ η q) s z →
      pc.layLeast P η (pc.lay χ η q) l ω z ≤ s) := by
  have low : ∀ p ∈ pc.bestPiv P η (pc.lay χ η q) l ω z, ∀ t ∈ pc.used η l p.2,
      ((ω t + ch P (pc.a, t) p : ℤ) : WithBot ℤ) = maxW (pc.used η l p.2) (fun s => ω s + ch P (pc.a, s) p) →
      s ≤ t := by
    intro p hp t ht e
    have hp' := mem_filter.1 (mem_filter.1 hp).1
    exact hs.2 (best_of_offer hP hp'.1 hp'.2 ht (first_of_best hp hv ht e))
  constructor
  · refine Finset.le_inf fun p hp => le_leastRow fun t ht e => low p (mem_filter.1 hp).1 t ht e
  · rintro hr ⟨p, hp, h1, h2, h3⟩
    obtain ⟨m1, m2, m3⟩ := piv_of_hit hP hv hs.1 hr hp h1 h2 h3
    obtain ⟨p₀, hp0, hmin⟩ := exists_min_image _ (fun p : Pt => p.2) ⟨p, m1⟩
    have hne : out P pc.a pc.b l ω z ≠ ⊥ := by rw [hs.1.2]; exact WithBot.coe_ne_bot
    obtain ⟨s₀, hs0, e0⟩ := exists_first hp0 hv hne
    have hle := low p₀ hp0 s₀ hs0 e0
    have k0 := mem_used.1 hs0
    have hp0' := (mem_filter.1 (mem_filter.1 hp0).1).1
    have hu : s ∈ pc.used η l p₀.2 := mem_used.2 ⟨hr, (mem_used.1 m2).2.1, hle.trans k0.2.2⟩
    have hpp := hmin p m1
    have mon := ch_monge hP.slotInj (u := (pc.a, s)) (u' := (pc.a, s₀)) (v := p₀) (v' := p) le_rfl hle
      (lay_order h hp0' hp hpp) hpp ⟨(lay_mem hp0').1, k0.2.2⟩ ⟨(lay_mem hp).1, h1⟩
    have k1 := (best_iff (w := fun s => ω s + ch P (pc.a, s) p) m2).1 m3.symm s₀
      (mem_used.2 ⟨k0.1, k0.2.1, k0.2.2.trans hpp⟩)
    have k2 := (best_iff (w := fun s => ω s + ch P (pc.a, s) p₀) hs0).1 e0.symm
    refine le_trans (Finset.inf_le (mem_filter.2 ⟨hp0, hmin⟩)) (leastRow_le hu ?_)
    refine ((best_iff (w := fun s => ω s + ch P (pc.a, s) p₀) hu).2 fun t ht => ?_).symm
    have := k2 t ht
    omega

theorem layGreatest_spec (h : pc.Valid) (hP : OneEach P) {q : Fin Q}
    (hv : pc.second P η (pc.lay χ η q) l ω z = out P pc.a pc.b l ω z)
    (hs : IsGreatest {s | Best P pc.a pc.b l ω z s} s) :
    pc.layGreatest P η (pc.lay χ η q) l ω z ≤ (s : WithBot ℤ) ∧
    (s ∈ η.rows pc.P₀ pc.a pc.b pc.S → Hits P pc.a pc.b (pc.lay χ η q) s z →
      (s : WithBot ℤ) ≤ pc.layGreatest P η (pc.lay χ η q) l ω z) := by
  have upp : ∀ p ∈ pc.bestPiv P η (pc.lay χ η q) l ω z, ∀ t ∈ pc.used η l p.2,
      ((ω t + ch P (pc.a, t) p : ℤ) : WithBot ℤ) = maxW (pc.used η l p.2) (fun s => ω s + ch P (pc.a, s) p) →
      t ≤ s := by
    intro p hp t ht e
    have hp' := mem_filter.1 (mem_filter.1 hp).1
    exact hs.2 (best_of_offer hP hp'.1 hp'.2 ht (first_of_best hp hv ht e))
  constructor
  · refine Finset.sup_le fun p hp => greatestRow_le fun t ht e => upp p (mem_filter.1 hp).1 t ht e
  · rintro hr ⟨p, hp, h1, h2, h3⟩
    obtain ⟨m1, m2, m3⟩ := piv_of_hit hP hv hs.1 hr hp h1 h2 h3
    obtain ⟨p₀, hp0, hmax⟩ := exists_max_image _ (fun p : Pt => p.2) ⟨p, m1⟩
    have hne : out P pc.a pc.b l ω z ≠ ⊥ := by rw [hs.1.2]; exact WithBot.coe_ne_bot
    obtain ⟨s₀, hs0, e0⟩ := exists_first hp0 hv hne
    have hle := upp p₀ hp0 s₀ hs0 e0
    have k0 := mem_used.1 hs0
    have hp0' := (mem_filter.1 (mem_filter.1 hp0).1).1
    have hpp := hmax p m1
    have hu : s ∈ pc.used η l p₀.2 := mem_used.2 ⟨hr, (mem_used.1 m2).2.1, h1.trans hpp⟩
    have mon := ch_monge hP.slotInj (u := (pc.a, s₀)) (u' := (pc.a, s)) (v := p) (v' := p₀) le_rfl hle
      (lay_order h hp hp0' hpp) hpp ⟨(lay_mem hp).1, h1⟩ ⟨(lay_mem hp0').1, k0.2.2⟩
    have k1 := (best_iff (w := fun s => ω s + ch P (pc.a, s) p) m2).1 m3.symm s₀
      (mem_used.2 ⟨k0.1, k0.2.1, hle.trans h1⟩)
    have k2 := (best_iff (w := fun s => ω s + ch P (pc.a, s) p₀) hs0).1 e0.symm
    refine le_trans (le_greatestRow hu ?_) (Finset.le_sup (f := fun p : Pt =>
      greatestRow (pc.used η l p.2) fun s => ω s + ch P (pc.a, s) p) (mem_filter.2 ⟨hp0, hmax⟩))
    refine ((best_iff (w := fun s => ω s + ch P (pc.a, s) p₀) hu).2 fun t ht => ?_).symm
    have := k2 t ht
    omega

end Piece
end RangeLIS.PaperText.Below
