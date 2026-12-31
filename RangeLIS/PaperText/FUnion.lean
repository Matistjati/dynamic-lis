import RangeLIS.PaperText.FRowsMain

/-!
# Lemmas "Union" and "Ties" (a section of an earlier version of the text)

For an event `e` and the points `P` before it, `e.lo P` and `e.hi P` are the states without and with `c*`.
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {pc : Piece} {P L H : Finset Pt} {η : Term} {l z s : ℤ} {ω : ℤ → ℤ}

namespace Piece

/-- From the lower to the higher state each value grows by `0` or `1`. -/
theorem up_event (e : Ev) (P : Finset Pt) (a b z : ℤ) (R : Finset ℤ) (ω : ℤ → ℤ) :
    Up R (fun s => ω s + tr (e.lo P) a b s z) (fun s => ω s + tr (e.hi P) a b s z) := by
  intro s _
  have h1 := ch_erase_le (P := e.hi P) e.c (a, s) (b, z)
  have h2 := ch_le_erase (P := e.hi P) e.c (a, s) (b, z)
  rw [← Ev.lo_eq] at h1 h2
  simp only [tr] at *
  omega

/-- `g⁻ ≤ g⁺`, for the rows of a term. -/
theorem trueVal_mono (e : Ev) (P : Finset Pt) : pc.trueVal (e.lo P) η l ω z ≤ pc.trueVal (e.hi P) η l ω z := by
  refine Finset.sup_mono_fun fun s _ => ?_
  have h1 := ch_erase_le (P := e.hi P) e.c (pc.a, s) (pc.b, z)
  rw [← Ev.lo_eq] at h1
  rw [WithBot.coe_le_coe]; simp only [tr]; omega

theorem mem_gain (e : Ev) (P : Finset Pt) : z ∈ pc.gain (e.lo P) (e.hi P) η l ω ↔
    z ∈ η.ends pc.P₀ pc.a pc.b pc.S ∧ pc.trueVal (e.hi P) η l ω z ≠ pc.trueVal (e.lo P) η l ω z := by
  unfold gain
  rw [mem_filter, and_congr_right_iff]
  intro _
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (trueVal_mono e P) h.symm⟩

/-- "It is a changed term": the pair of a row that gains has `c*` between its vertices. -/
theorem mem_changed (e : Ev) (P : Finset Pt) (hη : η ∈ pc.at_ z) (hs : s ∈ pc.used η l z)
    (g : ω s + (tr (e.hi P) pc.a pc.b s z : ℤ) = ω s + tr (e.lo P) pc.a pc.b s z + 1) : η ∈ pc.changed e.c := by
  have hne : ¬ ¬ (((pc.a, s) : Pt) ≺ e.c ∧ e.c ≤ (pc.b, z)) := fun hn => by
    have := ch_erase_eq (P := e.hi P) hn
    rw [← Ev.lo_eq] at this
    unfold tr at g; omega
  have h := not_not.1 hne
  have h1 : η.x₁ pc.P₀ pc.a pc.b pc.S ≤ s := lo_le (mem_used.1 hs).1
  have h2 : z ≤ η.z₂ pc.P₀ pc.a pc.b pc.S := le_hi (mem_at.1 hη).2
  exact mem_filter.2 ⟨(mem_at.1 hη).1, h1.trans_lt h.1.2, h.2.2.trans h2⟩

theorem ends_le (hη : η ∈ pc.terms) (hz : z ∈ η.ends pc.P₀ pc.a pc.b pc.S) : z ≤ pc.xp :=
  ((termsAux_range _ _ _ _ hη).2 z hz).2

theorem mem_ties : z ∈ pc.ties L η l ω ↔ z ∈ η.ends pc.P₀ pc.a pc.b pc.S ∧ pc.trueVal L η l ω z ≠ ⊥ ∧
    pc.trueVal L η l ω z = out L pc.a pc.b l ω z := mem_filter

theorem exists_term_best (h : pc.trueVal L η l ω z ≠ ⊥) : ∃ s ∈ pc.used η l z,
    ((ω s + tr L pc.a pc.b s z : ℤ) : WithBot ℤ) = pc.trueVal L η l ω z := by
  have hne : (pc.used η l z).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro e; exact h (maxW_empty_iff.2 e)
  obtain ⟨s, hs, e, -⟩ := exists_maxW (w := fun s => ω s + tr L pc.a pc.b s z) hne
  exact ⟨s, hs, e.symm⟩

end Piece

open Piece

/-- **Lemma "Union".**  "`J = ⋃_η (J_η ∩ E_η)`, over all changed terms `η`."
`J` is the set of the ends (from the first height `l` of the input on) at which `g_i` changes, `gain` is `J_η` and
`ties` is `E_η`.  Difference: none.  No high rectangle has to be good for this. -/
theorem lem_union (h : pc.Valid) (e : Ev) (P : Finset Pt) (l : ℤ) (hl : pc.xm ≤ l) (ω : ℤ → ℤ) (z : ℤ) :
    (l ≤ z ∧ z ≤ pc.xp ∧ out (e.hi P) pc.a pc.b l ω z ≠ out (e.lo P) pc.a pc.b l ω z) ↔
      ∃ η ∈ pc.changed e.c, z ∈ pc.gain (e.lo P) (e.hi P) η l ω ∧ z ∈ pc.ties (e.lo P) η l ω := by
  constructor
  · rintro ⟨-, hz, hne⟩
    -- "a column `z` is in `J` if and only if in the lower state some best row `s` gains at `z`"
    obtain ⟨s, hs, b1, g⟩ := (gain_iff_low (up_event e P pc.a pc.b z (Icc l z) ω)).1 hne
    have hb : Best (e.lo P) pc.a pc.b l ω z s := ⟨hs, b1⟩
    obtain ⟨η, hη, hu⟩ := (rows_cover h hl hz).1 hs
    obtain ⟨t1, t2⟩ := trueVal_of_best h hl hz hb hη hu
    refine ⟨η, mem_changed e P hη hu g, (mem_gain e P).2 ⟨(mem_at.1 hη).2, ?_⟩, mem_ties.2
      ⟨(mem_at.1 hη).2, by rw [t2]; exact WithBot.coe_ne_bot, t1⟩⟩
    exact (gain_iff_low (up_event e P pc.a pc.b z (pc.used η l z) ω)).2 ⟨s, hu, t2, g⟩
  · rintro ⟨η, hη, hg, ht⟩
    obtain ⟨g1, g2⟩ := (mem_gain e P).1 hg
    obtain ⟨-, -, g3⟩ := mem_ties.1 ht
    have hη' := (mem_filter.1 hη).1
    have hz := ends_le hη' g1
    -- "some row that is best in `η` in the lower state gains, and since there is a tie, it is best among all rows"
    obtain ⟨s, hs, b1, g⟩ := (gain_iff_low (up_event e P pc.a pc.b z (pc.used η l z) ω)).1 g2
    have hb := best_of_term h hl hz (mem_at.2 ⟨hη', g1⟩) g3 hs b1.symm
    have hsz := (mem_used.1 hs).2
    exact ⟨hsz.1.trans hsz.2, hz, (gain_iff_low (up_event e P pc.a pc.b z (Icc l z) ω)).2 ⟨s, hb.1, hb.2, g⟩⟩

/-- **Lemma "Ties".**  "Let `z` be an end of the term `η`, let `V_η⁻(z) < g_i⁻(z)`, and let `s` be any row that is best at
`z` in the lower state.  If `s` is less than the rows of `η`, then no end `z' < z` of `η` is in `E_η`.  If `s` is
greater than the rows of `η`, then no end `z' > z` is."
`L` is the state (the text uses the lower one; the lemma holds in every state).  Difference: none. -/
theorem lem_ties (h : pc.Valid) (hL : OneEach L) (hl : pc.xm ≤ l) (hη : η ∈ pc.terms)
    (hz : z ∈ η.ends pc.P₀ pc.a pc.b pc.S) (hlt : pc.trueVal L η l ω z < out L pc.a pc.b l ω z)
    (hs : Best L pc.a pc.b l ω z s) :
    ((∀ t ∈ η.rows pc.P₀ pc.a pc.b pc.S, s < t) → ∀ z' < z, z' ∉ pc.ties L η l ω) ∧
    ((∀ t ∈ η.rows pc.P₀ pc.a pc.b pc.S, t < s) → ∀ z' > z, z' ∉ pc.ties L η l ω) := by
  have hs1 := mem_Icc.1 hs.1
  have hzx := ends_le hη hz
  -- a tie at `z'` gives a row `t` of `η` that is best at `z'`
  have tie : ∀ z', z' ∈ pc.ties L η l ω → ∃ t ∈ pc.used η l z', ∀ r, l ≤ r → r ≤ z' →
      ω r + tr L pc.a pc.b r z' ≤ ω t + tr L pc.a pc.b t z' := by
    intro z' ht
    obtain ⟨h1, h2, h3⟩ := mem_ties.1 ht
    obtain ⟨t, hu, e⟩ := exists_term_best h2
    have hb := best_of_term h hl (ends_le hη h1) (mem_at.2 ⟨hη, h1⟩) h3 hu e
    refine ⟨t, hu, fun r r1 r2 => ?_⟩
    have := coe_le_out (P := L) (pc := pc) (ω := ω).2 ⟨r, r1, r2, le_rfl⟩
    rw [hb.2, WithBot.coe_le_coe] at this
    exact this
  -- at `z` every row of `η` is worse than `s`
  have worse : ∀ t ∈ pc.used η l z, ω t + tr L pc.a pc.b t z < ω s + tr L pc.a pc.b s z := by
    intro t ht
    have := lt_of_le_of_lt (le_maxW (w := fun s => ω s + tr L pc.a pc.b s z) ht) hlt
    rw [hs.2, WithBot.coe_lt_coe] at this
    exact this
  constructor
  · intro hall z' hz' ht
    obtain ⟨t, hu, hb⟩ := tie z' ht
    rw [mem_used] at hu
    have hst := hall t hu.1
    have c := tr_cross (a := pc.a) (b := pc.b) hL.slotInj h.slab hst.le hu.2.2 hz'.le
    have k1 := worse t (mem_used.2 ⟨hu.1, hu.2.1, hu.2.2.trans hz'.le⟩)
    have k2 := hb s hs1.1 (hst.le.trans hu.2.2)
    omega
  · intro hall z' hz' ht
    obtain ⟨t, hu, hb⟩ := tie z' ht
    rw [mem_used] at hu
    have hst := hall t hu.1
    have hz'' : z < z' := hz'
    have c := tr_cross (a := pc.a) (b := pc.b) hL.slotInj h.slab hst.le hs1.2 hz''.le
    have k1 := worse t (mem_used.2 ⟨hu.1, hu.2.1, hst.le.trans hs1.2⟩)
    have k2 := hb s hs1.1 (hs1.2.trans hz''.le)
    omega

/-- As there is no tie at `z`, the best row `s` is not a row of `η`; the rows of `η` are an interval, so `s` is less than
all of them or greater than all of them. -/
theorem side_of_term (h : pc.Valid) (hl : pc.xm ≤ l) (hη : η ∈ pc.terms) (hz : z ∈ η.ends pc.P₀ pc.a pc.b pc.S)
    (hne : pc.trueVal L η l ω z ≠ out L pc.a pc.b l ω z) (hs : Best L pc.a pc.b l ω z s) :
    (∀ t ∈ η.rows pc.P₀ pc.a pc.b pc.S, s < t) ∨ (∀ t ∈ η.rows pc.P₀ pc.a pc.b pc.S, t < s) := by
  have hn : s ∉ η.rows pc.P₀ pc.a pc.b pc.S := fun hr =>
    hne (trueVal_of_best h hl (ends_le hη hz) hs (mem_at.2 ⟨hη, hz⟩) (mem_used.2 ⟨hr, mem_Icc.1 hs.1⟩)).1
  by_contra hc
  rw [not_or] at hc
  push Not at hc
  obtain ⟨⟨t, ht, t1⟩, ⟨r, hr, r1⟩⟩ := hc
  exact hn (rows_conn h.size η ht hr t1 r1)

theorem trueVal_le_out (h : pc.Valid) (hl : pc.xm ≤ l) (hη : η ∈ pc.terms)
    (hz : z ∈ η.ends pc.P₀ pc.a pc.b pc.S) : pc.trueVal L η l ω z ≤ out L pc.a pc.b l ω z := by
  rw [out_eq h hl (ends_le hη hz)]
  exact Finset.le_sup (f := fun η => pc.trueVal L η l ω z) (mem_at.2 ⟨hη, hz⟩)

/-- **Lemma "Ties", last sentence**: "So `E_η` is an interval." -/
theorem lem_ties_interval (h : pc.Valid) (hL : OneEach L) (hl : pc.xm ≤ l) (hη : η ∈ pc.terms) {z₁ z₂ : ℤ}
    (h1 : z₁ ∈ pc.ties L η l ω) (h2 : z₂ ∈ pc.ties L η l ω) (c1 : z₁ ≤ z) (c2 : z ≤ z₂) :
    z ∈ pc.ties L η l ω := by
  obtain ⟨a1, a2, a3⟩ := mem_ties.1 h1
  obtain ⟨b1, b2, b3⟩ := mem_ties.1 h2
  have hz := ends_conn h.size η a1 b1 c1 c2
  obtain ⟨t, ht, -⟩ := exists_term_best a2
  have ht' := mem_used.1 ht
  by_contra hn
  have hbot : pc.trueVal L η l ω z ≠ ⊥ := by
    intro e
    have := maxW_empty_iff.1 e
    exact notMem_empty t (this ▸ mem_used.2 ⟨ht'.1, ht'.2.1, ht'.2.2.trans c1⟩)
  have hne : pc.trueVal L η l ω z ≠ out L pc.a pc.b l ω z := fun e => hn (mem_ties.2 ⟨hz, hbot, e⟩)
  have hlt := lt_of_le_of_ne (trueVal_le_out h hl hη hz) hne
  obtain ⟨s, hs⟩ := exists_best (P := L) (pc := pc) (ω := ω) (ht'.2.1.trans (ht'.2.2.trans c1))
  have d1 : z₁ ≠ z := fun e => hn (e ▸ h1)
  have d2 : z ≠ z₂ := fun e => hn (e ▸ h2)
  obtain ⟨k1, k2⟩ := lem_ties h hL hl hη hz hlt hs
  rcases side_of_term h hl hη hz hne hs with c | c
  · exact k1 c z₁ (lt_of_le_of_ne c1 d1) h1
  · exact k2 c z₂ (lt_of_le_of_ne c2 d2) h2

end RangeLIS.PaperText.Below
