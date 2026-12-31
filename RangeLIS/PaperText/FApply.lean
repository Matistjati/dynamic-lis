import RangeLIS.PaperText.FVote

/-!
# Lemma "Small piece"(c) and (d): the interval on which an output changes

`tiesProc_eq`: the procedure `Ties` returns `E_η`.  `applyJ_eq`: (c), a ticket is applied to an input.
`inputJ_eq`: (d), an input is changed.  `applyJ_interval`, `inputJ_interval`: both sets are intervals.
-/

namespace RangeLIS.PaperText.Below
open Finset

namespace Piece
variable {Q : ℕ} {χ : Fin Q → ℕ} {pc : Piece} {P L : Finset Pt} {η : Term} {l z s : ℤ} {ω : ℤ → ℤ}

theorem mem_usedEnds : z ∈ pc.usedEnds η l ↔ z ∈ η.ends pc.P₀ pc.a pc.b pc.S ∧ (pc.used η l z).Nonempty := mem_filter

/-- **The procedure `Ties(η)` returns `E_η`**, if the piece is good in the lower state `L`. -/
theorem tiesProc_eq (h : pc.Valid) (hL : OneEach L) (hg : pc.Good χ L) (hl : pc.xm ≤ l) (hη : η ∈ pc.terms) :
    pc.tiesProc χ L η l ω = pc.ties L η l ω := by
  have ue : ∀ z ∈ pc.ties L η l ω, z ∈ pc.usedEnds η l := fun z hz => by
    obtain ⟨h1, h2, -⟩ := mem_ties.1 hz
    obtain ⟨s, hs, -⟩ := exists_term_best h2
    exact mem_usedEnds.2 ⟨h1, s, hs⟩
  unfold tiesProc
  simp only
  split_ifs with hZ
  swap
  · symm; rw [eq_empty_iff_forall_notMem]; intro z hz; exact hZ ⟨z, ue z hz⟩
  have hlo := mem_usedEnds.1 (lo_mem hZ)
  have hhi := mem_usedEnds.1 (hi_mem hZ)
  -- all columns of the search are ends with a used row
  have us : ∀ z, lo (pc.usedEnds η l) ≤ z → z ≤ hi (pc.usedEnds η l) →
      z ∈ η.ends pc.P₀ pc.a pc.b pc.S ∧ (pc.used η l z).Nonempty := by
    intro z z1 z2
    refine ⟨ends_conn h.size η hlo.1 hhi.1 z1 z2, ?_⟩
    obtain ⟨s, hs⟩ := hlo.2
    have := mem_used.1 hs
    exact ⟨s, mem_used.2 ⟨this.1, this.2.1, this.2.2.trans z1⟩⟩
  have val : ∀ z, lo (pc.usedEnds η l) ≤ z → z ≤ hi (pc.usedEnds η l) →
      (pc.termVal χ L η l ω z = pc.read χ L l ω z ↔ z ∈ pc.ties L η l ω) := by
    intro z z1 z2
    obtain ⟨u1, u2⟩ := us z z1 z2
    rw [termVal_eq hL (hg η hη) u1, read_eq h hL hg hl (ends_le hη u1), mem_ties]
    refine ⟨fun e => ⟨u1, fun e' => ?_, e⟩, fun e => e.2.2⟩
    exact (nonempty_iff_ne_empty.1 u2) (maxW_empty_iff.1 e')
  -- the side of the least best row
  have side : ∀ z, lo (pc.usedEnds η l) ≤ z → z ≤ hi (pc.usedEnds η l) → z ∉ pc.ties L η l ω →
      ((∀ t ∈ η.rows pc.P₀ pc.a pc.b pc.S, pc.readLeast χ L l ω z < (t : WithTop ℤ)) → ∀ y < z, y ∉ pc.ties L η l ω) ∧
      (¬ (∀ t ∈ η.rows pc.P₀ pc.a pc.b pc.S, pc.readLeast χ L l ω z < (t : WithTop ℤ)) →
        ∀ y > z, y ∉ pc.ties L η l ω) := by
    intro z z1 z2 hn
    obtain ⟨u1, u2⟩ := us z z1 z2
    have hzl : l ≤ z := by obtain ⟨s, hs⟩ := u2; have := (mem_used.1 hs).2; omega
    obtain ⟨s, hs⟩ := exists_least (P := L) (pc := pc) (ω := ω) hzl
    rw [readLeast_eq h hL hg hl (ends_le hη u1) hs]
    have hne : pc.trueVal L η l ω z ≠ out L pc.a pc.b l ω z := fun e =>
      hn (mem_ties.2 ⟨u1, fun e' => (nonempty_iff_ne_empty.1 u2) (maxW_empty_iff.1 e'), e⟩)
    have hlt := lt_of_le_of_ne (trueVal_le_out h hl hη u1) hne
    obtain ⟨k1, k2⟩ := lem_ties h hL hl hη u1 hlt hs.1
    refine ⟨fun a => k1 fun t ht => WithTop.coe_lt_coe.1 (a t ht), fun a => ?_⟩
    rcases side_of_term h hl hη u1 hne hs.1 with c | c
    · exact absurd (fun t ht => WithTop.coe_lt_coe.2 (c t ht)) a
    · exact k2 c
  refine tiesLoop_eq (fun x hx y hy w h1 h2 => lem_ties_interval h hL hl hη hx hy h1 h2) _ _ _ (by omega)
    (fun z hz => ⟨lo_le (ue z hz), le_hi (ue z hz)⟩) val (fun z z1 z2 hn => (side z z1 z2 hn).1)
    (fun z z1 z2 hn => (side z z1 z2 hn).2)

/-- **Lemma "Small piece"(c)**: applying the ticket of the event `e` to an input finds exactly the ends at which its
output changes.  The high rectangles must be good before and after the event. -/
theorem applyJ_eq (h : pc.Valid) (e : Ev) (P : Finset Pt) (hL : OneEach (e.lo P)) (hH : OneEach (e.hi P))
    (gL : pc.Good χ (e.lo P)) (gH : pc.Good χ (e.hi P)) (hl : pc.xm ≤ l) :
    z ∈ pc.applyJ χ (e.lo P) (e.hi P) e.c l ω ↔
      l ≤ z ∧ z ≤ pc.xp ∧ out (e.hi P) pc.a pc.b l ω z ≠ out (e.lo P) pc.a pc.b l ω z := by
  rw [lem_union h e P l hl ω z]
  unfold applyJ
  simp only [mem_biUnion, mem_inter]
  refine exists_congr fun η => and_congr_right fun hη => ?_
  have hη' := (mem_filter.1 hη).1
  rw [vote_eq e P hL hH (gL η hη') (gH η hη'), tiesProc_eq h hL gL hl hη']

theorem Icc_filter (hz : z ≤ pc.xp) : (Icc l pc.xp).filter (· ≤ z) = Icc l z := by
  ext s; simp only [mem_filter, mem_Icc]; omega

/-- "By Lemma "Change of maxima" it is an interval", for an event. -/
theorem event_interval (h : pc.Valid) (e : Ev) (P : Finset Pt) (hH : OneEach (e.hi P)) {z₁ z₂ : ℤ}
    (h1 : out (e.hi P) pc.a pc.b l ω z₁ ≠ out (e.lo P) pc.a pc.b l ω z₁)
    (h2 : out (e.hi P) pc.a pc.b l ω z₂ ≠ out (e.lo P) pc.a pc.b l ω z₂) (c1 : z₁ ≤ z) (c2 : z ≤ z₂)
    (hz : z₂ ≤ pc.xp) : out (e.hi P) pc.a pc.b l ω z ≠ out (e.lo P) pc.a pc.b l ω z := by
  have key := gain_between (Icc l pc.xp) (fun z s => ω s + tr (e.lo P) pc.a pc.b s z)
    (fun z s => ω s + tr (e.hi P) pc.a pc.b s z) c1 c2 (fun z => up_event e P pc.a pc.b z _ ω)
    (fun s _ s' _ c c' hs hc hc' => by
      have := tr_cross (a := pc.a) (b := pc.b) hH.slotInj h.slab hs.le hc hc'
      omega)
    (fun s _ s' _ c c' _ _ g1 g2 hs hc t _ y t1 t2 _ y1 y2 => by
      have k := tr_patch (c := e.c) (a := pc.a) (b := pc.b) hH.slotInj hs hc
        (by rw [← Ev.lo_eq]; omega) (by rw [← Ev.lo_eq]; omega) t1 t2 y1 y2
      rw [← Ev.lo_eq] at k
      have := up_event e P pc.a pc.b y {t} ω t (mem_singleton_self t)
      simp only at this
      omega)
  rw [Icc_filter hz, Icc_filter (c2.trans hz), Icc_filter (c1.trans (c2.trans hz))] at key
  exact key h1 h2

/-! ### A change of the input -/

/-- The lower and the higher one of the versions `ω` and `ω' = ω + τ` on `[y₁,y₂]`. -/
theorem bump_up {y₁ y₂ τ : ℤ} (hτ : τ = 1 ∨ τ = -1) : ∃ ωl ωh : ℤ → ℤ,
    ωh = (if τ = 1 then bump ω y₁ y₂ τ else ω) ∧
    ((τ = 1 ∧ ωl = ω ∧ ωh = bump ω y₁ y₂ τ) ∨ (τ = -1 ∧ ωh = ω ∧ ωl = bump ω y₁ y₂ τ)) ∧
    ∀ s, (y₁ ≤ s ∧ s ≤ y₂ → ωh s = ωl s + 1) ∧ (¬ (y₁ ≤ s ∧ s ≤ y₂) → ωh s = ωl s) := by
  rcases hτ with rfl | rfl
  · refine ⟨ω, bump ω y₁ y₂ 1, by simp, .inl ⟨rfl, rfl, rfl⟩, fun s => ?_⟩
    unfold bump
    exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  · refine ⟨bump ω y₁ y₂ (-1), ω, by simp, .inr ⟨rfl, rfl, rfl⟩, fun s => ?_⟩
    unfold bump
    exact ⟨fun h => by rw [ite_eq_left h]; ring, fun h => (ite_eq_right h).symm⟩

/-- **Lemma "Small piece"(d)**: a change of the input by `±1` on `[y₁,y₂]` finds exactly the ends at which the output
changes. -/
theorem inputJ_eq (h : pc.Valid) (hP : OneEach P) (hg : pc.Good χ P) (hl : pc.xm ≤ l) {y₁ y₂ τ : ℤ}
    (hτ : τ = 1 ∨ τ = -1) : z ∈ pc.inputJ χ P l ω y₁ y₂ τ ↔
      l ≤ z ∧ z ≤ pc.xp ∧ out P pc.a pc.b l (bump ω y₁ y₂ τ) z ≠ out P pc.a pc.b l ω z := by
  obtain ⟨ωl, ωh, e1, e2, hb⟩ := bump_up (ω := ω) (y₁ := y₁) (y₂ := y₂) hτ
  unfold inputJ
  simp only
  rw [← e1, mem_filter, mem_Icc, and_assoc, and_congr_right_iff]
  intro h1
  rw [and_congr_right_iff]
  intro h2
  obtain ⟨s, hs⟩ := exists_least (P := P) (pc := pc) (ω := ωh) h1
  obtain ⟨t, ht⟩ := exists_greatest (P := P) (pc := pc) (ω := ωh) h1
  rw [readLeast_eq h hP hg hl h2 hs, readGreatest_eq h hP hg hl h2 ht, WithTop.coe_le_coe, WithBot.coe_le_coe]
  have up : Up (Icc l z) (fun s => ωl s + tr P pc.a pc.b s z) (fun s => ωh s + tr P pc.a pc.b s z) := by
    intro r _
    by_cases hr : y₁ ≤ r ∧ r ≤ y₂
    · right; have := (hb r).1 hr; simp only; omega
    · left; have := (hb r).2 hr; simp only; omega
  have key := gain_iff_high up ⟨l, mem_Icc.2 ⟨le_rfl, h1⟩⟩
  have : (out P pc.a pc.b l (bump ω y₁ y₂ τ) z ≠ out P pc.a pc.b l ω z) ↔
      (maxW (Icc l z) (fun s => ωh s + tr P pc.a pc.b s z) ≠ maxW (Icc l z) (fun s => ωl s + tr P pc.a pc.b s z)) := by
    rcases e2 with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> rw [a, b]
    · rfl
    · exact ne_comm
  rw [this, key]
  constructor
  · rintro ⟨a1, a2⟩ r hr er
    have b1 := hs.2 ⟨hr, er⟩
    have b2 := ht.2 ⟨hr, er⟩
    have := (hb r).1 ⟨a1.trans b1, b2.trans a2⟩
    omega
  · intro hall
    have c1 := hall s hs.1.1 hs.1.2
    have c2 := hall t ht.1.1 ht.1.2
    constructor
    · by_contra hn
      have := (hb s).2 (fun a => hn a.1); omega
    · by_contra hn
      have := (hb t).2 (fun a => hn a.2); omega

end Piece
end RangeLIS.PaperText.Below
