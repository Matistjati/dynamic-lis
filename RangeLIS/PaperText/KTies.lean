import RangeLIS.PaperText.FPiece

/-!
# The application of a ticket as the text has it now (a section of an earlier version of the text, "An event and ties")

The text was changed at two places, and this file is about the new sentences; the lemmas "Union" and "Ties" stay as they are (`lem_union`, `lem_ties`).

* **The vote.** "So for the first and the last element of each interval that is not empty we count the intervals that contain it, and `J_η` goes from the least to the greatest of these elements that is in more than `Q/2` intervals."  `votedT`: these elements; `votedT_spec`: they give `J_η`.
* **`Ties(η)`** begins with `[z₁,z₂] := J_η` and returns `J_η ∩ E_η`.  `tiesT`: the procedure; `tiesT_eq`.
* `applyT`: "the union of the results is `J`"; **`lem_piece_cT`**: Lemma "Small piece" (c) for it.

The counted program is in `KPiece.lean`.
-/

namespace RangeLIS.PaperText.Below
open Finset

namespace Piece
variable {Q : ℕ} {χ : Fin Q → ℕ} {pc : Piece} {P L H : Finset Pt} {η : Term} {l z : ℤ} {ω : ℤ → ℤ}

/-! ### The vote -/

/-- The ends of the intervals `I q = [(I q).1, (I q).2]` that are not empty, if they are in more than half of the intervals. -/
def votedT (I : Fin Q → ℤ × ℤ) : Finset ℤ :=
  ((univ.filter fun q => (I q).1 ≤ (I q).2).image (fun q => (I q).1) ∪ (univ.filter fun q => (I q).1 ≤ (I q).2).image fun q => (I q).2).filter fun z =>
    Q < 2 * (univ.filter fun q => (I q).1 ≤ z ∧ z ≤ (I q).2).card

/-- "If it is not empty, its first element is the first element of one of the `Q` intervals, since the column before it is in fewer of them, and in the same way its last element is the last element of one of them."  So if the columns `G` in more than half of the intervals are an interval,
it goes from the least to the greatest element of `votedT`. -/
theorem votedT_spec (I : Fin Q → ℤ × ℤ) (G : Finset ℤ) (hG : ∀ z, z ∈ G ↔ Q < 2 * (univ.filter fun q => (I q).1 ≤ z ∧ z ≤ (I q).2).card)
    (conv : ∀ x ∈ G, ∀ z ∈ G, ∀ y, x ≤ y → y ≤ z → y ∈ G) : (∀ z, z ∈ G ↔ ∃ a ∈ votedT I, ∃ b ∈ votedT I, a ≤ z ∧ z ≤ b) ∧ (G.Nonempty ↔ (votedT I).Nonempty) := by
  have sub : ∀ z ∈ votedT I, z ∈ G := fun z hz => (hG z).2 (mem_filter.1 hz).2
  have low : ∀ (h : G.Nonempty), G.min' h ∈ votedT I := fun h => by
    have m := G.min'_mem h
    have n : G.min' h - 1 ∉ G := fun c => by have := G.min'_le _ c; omega
    rw [hG] at m n
    obtain ⟨q, hq, hn⟩ : ∃ q ∈ univ.filter fun q => (I q).1 ≤ G.min' h ∧ G.min' h ≤ (I q).2, q ∉ univ.filter fun q => (I q).1 ≤ G.min' h - 1 ∧ G.min' h - 1 ≤ (I q).2 := by
      by_contra c
      push Not at c
      have := card_le_card (show (univ.filter fun q => (I q).1 ≤ G.min' h ∧ G.min' h ≤ (I q).2) ⊆ _ from c)
      omega
    have a := (mem_filter.1 hq).2
    have b : ¬ ((I q).1 ≤ G.min' h - 1 ∧ G.min' h - 1 ≤ (I q).2) := fun b => hn (mem_filter.2 ⟨mem_univ q, b⟩)
    have e : (I q).1 = G.min' h := by omega
    exact mem_filter.2 ⟨mem_union_left _ (mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ q, a.1.trans a.2⟩, e⟩), m⟩
  have high : ∀ (h : G.Nonempty), G.max' h ∈ votedT I := fun h => by
    have m := G.max'_mem h
    have n : G.max' h + 1 ∉ G := fun c => by have := G.le_max' _ c; omega
    rw [hG] at m n
    obtain ⟨q, hq, hn⟩ : ∃ q ∈ univ.filter fun q => (I q).1 ≤ G.max' h ∧ G.max' h ≤ (I q).2, q ∉ univ.filter fun q => (I q).1 ≤ G.max' h + 1 ∧ G.max' h + 1 ≤ (I q).2 := by
      by_contra c
      push Not at c
      have := card_le_card (show (univ.filter fun q => (I q).1 ≤ G.max' h ∧ G.max' h ≤ (I q).2) ⊆ _ from c)
      omega
    have a := (mem_filter.1 hq).2
    have b : ¬ ((I q).1 ≤ G.max' h + 1 ∧ G.max' h + 1 ≤ (I q).2) := fun b => hn (mem_filter.2 ⟨mem_univ q, b⟩)
    have e : (I q).2 = G.max' h := by omega
    exact mem_filter.2 ⟨mem_union_right _ (mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ q, a.1.trans a.2⟩, e⟩), m⟩
  exact ⟨fun z => ⟨fun hz => ⟨_, low ⟨z, hz⟩, _, high ⟨z, hz⟩, G.min'_le z hz, G.le_max' z hz⟩, fun ⟨a, ha, b, hb, h1, h2⟩ => conv a (sub a ha) b (sub b hb) z h1 h2⟩,
    fun h => ⟨_, low h⟩, fun ⟨z, hz⟩ => ⟨z, sub z hz⟩⟩

/-! ### The procedure `Ties` -/

/-- **The procedure `Ties(η)`**, with the values and best rows that the piece reads in the lower state `L`; `J` is the interval `J_η`.  "`[z₁,z₂] := J_η`; while `z₁ ≤ z₂`: `z := ⌊(z₁+z₂)/2⌋`; compare `V_η(z)` with `g_i(z)`; let `s` be the least best row of
`g_i` at `z`.  If they are equal: return the interval of ties around `z` in `J_η`, with both ends found by binary search.  If `s` is less than the rows of `η`: `z₁ := z+1`; else `z₂ := z-1`.  Return `∅`."
(`tiesLoop` looks for the ends in the present `[z₁,z₂]`.) -/
def tiesT (χ : Fin Q → ℕ) (pc : Piece) (L : Finset Pt) (η : Term) (l : ℤ) (ω : ℤ → ℤ) (J : Finset ℤ) : Finset ℤ :=
  if J.Nonempty then
    tiesLoop (fun z => pc.termVal χ L η l ω z) (fun z => pc.read χ L l ω z) (fun z => pc.readLeast χ L l ω z) (η.rows pc.P₀ pc.a pc.b pc.S) ((hi J - lo J).toNat + 2) (lo J) (hi J)
  else ∅

/-- "By Lemma "Union" we need the ties only in `J_η`.  There every column has a feasible row in `η`."
"By Lemma "Ties" the search never leaves a tie behind, and the last two searches are correct because `J_η ∩ E_η` is an interval."  For every interval `J` of ends with a used row. -/
theorem tiesT_eq (h : pc.Valid) (hL : OneEach L) (hg : pc.Good χ L) (hl : pc.xm ≤ l) (hη : η ∈ pc.terms) {J : Finset ℤ} (us : ∀ z ∈ J, z ∈ η.ends pc.P₀ pc.a pc.b pc.S ∧ (pc.used η l z).Nonempty)
    (conv : ∀ x ∈ J, ∀ z ∈ J, ∀ y, x ≤ y → y ≤ z → y ∈ J) : pc.tiesT χ L η l ω J = J ∩ pc.ties L η l ω := by
  unfold tiesT
  split_ifs with hJ
  swap
  · rw [not_nonempty_iff_eq_empty.1 hJ, empty_inter]
  have inJ : ∀ z, lo J ≤ z → z ≤ hi J → z ∈ J := fun z z1 z2 => conv _ (lo_mem hJ) _ (hi_mem hJ) z z1 z2
  have val : ∀ z, lo J ≤ z → z ≤ hi J → (pc.termVal χ L η l ω z = pc.read χ L l ω z ↔ z ∈ J ∩ pc.ties L η l ω) := by
    intro z z1 z2
    obtain ⟨u1, u2⟩ := us z (inJ z z1 z2)
    rw [termVal_eq hL (hg η hη) u1, read_eq h hL hg hl (ends_le hη u1), mem_inter, mem_ties]
    exact ⟨fun e => ⟨inJ z z1 z2, u1, fun e' => (nonempty_iff_ne_empty.1 u2) (maxW_empty_iff.1 e'), e⟩, fun e => e.2.2.2⟩
  have side : ∀ z, lo J ≤ z → z ≤ hi J → z ∉ J ∩ pc.ties L η l ω →
      ((∀ t ∈ η.rows pc.P₀ pc.a pc.b pc.S, pc.readLeast χ L l ω z < (t : WithTop ℤ)) → ∀ y < z, y ∉ J ∩ pc.ties L η l ω) ∧
      (¬ (∀ t ∈ η.rows pc.P₀ pc.a pc.b pc.S, pc.readLeast χ L l ω z < (t : WithTop ℤ)) → ∀ y > z, y ∉ J ∩ pc.ties L η l ω) := by
    intro z z1 z2 hn
    obtain ⟨u1, u2⟩ := us z (inJ z z1 z2)
    have hzl : l ≤ z := by obtain ⟨s, hs⟩ := u2; have := (mem_used.1 hs).2; omega
    obtain ⟨s, hs⟩ := exists_least (P := L) (pc := pc) (ω := ω) hzl
    rw [readLeast_eq h hL hg hl (ends_le hη u1) hs]
    have hne : pc.trueVal L η l ω z ≠ out L pc.a pc.b l ω z := fun e =>
      hn (mem_inter.2 ⟨inJ z z1 z2, mem_ties.2 ⟨u1, fun e' => (nonempty_iff_ne_empty.1 u2) (maxW_empty_iff.1 e'), e⟩⟩)
    have hlt := lt_of_le_of_ne (trueVal_le_out h hl hη u1) hne
    obtain ⟨k1, k2⟩ := lem_ties h hL hl hη u1 hlt hs.1
    refine ⟨fun a y hy hm => k1 (fun t ht => WithTop.coe_lt_coe.1 (a t ht)) y hy (mem_inter.1 hm).2, fun a y hy hm => ?_⟩
    rcases side_of_term h hl hη u1 hne hs.1 with c | c
    · exact absurd (fun t ht => WithTop.coe_lt_coe.2 (c t ht)) a
    · exact k2 c y hy (mem_inter.1 hm).2
  exact tiesLoop_eq (fun x hx y hy w h1 h2 => mem_inter.2 ⟨conv x (mem_inter.1 hx).1 y (mem_inter.1 hy).1 w h1 h2, lem_ties_interval h hL hl hη (mem_inter.1 hx).2 (mem_inter.1 hy).2 h1 h2⟩)
    _ _ _ (by omega) (fun z hz => ⟨lo_le (mem_inter.1 hz).1, le_hi (mem_inter.1 hz).1⟩) val (fun z z1 z2 hn => (side z z1 z2 hn).1) (fun z z1 z2 hn => (side z z1 z2 hn).2)

/-- "By Lemma "Change of maxima" it is an interval", for the rows of one term. -/
theorem gain_interval (h : pc.Valid) (e : Ev) (P : Finset Pt) (hH : OneEach (e.hi P)) {z₁ z₂ : ℤ} (h1 : z₁ ∈ pc.gain (e.lo P) (e.hi P) η l ω)
    (h2 : z₂ ∈ pc.gain (e.lo P) (e.hi P) η l ω) (c1 : z₁ ≤ z) (c2 : z ≤ z₂) : z ∈ pc.gain (e.lo P) (e.hi P) η l ω := by
  obtain ⟨a1, a2⟩ := (mem_gain e P).1 h1
  obtain ⟨b1, b2⟩ := (mem_gain e P).1 h2
  have hz := ends_conn h.size η a1 b1 c1 c2
  refine (mem_gain e P).2 ⟨hz, ?_⟩
  have key := gain_between ((η.rows pc.P₀ pc.a pc.b pc.S).filter fun s => l ≤ s) (fun z s => ω s + tr (e.lo P) pc.a pc.b s z)
    (fun z s => ω s + tr (e.hi P) pc.a pc.b s z) c1 c2 (fun z => up_event e P pc.a pc.b z _ ω)
    (fun s _ s' _ c c' hs hc hc' => by
      have := tr_cross (a := pc.a) (b := pc.b) hH.slotInj h.slab hs.le hc hc'
      omega)
    (fun s _ s' _ c c' _ _ g1 g2 hs hc t _ y t1 t2 _ y1 y2 => by
      have k := tr_patch (c := e.c) (a := pc.a) (b := pc.b) hH.slotInj hs hc (by rw [← Ev.lo_eq]; omega) (by rw [← Ev.lo_eq]; omega) t1 t2 y1 y2
      rw [← Ev.lo_eq] at k
      have := up_event e P pc.a pc.b y {t} ω t (mem_singleton_self t)
      simp only at this
      omega)
  have us : ∀ y, ((η.rows pc.P₀ pc.a pc.b pc.S).filter fun s => l ≤ s).filter (· ≤ y) = pc.used η l y := fun y => by
    ext s; rw [mem_filter, mem_filter, mem_used]; tauto
  rw [us, us, us] at key
  exact key a2 b2

/-- **Application of a ticket to an input**: "the union of the results is `J`", over the changed terms, with `J_η` from the vote. -/
def applyT (χ : Fin Q → ℕ) (pc : Piece) (L H : Finset Pt) (c : Pt) (l : ℤ) (ω : ℤ → ℤ) : Finset ℤ := (pc.changed c).biUnion fun η => pc.tiesT χ L η l ω (pc.vote χ L H η l ω)

/-- The new procedures find the same set as those of the first version of the text. -/
theorem applyT_eq (h : pc.Valid) (e : Ev) (P : Finset Pt) (hL : OneEach (e.lo P)) (hH : OneEach (e.hi P)) (gL : pc.Good χ (e.lo P)) (gH : pc.Good χ (e.hi P)) (hl : pc.xm ≤ l) :
    pc.applyT χ (e.lo P) (e.hi P) e.c l ω = pc.applyJ χ (e.lo P) (e.hi P) e.c l ω := by
  unfold applyT applyJ
  refine biUnion_congr rfl fun η hη => ?_
  have hη' := (mem_filter.1 hη).1
  rw [vote_eq e P hL hH (gL η hη') (gH η hη'), tiesProc_eq h hL gL hl hη']
  refine tiesT_eq h hL gL hl hη' (fun z hz => ?_) fun x hx z hz y h1 h2 => gain_interval h e P hH hx hz h1 h2
  obtain ⟨g1, g2⟩ := (mem_gain e P).1 hz
  refine ⟨g1, ?_⟩
  by_contra c
  have c := not_nonempty_iff_eq_empty.1 c
  exact g2 ((maxW_empty_iff.2 c).trans (maxW_empty_iff.2 c).symm)

end Piece

open Piece

/-- **Lemma "Small piece" (c)**, with `Ties` inside `J_η` as the text has it now.  "A ticket is applied to one input … The operations … return the interval on which `g_i` changes": the set `applyT` is right, it is an interval, and the change on it is `+1` if the
point appears and `-1` if it disappears.  Difference: none; for the time see `lem_piece_timeT`. -/
theorem lem_piece_cT {Q : ℕ} {χ : Fin Q → ℕ} {pc : Piece} {P : Finset Pt} {l : ℤ} (h : pc.Valid) (hP : OneEach P) {e : Ev} (he : e.Ok P) (hg : pc.Good χ P) (hg' : pc.Good χ (e.app P)) (hl : pc.xm ≤ l) (ω : ℤ → ℤ) :
    (∀ z, l ≤ z → z ≤ pc.xp → out (e.app P) pc.a pc.b l ω z =
      if z ∈ pc.applyT χ (e.lo P) (e.hi P) e.c l ω then out P pc.a pc.b l ω z + ((e.sgn : ℤ) : WithBot ℤ) else out P pc.a pc.b l ω z) ∧
    (∀ z ∈ pc.applyT χ (e.lo P) (e.hi P) e.c l ω, l ≤ z ∧ z ≤ pc.xp) ∧
    ∀ z₁ ∈ pc.applyT χ (e.lo P) (e.hi P) e.c l ω, ∀ z₂ ∈ pc.applyT χ (e.lo P) (e.hi P) e.c l ω, ∀ z, z₁ ≤ z → z ≤ z₂ → z ∈ pc.applyT χ (e.lo P) (e.hi P) e.c l ω := by
  have gs : pc.Good χ (e.lo P) ∧ pc.Good χ (e.hi P) := by
    rcases Ev.states he with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · rw [← h1, ← h2]; exact ⟨hg, hg'⟩
    · rw [← h1, ← h2]; exact ⟨hg', hg⟩
  rw [applyT_eq h e P (Ev.one_lo hP) (Ev.one_hi hP he) gs.1 gs.2 hl]
  exact lem_piece_c h hP he hg hg' hl ω

end RangeLIS.PaperText.Below
